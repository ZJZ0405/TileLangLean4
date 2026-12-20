# 架构、验证条件与可信基说明

本文档补充 README，细化本原型的验证条件语义、反例判定规则、可信基边界、缓存策略
以及向 Ascend 等多后端扩展的预留设计。

## 1. 模块划分

```
examples/            真实 TileLang kernel（@verify 注解）与 PTX/spec 夹具
  kernels.py         10 个已验证 kernel
  vector_add/        手写 PTX + spec 的最小回归夹具
  buggy/             由真实 TileLang PTX 变异得到的缺陷夹具
scripts/             bug 夹具生成脚本、CI 脚本
python/tilelang_verify/
  expr.py            规格表达式 -> JSON AST
  spec.py            规格数据模型、元数据生成与校验
  annotations.py     @verify 装饰器与任务注册表
  exporter.py        TileLang PrimFunc -> CUDA -> PTX + spec.json，产物缓存
  runner.py          Lean 调用、证明检查、反例校验、verdict、证明缓存
  cli.py             verify / verify-raw / export
lean/
  TileLangVerify/
    Expr.lean        符号表达式、折叠、打印
    Spec.lean        spec.json 解析
    PTX/{Syntax,Parser}.lean
    Exec.lean        单线程符号执行
    Obligations.lean 义务生成 + 独立 Lean 证明打印
    Cex.lean         具体求值、有界反例搜索、反例证明生成
  Main.lean          tilelang-verify emit|cex
tests/               单元与端到端测试
```

## 2. 符号执行模型

`Exec.runKernel` 对**一个任意线程**做路径敏感符号执行：

- 符号变量：
  - 全局整型 `g_<symbol>`（形状、grid 维等，由 `spec.requires` 约束）；
  - 线程/块变量 `t_tid_{x,y,z}`, `t_ctaid_{x,y,z}`，其边界由 `spec.launch` 给出；
  - 标量参数 `s_<name>`（`Int` 或 `Rat`）；
  - 初始内存表示为未解释函数 `mem_<tensor> : Int → Rat`（或 `Int → Int`）。
- 指针值表示为 `(buffer, byteOffset)`：`ld.param` 把张量参数映射为
  `(tensor, 0)`；`add/sub/mad.wide` 在指针与整数间保持 base 不变、累加字节偏移；
  `cvta.to.global` 为恒等（generic → global 不改变模型语义）。
- 访存：按指令宽度 `w` 把字节偏移还原为元素下标：
  - 若偏移可语法证明为 `w * idx`（如 `4*idx`、`shl 2` 后的 `4*idx`），直接得到
    `idx`，无需对齐义务；
  - 否则元素下标为 `offset / w`，并附加对齐义务 `offset % w = 0`。
- 控制流：`@%p instr` 分裂为 `pc ∧ p`（执行）与 `pc ∧ ¬p`（跳过）两条路径；
  条件分支/非条件前向分支按标签跳转；回跳分支报 `unsupported`（返回 `unknown`）。
  每条结束路径产出 `pc` 与按程序序记录的读写列表。

内存安全与竞争、功能正确性因此被拆成独立的量词公式：

- 安全：`∀ 全局与线程变量, requires ∧ launch_bounds ∧ pc → 0 ≤ idx < size ∧ align`；
- 竞争：`∀ 两组线程变量, requires ∧ bounds₁ ∧ bounds₂ ∧ pc₁ ∧ pc₂ →
  threads₁ = threads₂ ∨ idx₁ ≠ idx₂`（对同一 buffer 且至少一次写）；
- 覆盖/功能：对每个输出张量，若恰有一个写入点，则使用 `witness` 把线程变量替换为
  输出坐标的表达式：
  - `coverage_guard`: `requires ∧ coord_bounds → witness_bounds(w) ∧ pc(w) ∧ idx(w) = flat(coord)`；
  - `value`: 在上式前提（作为假设）下 `writeValue(w) ≈ math(coord)`，其中
    `a ≈ b` 为 `a = b`（容差为 0）或 `|a-b| ≤ atol + rtol*|b|`。

## 3. 证明与判定

- 生成 `proof.lean` 时每个义务打印为独立定理：
  `theorem obl_<id> (bindings...) (h1 : assumption) ... : goal := by ...`
  策略为 `first | omega | grind | simp_all | decide`；容差义务使用
  等式辅助 + `Rat` 非负引理（`Rat.add_nonneg` / `Rat.mul_nonneg` / `Rat.abs_nonneg`）。
- 运行 `lean proof.lean`，按错误行号落在哪个 `TL_OBLIGATION_BEGIN/END` 区间定位失败义务。
- 对失败义务调用 `tilelang-verify cex` 做有限域搜索：整型变量取值分档
  `{0,1}` → `{0,1,2}`，有理标量 `{0,1}` → `{-1,0,1,2,1/2}`，内存模型
  `linear(i)=i`、`quadratic(i)=i²`、`const_one(i)=1`；搜索过程中用假设剪枝并设有预算上限。
- 找到候选反例后把具体取值与内存模型代回**原始义务公式**，把 `Rat` 运算折叠成
  `Rat.mk' num den` 字面量，生成闭式合取定理
  `theorem cex_<id> : (assm1) ∧ ... ∧ ¬ (goal) := by decide`，仅当 Lean 检查通过
  才返回 `bug`。
- `coverage_guard` 失败只说明 witness 提示不成立（可能提示写错，也可能实现漏覆盖），
  不构成可实现的反例，因此归为 `unknown` 并在原因中说明；`coverage_missing`
  （完全没有写入点）和 `value`/`bounds_*`/`race`/`permission` 的闭式反例成立时
  都是合法执行上的缺陷，归为 `bug`。

### 为什么这些反例是可靠的

- `bounds_*` 反例赋值满足 `requires`、launch 边界和路径条件，因此对应一个真实线程
  的真实访问越界或未对齐；
- `race` 反例给出两个满足边界且路径条件成立的线程执行，它们访问同一元素且至少一个
  是写，线程变量不全相等；
- `permission` 反例给出路径可达时向只读张量的写入；
- `value` 反例前提包含 witness 线程边界、路径条件与写入下标等式，因此对应真实线程在
  真实输出元素上写入了不满足规格的值；
- `coverage_missing` 反例给出满足形状前置条件的输出坐标，而实现中不存在任何写入点。

## 4. 可信基（TCB）清单

| 组件 | 说明 / 当前状态 |
|---|---|
| Lean 4 内核与核心策略 | 证明/反例文件的最终检查者；`proof.lean` 不导入本仓库，可独立重放 |
| 验证器（`lean/TileLangVerify`） | PTX 解析、符号执行、VC 生成、witness 展开、打印器：目前未自证，属于 TCB |
| 规格（`spec.json` / `@verify`） | 用户提供的数学语义与内存契约；规格本身需评审 |
| 数值模型 | 浮点为精确有理数（无舍入），整数为无界整数（无溢出回绕） |
| 内存模型 | 基址按元素对齐、不同张量不别名、单内核内访问序 |
| 工具链 | TileLang 编译、NVCC/PTX 生成、Python exporter（参数顺序推断） |
| 反例搜索 | 仅作为发现器；结论依赖 Lean 检查通过的 `cex.lean` |

## 5. 多后端与 Ascend 预留

规格层（`spec.json`）不含 PTX 语法细节：张量声明、数学语义、容差、读写契约、
`requires` 与输出坐标全部 ISA 无关；只有 `ptx_params` 与 PTX 目标语义绑定，
由具体后端生成。后端接口的分界是：

```
ISA 无关规格 ──► 目标后端（PTX / Ascend IR…）符号执行或翻译验证 ──► 同一种义务结构
                                                  │
                                                  ▼
                             Lean 4 证明生成 / 反例检查 / verdict（复用）
```

Ascend 的后续路线（阶段 2/3）：

1. 调查 TileLang → CANN/bisheng 的 lowering 产物，优先选择可导出的高层 IR/LLVM IR
   作为 translation validation 锚点；
2. 建立 Ascend 数值模型（fp16/bf16/int8 舍入、cube/vector 行为）与 UB/DMA/同步模型；
3. 若只能获得闭源二进制 ISA，则将底层列为 trusted，补充运行时检查/仿真，并在报告
   中显式披露保证边界。

## 6. 缓存与 CI

- 导出缓存：`<out_dir>/export_meta.json` 记录由函数源码、模块源码哈希、规格元数据、
  arch、TileLang/NVCC 版本组成的 key；命中时跳过 TileLang/NVCC。
- 证明缓存：`~/.cache/tilelang_verify/<sha256>/` 保存 `verdict.json` 与证明/反例文件，
  key 含 PTX、spec、Lean 版本、验证器二进制哈希与 schema 版本；可用
  `TILELANG_VERIFY_CACHE_DIR` 重定向，`--no-cache` 禁用（且不写入缓存）。
- CI 建议：`verify` 退出码 `0/1/2` 分别对应 `proved` / `bug` / `unknown`，可将
  `report.json` 作为测试工件归档；`scripts/verify_all.sh` 提供示例门禁。
