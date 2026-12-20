# TileLang + Lean 4 形式化验证原型（MVP）

本项目完全由 deepseek-flash[1m]（DeepSeek-V4.1-Flash-1214）完成。

本仓库是《Lean 4 + TileLang 形式化验证能力建设计划书》（v0.1）的阶段 0/1 原型实现：
对 **TileLang 实际编译生成并经 NVCC 降级得到的 PTX** 做符号执行与验证条件生成，
再生成可由 **Lean 4 内核独立检查** 的证明文件，并返回清晰的
`proved` / `bug` / `unknown` 结论。

当前状态（可复现）：

- **10 个真实 TileLang kernel 全部 `proved`**（泄漏检查、内存安全、数据竞争自由、
  写权限、功能正确性与元素覆盖均由 Lean 4 机器检查）：
  `vector_add`, `copy`, `scale`, `add_scalar`, `saxpy`, `neg`, `relu`,
  `clamp01`, `abs`, `f16_add`。
- **6 个注入缺陷的 PTX 夹具全部给出 `bug`**，且附带可通过 Lean 内核检查的具体反例：
  越界（off-by-one、缺失 guard、guard 索引错误）、竞争（地址忽略 `threadIdx.x`）、
  写只读张量、错误算子（`add` 改成 `sub`）。另有 1 个含不支持指令的夹具返回
  `unknown`（而不是误报 `bug`）。
- 18 个 Python 单元/端到端测试通过（`tests/`）。
- 示例产物：`examples/sample_proofs/vector_add_proof.lean`（证明）与
  `examples/sample_proofs/wrong_op_cex.lean`（机器检查反例），均可直接用 `lean` 检查。
- 支持证明缓存与导出缓存：重复验证秒级返回 `(cached)`。

## 快速开始

环境要求：Lean 4（通过 elan 安装）、Python 3.12 虚拟环境、`tilelang` 完整依赖、
NVCC（可用 `nvidia-cuda-nvcc` wheel 提供）。本仓库当前环境已经就绪。

```bash
# 1) 构建 Lean 侧验证器（会生成 lean/.lake/build/bin/tilelang-verify）
export PATH="$HOME/.elan/bin:$PATH"
cd lean && lake build && cd ..

# 2) 验证真实 TileLang kernel 集（导出 CUDA -> PTX，生成证明并由 Lean 检查）
PYTHONPATH=python .venv/bin/python -m tilelang_verify verify examples/kernels.py \
    --out-dir build/verify/kernels

# 3) 仅导出 PTX 与 spec.json（不验证）
PYTHONPATH=python .venv/bin/python -m tilelang_verify export examples/kernels.py \
    --out-dir build/export/kernels

# 4) 对已有 PTX + spec.json 做验证
PYTHONPATH=python .venv/bin/python -m tilelang_verify verify-raw \
    --ptx examples/vector_add/kernel.ptx \
    --spec examples/vector_add/spec.json \
    --out-dir build/verify/vector_add

# 5) 运行测试
PYTHONPATH=python .venv/bin/python -m unittest discover -s tests -v
```

说明：在干净的 `nvidia-cuda-nvcc` wheel 环境中，若 `CUDA_HOME` 未设置，
`export.py` 会自动在 `site-packages/nvidia/*/bin/nvcc` 中查找 NVCC 并在进程内配置环境。

CLI 退出码：`0` = 全部 `proved`；`1` = 发现已机器检查的 `bug`；`2` = 存在 `unknown`
（包括导出/解析失败、超时或无法证出且无反例）。每个 kernel 的输出目录包含：

```
<out_dir>/
  kernel.cu       # TileLang 生成的 CUDA 源码
  kernel.ptx      # NVCC 生成的 PTX
  spec.json       # 规格与 launch/参数元数据
  proof.lean      # 独立可检查的 Lean 4 证明义务文件（不依赖本仓库）
  report.json     # 结构化结论、义务状态、反例、耗时
  cex.lean        # 仅在 verdict == bug 时存在：机器检查的反例证明
```

## 使用方式（`@verify` 前端）

```python
import tilelang.language as T
from tilelang_verify import OutputSpec, ScalarDecl, TensorDecl, verify

BLOCK = 256

@verify(
    name="saxpy",
    symbols=["N", "grid_x"],
    tensors=[
        TensorDecl("A", "f32", ["N"], "r"),
        TensorDecl("B", "f32", ["N"], "r"),
        TensorDecl("C", "f32", ["N"], "w"),
    ],
    scalars=[ScalarDecl("alpha", "f32")],
    launch={"blockDim": [BLOCK, 1, 1], "gridDim": ["grid_x", 1, 1]},
    requires=["N >= 1", f"grid_x * {BLOCK} >= N"],
    outputs=[
        OutputSpec(
            "C", ["k"], "alpha * A[k] + B[k]",
            atol=0, rtol=0,
            witness={"tid_x": f"k % {BLOCK}", "ctaid_x": f"k // {BLOCK}"},
        )
    ],
)
def saxpy():
    N = T.dynamic("N")

    @T.prim_func
    def saxpy_kernel(
        A: T.Tensor((N,), "float32"),
        B: T.Tensor((N,), "float32"),
        C: T.Tensor((N,), "float32"),
        alpha: T.float32,
    ):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = alpha * A[idx] + B[idx]

    return saxpy_kernel
```

- `@verify(...)` 不改变函数行为，只把规格记录进注册表；验证入口通过
  `tilelang_verify export/verify` 触发，默认 TileLang 编译路径完全不受影响。
- 张量形状、`requires`、`math`、`witness` 支持小型表达式语言：
  整数/浮点字面量、变量、张量索引 `A[k]`、`+ - * / // %`、比较（含链式比较）、
  `and/or/not`、`max/min/abs`、`ite(...)`、`a if c else b`。
  浮点字面量按十进制精确转成有理数（例如 `0.01 -> 1/100`）。
- `witness` 是**覆盖性证明提示**：把输出坐标（`k`）映射到线程/块变量
  （`tid_x, tid_y, tid_z, ctaid_x, ctaid_y, ctaid_z`，默认 0）。它只影响证明策略，
  不影响可靠性：提示写错只会导致 `unknown`（`coverage_guard` 失败不会被当成 bug）。

### `spec.json` 概要

`spec.json` 是 ISA 无关的规格（`tensors/scalars/launch/requires/outputs`）加上 PTX
参数映射 `ptx_params`。后者由 exporter 从 TileLang 生成的 CUDA kernel 签名推导：
例如 `saxpy_kernel(A, B, C, N, alpha)` 对应 PTX `param_0..param_4`。
若签名无法推断，可在 `@verify` 中显式传入 `ptx_params=["A","B","C","N","alpha"]`。

## 验证流水线

```
TileLang PrimFunc ──(tilelang.compile, target=cuda)──► CUDA C
       └─(nvcc -ptx)──► PTX ──► Lean 符号执行/VC 生成 ──► proof.lean ──► Lean 4 内核检查
spec（张量/数学/容差/内存契约/requires/witness）──┘                              │
                                                                          ├─ proved
                                          proof 失败 → 有界反例搜索 → cex.lean（Lean 检查）
                                                                          ├─ bug（反例已机器检查）
                                                                          └─ unknown（含原因）
```

Lean 侧（`lean/TileLangVerify/`）：

- `Expr.lean`：符号表达式 AST（`ExprI` / `ExprR` / `ExprB`）、常量折叠、
  字节偏移整除分析（把 `4*idx` 还原成元素下标）、替换、Lean 语法打印。
- `PTX/Syntax.lean` + `PTX/Parser.lean`：PTX 子集词法/语法解析；
  不支持的指令/修饰符返回明确错误（→ `unknown`）。
- `Spec.lean`：`spec.json` 解析、形状/类型/coords/witness 校验。
- `Exec.lean`：单线程符号执行。沿路径分裂 `@p` 守卫与条件分支，维护路径条件、
  符号寄存器、符号指针（buffer + 字节偏移）以及内存访问列表（读/写、元素下标、
  对齐条件、写入值）。
- `Obligations.lean`：生成五类验证义务：
  1. `bounds_read` / `bounds_write`：每次内存访问在路径条件下对齐且不越界；
  2. `permission`：只向可写张量写入；
  3. `race`：任意两个线程执行（可为不同路径）对同一 buffer 的访问，若至少一个写，
     则或线程变量相同、或元素下标不同（数据竞争自由）；
  4. `coverage_guard`：输出坐标的 witness 线程在 launch 边界内、路径条件成立、
     且其写入下标等于该输出坐标（覆盖性前提）；
  5. `value`：该写入值满足数学规格（`atol/rtol` 容差；精确模型下通常为等式）。
  另外，若某输出张量没有任何写入点，生成 `coverage_missing` 义务（已机器检查的反例
  即缺失覆盖的缺陷）。
- `Cex.lean`：在全部绑定变量的小范围取值与若干内存模型（线性、二次、常量 1）上
  搜索反例；找到后生成一个**闭式** Lean 定理，把具体取值与内存模型代入原始义务，
  用 `decide` 检查（Rat 常量编码为 `Rat.mk' num den` 以支持内核归约）。
  只有 `cex.lean` 被 Lean 检查通过才返回 `bug`。
- `Main.lean`：`tilelang-verify emit|cex` CLI。`emit` 输出 `proof.lean` 与义务清单。

生成的 `proof.lean` 完全独立（仅用 Lean 4 核心，不导入本仓库），可直接归档重放。
`report.json` 记录了义务列表、状态、Lean 错误片段、反例与耗时。

Python 侧（`python/tilelang_verify/`）：

- `expr.py` / `spec.py` / `annotations.py`：规格 DSL、元数据生成、`@verify` 注册。
- `exporter.py`：TileLang → CUDA → PTX 导出、参数推断、导出产物缓存。
- `runner.py`：调用验证器与 Lean、按行号映射失败义务、反例搜索与检查、结论分类、
  证明缓存（key 包含 PTX、spec、Lean 版本与验证器二进制哈希）。
- `cli.py`：`verify` / `verify-raw` / `export` 子命令与 CI 退出码。

## 支持的 PTX 子集（MVP）

已支持（并有真实 TileLang 生成代码覆盖）：

- 参数加载 `ld.param.*`（指针、整型动态 shape、浮点标量）；
- 全局标量访存 `ld.global[.nc].*`、`st.global.*`（b32/u32/s32/f32/f16/u16 等）；
- 整数与地址算术：`mov`, `add`, `sub`, `mul.lo`, `mul.wide`, `mad.lo`, `mad.wide`,
  `shl`, `shr`（常量移位）, `cvt`（整型/浮点同域转换）, `cvta.to.global`；
- 浮点：`add/sub/mul/fma/max/min/neg/abs.f32`, `add.f16`（inline asm 花括号），
  `cvt.sat.f32.f32`（按 PTX 语义建模为 `min(max(x,0),1)`）；
- 谓词：`setp.{eq,ne,lt,le,gt,ge}`、`selp`、`@%p`/`@!%p` 谓词执行、
  前向分支/提前退出、label、`ret`；
- 0D/1D/多维张量的行主序扁平化（规格层），浮点常量 `0fXXXXXXXX` 精确解码。

明确不支持（遇到时返回 `unknown` 并带原因）：

- 循环/回跳分支（需要不变量推断，阶段 2）；
- 共享内存/local 内存、`bar.sync`、原子操作、向量访存（`v2/v4`）、
  Tensor Core / TMA / async copy 指令；
- 非恒定移位量、无法识别的 `cvt` 修饰符或任何子集外指令。

## 可信基（TCB）与模型假设

本原型是 **sound but incomplete 的模型检查式验证**，必须明确以下边界（详见
`docs/architecture.md`）：

1. **Lean 4 内核 + 核心策略**（`omega` / `grind` / `simp` / `decide`）检查证明文件。
2. **验证器实现本身**（PTX 解析器、符号执行、VC 生成、覆盖性 witness 提示、
   常量打印）目前属于可信基：没有对 VC 生成器做形式化自证明。
3. **数值模型（MVP 抽象）**：
   - 浮点（f16/bf16/f32/f64）建模为**精确实数（`Rat`）**，尚未建模 IEEE-754 舍入；
     因此 `spec_tol` 义务形如 `|impl - math| ≤ atol + rtol*|math|`，但在精确模型下
     可靠内核走等式分支，非零容差由等式 + 非负性证明完成。真正的舍入误差推理
     （TensorLean 风格）是阶段 2 工作。
   - 整数建模为无界数学整数（`Int`），**未建模 u32/s32 溢出/回绕**；需后续加入
     无溢出侧条件或位向量语义。
4. **内存模型假设**：buffer 基址按元素大小对齐、不同张量参数互不别名；同一线程内
   访存按程序序；竞争检查覆盖完整（含读-写）但仅针对单 kernel 内访问。
5. **反例可靠性**：`bug` 仅在反例定理被 Lean 的 `decide` 检查通过后给出；
   反例搜索本身有界（小取值域 + 有限内存模型），搜索失败只返回 `unknown`。

## 与计划书的对应关系

| 计划书条目 | 本原型状态 |
|---|---|
| 可选验证入口，默认关闭 | 已实现：`@verify` 仅注册规格，`tilelang_verify` 独立触发 |
| ISA 无关张量级规格语言 | 已实现：JSON 规格层（张量/数学/容差/读写/requires/覆盖 witness），支持多维张量与 `atol/rtol` |
| TileLang → 目标代码 → Lean → 结果 流水线 | 已打通：真实 TileLang PrimFunc → CUDA → PTX → Lean 证明 → verdict |
| PTX 验证锚点（解析/语义/DRF/终止） | PTX 子集解析 + 符号执行 + 内存安全/竞争/写权限/功能正确性；循环终止推理留待阶段 2 |
| 浮点舍入模型 | 规格与容差接口已就绪；精确有理数模型，IEEE 舍入待阶段 2 |
| 多后端 / Ascend 预留 | 规格层与 PTX 目标语义解耦（`spec.json` 不含 PTX 语法细节）；Ascend 路线见 `docs/architecture.md` |
| CI verdict / 证明缓存 | 已实现：`proved/bug/unknown`、退出码、`report.json`、证明与导出双层缓存 |
| ≥10 个真实 kernel | 已达成：10 个真实 TileLang 生成 PTX 全部证明通过 |
| bug 注入集与无误报 | 6 类缺陷均检出并给出机器检查反例；1 个不支持指令夹具为 `unknown`；测试覆盖无误报 |
| 证明时间中位数 ≤ 5 分钟 | 单个 kernel 全套（编译+符号执行+Lean 检查）数秒级；命中缓存后毫秒级 |

## 下一步（对应阶段 2/3）

- 循环不变量推断/用户 hint 语言（支持 TileLang 的 tiled loop / reduction / GEMM）；
- shared memory、barrier、原子操作、async copy/TMA、Tensor Core 子集；
- IEEE-754 浮点舍入界模型与 f16/bf16 硬件舍入规则；
- u32/s32 溢出/位向量语义（`bv_decide` 或溢出侧条件）；
- Ascend 后端：选择 TIR/Ascend IR/LLVM IR 做 translation validation 或子集 ISA 建模，
  复用现有 ISA 无关规格层。
