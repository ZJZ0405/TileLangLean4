"""Specification data model for the TileLang Lean 4 verification prototype."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Mapping

from .expr import (
    SpecExpressionError,
    expr_vars,
    parse_expr,
    rat_json,
)

THREAD_VARS = ("tid_x", "tid_y", "tid_z", "ctaid_x", "ctaid_y", "ctaid_z")


def _parse_int_expr(value: Any, what: str) -> dict[str, Any]:
    if isinstance(value, bool):
        raise SpecExpressionError(f"{what}: boolean is not an integer expression")
    if isinstance(value, int):
        return {"op": "int", "v": value}
    if isinstance(value, str):
        return parse_expr(value, what=what)
    if isinstance(value, dict):
        return value
    raise SpecExpressionError(f"{what}: unsupported expression {value!r}")


@dataclass
class TensorDecl:
    name: str
    dtype: str
    shape: list[Any]
    access: str = "rw"  # "r", "w", or "rw"


@dataclass
class ScalarDecl:
    name: str
    dtype: str = "f32"


@dataclass
class OutputSpec:
    tensor: str
    coords: list[str]
    math: str
    atol: Any = 0
    rtol: Any = 0
    witness: dict[str, str] = field(default_factory=dict)


@dataclass
class VerifyOptions:
    name: str = "kernel"
    symbols: list[str] = field(default_factory=list)
    tensors: list[TensorDecl] = field(default_factory=list)
    scalars: list[ScalarDecl] = field(default_factory=list)
    launch: dict[str, Any] = field(default_factory=dict)
    requires: list[str] = field(default_factory=list)
    outputs: list[OutputSpec] = field(default_factory=list)
    ptx_params: list[str] | None = None
    arch: str = "sm_86"

    @staticmethod
    def from_kwargs(func_name: str, **kwargs: Any) -> "VerifyOptions":
        allowed = {
            "name",
            "symbols",
            "tensors",
            "scalars",
            "launch",
            "requires",
            "outputs",
            "ptx_params",
            "arch",
            "atol",
            "rtol",
        }
        unknown = set(kwargs) - allowed
        if unknown:
            raise TypeError(f"verify(): unknown option(s): {sorted(unknown)}")
        default_atol = kwargs.pop("atol", 0)
        default_rtol = kwargs.pop("rtol", 0)

        name = kwargs.pop("name", func_name)
        symbols = list(kwargs.pop("symbols", []))

        tensors_raw = kwargs.pop("tensors", [])
        tensors: list[TensorDecl] = []
        if isinstance(tensors_raw, Mapping):
            for tname, tval in tensors_raw.items():
                if isinstance(tval, TensorDecl):
                    td = tval
                    if td.name != tname:
                        td = TensorDecl(tname, td.dtype, list(td.shape), td.access)
                elif isinstance(tval, Mapping):
                    td = TensorDecl(
                        tname,
                        tval["dtype"],
                        list(tval.get("shape", [])),
                        tval.get("access", "rw"),
                    )
                elif isinstance(tval, (tuple, list)) and len(tval) == 3:
                    td = TensorDecl(tname, tval[0], list(tval[1]), tval[2])
                else:
                    raise TypeError(f"verify(): bad tensor declaration for '{tname}'")
                tensors.append(td)
        else:
            for item in tensors_raw:
                if isinstance(item, TensorDecl):
                    tensors.append(item)
                elif isinstance(item, Mapping):
                    tensors.append(
                        TensorDecl(
                            item["name"],
                            item["dtype"],
                            list(item.get("shape", [])),
                            item.get("access", "rw"),
                        )
                    )
                else:
                    raise TypeError(f"verify(): bad tensor declaration {item!r}")

        scalars_raw = kwargs.pop("scalars", [])
        scalars: list[ScalarDecl] = []
        if isinstance(scalars_raw, Mapping):
            for sname, sval in scalars_raw.items():
                if isinstance(sval, ScalarDecl):
                    scalars.append(ScalarDecl(sname, sval.dtype))
                else:
                    scalars.append(ScalarDecl(sname, str(sval)))
        else:
            for item in scalars_raw:
                if isinstance(item, ScalarDecl):
                    scalars.append(item)
                elif isinstance(item, Mapping):
                    scalars.append(ScalarDecl(item["name"], item.get("dtype", "f32")))
                elif isinstance(item, str):
                    scalars.append(ScalarDecl(item, "f32"))
                else:
                    raise TypeError(f"verify(): bad scalar declaration {item!r}")

        launch_raw = kwargs.pop("launch", {})
        block = launch_raw.get("blockDim", [256, 1, 1])
        if len(block) != 3:
            raise ValueError("launch.blockDim must have 3 entries [x, y, z]")
        launch = {
            "blockDim": [int(v) for v in block],
            "gridDim": list(launch_raw.get("gridDim", [1, 1, 1])),
        }

        requires = list(kwargs.pop("requires", []))

        outputs_raw = kwargs.pop("outputs", [])
        outputs: list[OutputSpec] = []
        if isinstance(outputs_raw, Mapping):
            outputs_raw = [
                {"tensor": tname, **(val if isinstance(val, Mapping) else {"math": val})}
                for tname, val in outputs_raw.items()
            ]
        for out in outputs_raw:
            if isinstance(out, OutputSpec):
                outputs.append(out)
            elif isinstance(out, Mapping):
                outputs.append(
                    OutputSpec(
                        tensor=out["tensor"],
                        coords=list(out["coords"]),
                        math=out["math"],
                        atol=out.get("atol", default_atol),
                        rtol=out.get("rtol", default_rtol),
                        witness=dict(out.get("witness", {})),
                    )
                )
            else:
                raise TypeError(f"verify(): bad output specification {out!r}")

        return VerifyOptions(
            name=name,
            symbols=symbols,
            tensors=tensors,
            scalars=scalars,
            launch=launch,
            requires=requires,
            outputs=outputs,
            ptx_params=kwargs.pop("ptx_params", None),
            arch=kwargs.pop("arch", "sm_86"),
        )

    def validate(self) -> None:
        for td in self.tensors:
            if td.access not in ("r", "w", "rw", "read", "write", "readwrite"):
                raise ValueError(
                    f"tensor '{td.name}': access must be r/w/rw, got '{td.access}'"
                )
        for out in self.outputs:
            if not out.coords:
                raise ValueError(f"output '{out.tensor}': coords must not be empty")
            for k in out.witness:
                if k not in THREAD_VARS:
                    raise ValueError(
                        f"output '{out.tensor}': witness references unknown thread variable '{k}' "
                        f"(allowed: {', '.join(THREAD_VARS)})"
                    )

    def to_metadata(self, ptx_params: list[str]) -> dict[str, Any]:
        self.validate()
        known_int_names = set(self.symbols)
        known_scalar_names = {s.name for s in self.scalars}
        known_tensors = {t.name for t in self.tensors}

        tensors_json = []
        for td in self.tensors:
            shape_json = []
            for i, dim in enumerate(td.shape):
                dim_expr = _parse_int_expr(dim, f"tensor '{td.name}' shape[{i}]")
                shape_json.append(dim_expr)
                unknown = expr_vars(dim_expr) - known_int_names
                if unknown:
                    raise SpecExpressionError(
                        f"tensor '{td.name}' shape[{i}] references unknown symbol(s) "
                        f"{sorted(unknown)}; declare them in symbols"
                    )
            tensors_json.append(
                {
                    "name": td.name,
                    "dtype": td.dtype,
                    "shape": shape_json,
                    "access": td.access,
                }
            )

        scalars_json = [{"name": s.name, "dtype": s.dtype} for s in self.scalars]

        requires_json = []
        allowed_req_vars = known_int_names | known_scalar_names
        for i, req in enumerate(self.requires):
            node = parse_expr(req, what=f"requires[{i}]")
            unknown = expr_vars(node) - allowed_req_vars
            if unknown:
                raise SpecExpressionError(
                    f"requires[{i}] references unknown variable(s) {sorted(unknown)}"
                )
            requires_json.append(node)

        launch_json = {
            "blockDim": list(self.launch.get("blockDim", [256, 1, 1])),
            "gridDim": [
                _parse_int_expr(v, f"launch.gridDim[{i}]")
                for i, v in enumerate(self.launch.get("gridDim", [1, 1, 1]))
            ],
        }
        grid_unknown: set[str] = set()
        for g in launch_json["gridDim"]:
            grid_unknown |= expr_vars(g) - known_int_names
        if grid_unknown:
            raise SpecExpressionError(
                f"launch.gridDim references unknown symbol(s) {sorted(grid_unknown)}"
            )

        outputs_json = []
        for out in self.outputs:
            if out.tensor not in known_tensors:
                raise SpecExpressionError(
                    f"output tensor '{out.tensor}' is not declared in tensors"
                )
            out_vars = set(self.symbols) | known_scalar_names | set(out.coords)
            math_node = parse_expr(out.math, what=f"output '{out.tensor}' math")
            unknown = expr_vars(math_node) - out_vars
            if unknown:
                raise SpecExpressionError(
                    f"output '{out.tensor}' math references unknown variable(s) {sorted(unknown)}"
                )
            witness_json = {}
            for tvar, expr in out.witness.items():
                node = parse_expr(expr, what=f"output '{out.tensor}' witness.{tvar}")
                unknown = expr_vars(node) - (set(self.symbols) | set(out.coords))
                if unknown:
                    raise SpecExpressionError(
                        f"output '{out.tensor}' witness.{tvar} references unknown variable(s) "
                        f"{sorted(unknown)}"
                    )
                witness_json[tvar] = node
            outputs_json.append(
                {
                    "tensor": out.tensor,
                    "coords": list(out.coords),
                    "math": math_node,
                    "atol": rat_json(out.atol),
                    "rtol": rat_json(out.rtol),
                    "witness": witness_json,
                }
            )

        return {
            "name": self.name,
            "symbols": list(self.symbols),
            "scalars": scalars_json,
            "tensors": tensors_json,
            "ptx_params": list(ptx_params),
            "launch": launch_json,
            "requires": requires_json,
            "outputs": outputs_json,
        }
