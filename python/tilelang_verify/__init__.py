"""TileLang + Lean 4 formal verification prototype."""

from .annotations import (
    VerificationTask,
    clear_registry,
    registered_tasks,
    spec_only,
    verify,
)
from .exporter import (
    ExportError,
    build_metadata,
    compile_tilelang_to_cuda,
    export_options_metadata,
    export_task,
    nvcc_to_ptx,
)
from .runner import (
    VerificationToolError,
    run_verification,
)
from .spec import (
    OutputSpec,
    ScalarDecl,
    TensorDecl,
    VerifyOptions,
)

__version__ = "0.1.0"

__all__ = [
    "OutputSpec",
    "ScalarDecl",
    "TensorDecl",
    "VerificationTask",
    "VerificationToolError",
    "VerifyOptions",
    "ExportError",
    "build_metadata",
    "clear_registry",
    "compile_tilelang_to_cuda",
    "export_options_metadata",
    "export_task",
    "nvcc_to_ptx",
    "registered_tasks",
    "run_verification",
    "spec_only",
    "verify",
]
