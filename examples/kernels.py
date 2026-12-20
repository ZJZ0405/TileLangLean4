"""Representative TileLang elementwise kernels with Lean 4 verification specs.

Each builder returns a TileLang PrimFunc with a symbolic length ``N``.  The
``@verify`` decorator records the specification in the verifier registry; the
TileLang compilation path itself is untouched.
"""

from __future__ import annotations

import tilelang.language as T

from tilelang_verify import OutputSpec, ScalarDecl, TensorDecl, verify

BLOCK = 256
LAUNCH = {"blockDim": [BLOCK, 1, 1], "gridDim": ["grid_x", 1, 1]}
REQUIRES = ["N >= 1", f"grid_x * {BLOCK} >= N"]
WITNESS = {"tid_x": f"k % {BLOCK}", "ctaid_x": f"k // {BLOCK}"}


def _tdev(name: str, dtype: str, access: str) -> TensorDecl:
    return TensorDecl(name, dtype, ["N"], access)


@verify(
    name="vector_add",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f32", "r"), _tdev("B", "f32", "r"), _tdev("C", "f32", "w")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "A[k] + B[k]", witness=WITNESS)],
)
def vector_add():
    N = T.dynamic("N")

    @T.prim_func
    def vector_add_kernel(
        A: T.Tensor((N,), "float32"),
        B: T.Tensor((N,), "float32"),
        C: T.Tensor((N,), "float32"),
    ):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = A[idx] + B[idx]

    return vector_add_kernel


@verify(
    name="copy",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f32", "r"), _tdev("C", "f32", "w")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "A[k]", witness=WITNESS)],
)
def copy():
    N = T.dynamic("N")

    @T.prim_func
    def copy_kernel(A: T.Tensor((N,), "float32"), C: T.Tensor((N,), "float32")):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = A[idx]

    return copy_kernel


@verify(
    name="scale",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f32", "r"), _tdev("C", "f32", "w")],
    scalars=[ScalarDecl("alpha", "f32")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "alpha * A[k]", witness=WITNESS)],
)
def scale():
    N = T.dynamic("N")

    @T.prim_func
    def scale_kernel(
        A: T.Tensor((N,), "float32"),
        C: T.Tensor((N,), "float32"),
        alpha: T.float32,
    ):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = alpha * A[idx]

    return scale_kernel


@verify(
    name="add_scalar",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f32", "r"), _tdev("C", "f32", "w")],
    scalars=[ScalarDecl("beta", "f32")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "A[k] + beta", witness=WITNESS)],
)
def add_scalar():
    N = T.dynamic("N")

    @T.prim_func
    def add_scalar_kernel(
        A: T.Tensor((N,), "float32"),
        C: T.Tensor((N,), "float32"),
        beta: T.float32,
    ):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = A[idx] + beta

    return add_scalar_kernel


@verify(
    name="saxpy",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f32", "r"), _tdev("B", "f32", "r"), _tdev("C", "f32", "w")],
    scalars=[ScalarDecl("alpha", "f32")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "alpha * A[k] + B[k]", witness=WITNESS)],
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


@verify(
    name="neg",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f32", "r"), _tdev("C", "f32", "w")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "-A[k]", witness=WITNESS)],
)
def neg():
    N = T.dynamic("N")

    @T.prim_func
    def neg_kernel(A: T.Tensor((N,), "float32"), C: T.Tensor((N,), "float32")):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = -A[idx]

    return neg_kernel


@verify(
    name="relu",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f32", "r"), _tdev("C", "f32", "w")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "max(A[k], 0.0)", witness=WITNESS)],
)
def relu():
    N = T.dynamic("N")

    @T.prim_func
    def relu_kernel(A: T.Tensor((N,), "float32"), C: T.Tensor((N,), "float32")):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = T.max(A[idx], T.float32(0.0))

    return relu_kernel


@verify(
    name="clamp01",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f32", "r"), _tdev("C", "f32", "w")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "min(max(A[k], 0.0), 1.0)", witness=WITNESS)],
)
def clamp01():
    N = T.dynamic("N")

    @T.prim_func
    def clamp01_kernel(A: T.Tensor((N,), "float32"), C: T.Tensor((N,), "float32")):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = T.min(T.max(A[idx], T.float32(0.0)), T.float32(1.0))

    return clamp01_kernel


@verify(
    name="abs",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f32", "r"), _tdev("C", "f32", "w")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "abs(A[k])", witness=WITNESS)],
)
def abs_kernel():
    N = T.dynamic("N")

    @T.prim_func
    def abs_kernel(A: T.Tensor((N,), "float32"), C: T.Tensor((N,), "float32")):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = T.abs(A[idx])

    return abs_kernel


@verify(
    name="f16_add",
    symbols=["N", "grid_x"],
    tensors=[_tdev("A", "f16", "r"), _tdev("B", "f16", "r"), _tdev("C", "f16", "w")],
    launch=LAUNCH,
    requires=REQUIRES,
    outputs=[OutputSpec("C", ["k"], "A[k] + B[k]", witness=WITNESS)],
)
def f16_add():
    N = T.dynamic("N")

    @T.prim_func
    def f16_add_kernel(
        A: T.Tensor((N,), "float16"),
        B: T.Tensor((N,), "float16"),
        C: T.Tensor((N,), "float16"),
    ):
        with T.Kernel(T.ceildiv(N, BLOCK), threads=BLOCK) as bx:
            for i in T.Parallel(BLOCK):
                idx = bx * BLOCK + i
                if idx < N:
                    C[idx] = A[idx] + B[idx]

    return f16_add_kernel
