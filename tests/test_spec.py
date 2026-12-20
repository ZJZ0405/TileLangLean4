import unittest

from tilelang_verify import OutputSpec, ScalarDecl, TensorDecl, VerifyOptions
from tilelang_verify.expr import SpecExpressionError


class SpecTests(unittest.TestCase):
    def test_vector_add_metadata(self):
        opts = VerifyOptions(
            name="vector_add",
            symbols=["N", "grid_x"],
            tensors=[
                TensorDecl("A", "f32", ["N"], "r"),
                TensorDecl("B", "f32", ["N"], "r"),
                TensorDecl("C", "f32", ["N"], "w"),
            ],
            launch={"blockDim": [256, 1, 1], "gridDim": ["grid_x", 1, 1]},
            requires=["N >= 1", "grid_x * 256 >= N"],
            outputs=[
                OutputSpec(
                    "C",
                    ["k"],
                    "A[k] + B[k]",
                    witness={"tid_x": "k % 256", "ctaid_x": "k // 256"},
                )
            ],
        )
        meta = opts.to_metadata(["A", "B", "C", "N"])
        self.assertEqual(meta["name"], "vector_add")
        self.assertEqual(meta["ptx_params"], ["A", "B", "C", "N"])
        self.assertEqual(meta["launch"]["blockDim"], [256, 1, 1])
        self.assertEqual(meta["tensors"][2]["access"], "w")
        self.assertEqual(len(meta["requires"]), 2)
        self.assertEqual(meta["outputs"][0]["math"]["op"], "add")
        self.assertEqual(meta["outputs"][0]["witness"]["tid_x"]["op"], "mod")

    def test_unknown_symbol_rejected(self):
        opts = VerifyOptions(
            name="bad",
            symbols=["N"],
            tensors=[TensorDecl("A", "f32", ["N"], "r")],
            requires=["M >= 1"],
        )
        with self.assertRaises(SpecExpressionError):
            opts.to_metadata(["A"])

    def test_unknown_tensor_rejected(self):
        opts = VerifyOptions(
            name="bad",
            symbols=["N"],
            tensors=[TensorDecl("A", "f32", ["N"], "r")],
            outputs=[OutputSpec("C", ["k"], "A[k]", witness={"tid_x": "k"})],
        )
        with self.assertRaises(SpecExpressionError):
            opts.to_metadata(["A"])

    def test_bad_witness_thread_var(self):
        opts = VerifyOptions(
            name="bad",
            symbols=["N"],
            tensors=[TensorDecl("C", "f32", ["N"], "w")],
            outputs=[OutputSpec("C", ["k"], "k", witness={"not_a_thread": "k"})],
        )
        with self.assertRaises(ValueError):
            opts.validate()

    def test_scalar_metadata(self):
        opts = VerifyOptions(
            name="scale",
            symbols=["N"],
            tensors=[TensorDecl("A", "f32", ["N"], "r"), TensorDecl("C", "f32", ["N"], "w")],
            scalars=[ScalarDecl("alpha", "f32")],
            outputs=[OutputSpec("C", ["k"], "alpha * A[k]", atol=0.01, rtol=0.02, witness={"tid_x": "k"})],
        )
        meta = opts.to_metadata(["A", "C", "N", "alpha"])
        self.assertEqual(meta["scalars"], [{"name": "alpha", "dtype": "f32"}])
        self.assertEqual(meta["outputs"][0]["atol"], {"n": 1, "d": 100})
        self.assertEqual(meta["outputs"][0]["rtol"], {"n": 1, "d": 50})


if __name__ == "__main__":
    unittest.main()
