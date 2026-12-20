import unittest

from tilelang_verify.expr import SpecExpressionError, expr_vars, parse_expr, rat_json


class ExprTests(unittest.TestCase):
    def test_load_and_add(self):
        node = parse_expr("A[k] + B[k]")
        self.assertEqual(
            node,
            {
                "op": "add",
                "args": [
                    {"op": "load", "tensor": "A", "indices": [{"op": "var", "name": "k"}]},
                    {"op": "load", "tensor": "B", "indices": [{"op": "var", "name": "k"}]},
                ],
            },
        )
        self.assertEqual(expr_vars(node), {"k"})

    def test_requires_modulo(self):
        node = parse_expr("N % 16 == 0")
        self.assertEqual(
            node,
            {
                "op": "eq",
                "args": [
                    {"op": "mod", "args": [{"op": "var", "name": "N"}, {"op": "int", "v": 16}]},
                    {"op": "int", "v": 0},
                ],
            },
        )

    def test_float_literal_fraction(self):
        self.assertEqual(rat_json(0.01), {"n": 1, "d": 100})
        self.assertEqual(
            parse_expr("max(A[k], 0.01)"),
            {
                "op": "max",
                "args": [
                    {"op": "load", "tensor": "A", "indices": [{"op": "var", "name": "k"}]},
                    {"op": "rat", "n": 1, "d": 100},
                ],
            },
        )

    def test_chained_comparison(self):
        node = parse_expr("0 <= k < N")
        self.assertEqual(node["op"], "and")
        self.assertEqual(node["args"][0]["op"], "le")
        self.assertEqual(node["args"][1]["op"], "lt")

    def test_multidim_load(self):
        node = parse_expr("A[i, j] * 2.0")
        self.assertEqual(node["op"], "mul")
        load = node["args"][0]
        self.assertEqual(load["tensor"], "A")
        self.assertEqual(len(load["indices"]), 2)

    def test_bool_ops_and_ite(self):
        node = parse_expr("ite(k < N and k >= 0, A[k], 0.0)")
        self.assertEqual(node["op"], "ite")
        self.assertEqual(node["args"][0]["op"], "and")

    def test_reject_bad_expression(self):
        with self.assertRaises(SpecExpressionError):
            parse_expr("sqrt(A[k])")
        with self.assertRaises(SpecExpressionError):
            parse_expr("A[k] +")


if __name__ == "__main__":
    unittest.main()
