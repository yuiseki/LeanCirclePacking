import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch

MODULE_PATH = Path(__file__).resolve().parents[1] / "scripts" / "compare_statements.py"
SPEC = importlib.util.spec_from_file_location("compare_statements", MODULE_PATH)
COMPARE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(COMPARE)


class CompareStatementsTests(unittest.TestCase):
    def fake(self, solution_override: dict[str, str]):
        def types(module, names):
            out = {n: f"h\tT({n})" for n in names}
            if module == "Solution":
                out.update(solution_override)
            return out
        return types

    def test_identical_types_pass(self):
        with patch.object(COMPARE, "types", self.fake({})):
            self.assertEqual(COMPARE.main([]), 0)

    def test_a_different_type_fails(self):
        name = "LeanCirclePacking.folkman_graham_oler_inequality"
        with patch.object(COMPARE, "types", self.fake({name: "h\tother"})):
            self.assertEqual(COMPARE.main([]), 1)

    def test_a_missing_declaration_fails(self):
        name = "LeanCirclePacking.packing36_lower"
        with patch.object(COMPARE, "types", self.fake({name: "MISSING"})):
            self.assertEqual(COMPARE.main([]), 1)


if __name__ == "__main__":
    unittest.main()
