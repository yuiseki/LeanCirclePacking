"""Lean must reject wrong statements and thresholds.

These tests need the project built (`lake build`); they are skipped when
`lake` is unavailable. Each case writes a small Lean file to a temporary
directory and expects `lake env lean` to fail on it.
"""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
import importlib.util

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("gen_statements", ROOT / "scripts" / "gen_statements.py")
GEN = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GEN)


def lean(source: str) -> subprocess.CompletedProcess:
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Case.lean"
        path.write_text(source)
        return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                              capture_output=True, text=True, check=False)


SOLUTION_CASE = """import LeanCirclePacking
open ComputationalGeometry LeanCirclePacking
theorem bad :
{stmt} := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := {n})
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith
"""

MATCH_CASE = """import ExternalStatementMatch
example : (type_of% LeanCirclePacking.{name}) ↔
    LeapsInBounds.CircleInCircle.RadicalLowerBound {n} [({a}, 1)] {d} := Iff.rfl
"""


@unittest.skipIf(shutil.which("lake") is None, "lake is not installed")
class LeanRejectsTests(unittest.TestCase):
    def test_control_case_is_accepted(self):
        stmt = GEN.statement(22)
        self.assertEqual(lean(SOLUTION_CASE.format(stmt=stmt, n=22)).returncode, 0)
        ok = MATCH_CASE.format(name="packing22_lower", n=22, a=49, d=10)
        self.assertEqual(lean(ok).returncode, 0)

    def test_threshold_above_the_certified_value_is_not_proved(self):
        # 5.0 for n = 22 is above the certified 4.9, so the proof must fail.
        stmt = GEN.statement(22).replace("[(49, 1)]", "[(5, 1)]").replace("((10 : ℕ)", "((1 : ℕ)")
        result = lean(SOLUTION_CASE.format(stmt=stmt, n=22))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("linarith failed", result.stdout)

    def test_statement_match_rejects_other_numbers(self):
        for n, a, d in [(22, 50, 10), (22, 49, 1), (23, 49, 10), (24, 52, 10)]:
            with self.subTest(n=n, a=a, d=d):
                name = "packing22_lower" if n != 24 else "packing24_lower"
                case = MATCH_CASE.format(name=name, n=n, a=a, d=d)
                result = lean(case)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Type mismatch", result.stdout)


if __name__ == "__main__":
    unittest.main()
