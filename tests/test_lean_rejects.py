"""Lean must reject wrong statements and thresholds.

For the general theorems, each case changes one hypothesis or constant of the
Challenge statement and runs the Solution's proof on it: the proof must fail,
so the proof establishes exactly the stated inequality and not a weaker or
differently shaped one.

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

GENERAL_CASE = """import LeanCirclePacking
namespace LeanCirclePacking
open ComputationalGeometry
theorem bad {stmt} := {proof}
end LeanCirclePacking
"""

# (theorem, text in its statement, replacement)
GENERAL_MUTATIONS = [
    ("folkman_graham_oler_inequality", "2 / Real.sqrt 3 * area", "1 / Real.sqrt 3 * area"),
    ("folkman_graham_oler_inequality", "i ≠ j → 1 ≤ dist", "i ≠ j → 1 / 2 ≤ dist"),
    ("folkman_graham_oler_inequality", "((2 - (F.filter", "((3 - (F.filter"),
    ("folkman_graham_oler_inequality", "= convexHull ℝ (x '' ↑(s ∩ t))",
     "= convexHull ℝ (x '' ↑s) ∩ convexHull ℝ (x '' ↑t)"),
    ("folkman_graham_oler_inequality", "s.card ≤ 3", "s.card ≤ 4"),
    ("folkman_graham_oler_inequality", "perimeter / 2 + euler", "perimeter / 2 + euler - 1"),
    ("oler_inequality_in_disk", "+ Real.pi * ρ + 1", "+ Real.pi * ρ"),
    ("oler_inequality_in_disk", "i ≠ j → 1 ≤ dist", "i ≠ j → 1 / 2 ≤ dist"),
    ("unit_disk_packing_count_bound", "(Metric.ball (c i) 1) (Metric.ball (c j) 1)",
     "(Metric.ball (c i) (1 / 2)) (Metric.ball (c j) (1 / 2))"),
    ("unit_disk_packing_count_bound", "(2 * Real.sqrt 3)", "(3 * Real.sqrt 3)"),
    ("unit_disk_packing_radius_lower_bound", "2 * Real.sqrt 3 / Real.pi",
     "4 * Real.sqrt 3 / Real.pi"),
]


def general(thm: str) -> tuple[str, str]:
    for name, _, stmt, proof in GEN.GENERAL:
        if name == thm:
            return stmt, proof
    raise KeyError(thm)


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

    def test_general_control_cases_are_accepted(self):
        for thm, _, stmt, proof in GEN.GENERAL:
            with self.subTest(thm=thm):
                result = lean(GENERAL_CASE.format(stmt=stmt, proof=proof))
                self.assertEqual(result.returncode, 0, result.stdout)

    def test_general_statements_with_one_change_are_not_proved(self):
        for thm, old, new in GENERAL_MUTATIONS:
            with self.subTest(thm=thm, change=new):
                stmt, proof = general(thm)
                self.assertIn(old, stmt)
                result = lean(GENERAL_CASE.format(stmt=stmt.replace(old, new), proof=proof))
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("error", result.stdout)
                self.assertNotIn("unexpected token", result.stdout)
                self.assertNotIn("Unknown identifier", result.stdout)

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
