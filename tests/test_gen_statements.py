import importlib.util
from fractions import Fraction
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("gen_statements", ROOT / "scripts" / "gen_statements.py")
GEN = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GEN)

# Output of Leaps in Bounds' parse_radical(value).lean_args() at commit
# cbc48d5282a51b9dcf0d0cab440239f67dcbf9cc, recorded on 2026-12-05.
LEAPS_ARGS = {
    22: (49, 10), 23: (5, 1), 24: (26, 5), 25: (53, 10), 26: (27, 5),
    27: (11, 2), 28: (28, 5), 29: (57, 10), 30: (29, 5), 31: (59, 10),
    32: (59, 10), 33: (6, 1), 34: (61, 10), 35: (31, 5), 36: (63, 10),
}


def lean_thresholds() -> dict[int, Fraction]:
    """olerRationalCenterThreshold as defined in the ported Oler.lean."""
    text = (ROOT / "LeanComputationalGeometry/Extremal/Packing/Oler.lean").read_text()
    body = text[text.index("def olerRationalCenterThreshold"):]
    body = body[: body.index("| _ =>")]
    pairs = re.findall(r"\|\s*(\d+)\s*=>\s*(\d+)(?:\s*/\s*(\d+))?", body)
    return {int(n): Fraction(int(a), int(d or 1)) for n, a, d in pairs}


class GeneratorTests(unittest.TestCase):
    def test_committed_files_are_generated(self):
        self.assertEqual(GEN.main(["--check"]), 0)

    def test_arguments_match_leaps_canonical_form(self):
        self.assertEqual({n: GEN.lean_args(v) for n, v in GEN.BOUNDS.items()}, LEAPS_ARGS)

    def test_values_are_one_plus_ported_thresholds(self):
        thresholds = lean_thresholds()
        self.assertEqual(set(thresholds), set(range(22, 37)))
        for n, value in GEN.BOUNDS.items():
            with self.subTest(n=n):
                self.assertEqual(Fraction(value), 1 + thresholds[n])

    def test_every_statement_names_its_own_n(self):
        challenge = (ROOT / "Challenge.lean").read_text()
        for n in GEN.BOUNDS:
            block = challenge[challenge.index(f"theorem packing{n}_lower"):]
            block = block[: block.index("sorry")]
            self.assertIn(f"Fin {n} →", block)

    def test_general_theorems_come_first_and_are_holes_in_challenge(self):
        challenge = (ROOT / "Challenge.lean").read_text()
        solution = (ROOT / "Solution.lean").read_text()
        self.assertEqual([g[0] for g in GEN.GENERAL], [
            "folkman_graham_oler_inequality", "oler_inequality_in_disk",
            "unit_disk_packing_count_bound", "unit_disk_packing_radius_lower_bound"])
        for thm, _, stmt, _ in GEN.GENERAL:
            with self.subTest(thm=thm):
                self.assertIn(f"theorem {thm} {stmt} := by\n  sorry\n", challenge)
                self.assertIn(f"theorem {thm} {stmt} :=", solution)
        # No definitions of this project in the general statements.
        for word in ("PlanarSimplicialComplex", "UnfoldedPacking", "olerFunctional",
                     "ComputationalGeometry"):
            self.assertNotIn(word, challenge)

    def test_candidates_match_comparator_and_bounds(self):
        import json
        config = json.loads((ROOT / "comparator.json").read_text())
        self.assertEqual(config["theorem_names"], GEN.theorem_names())
        self.assertEqual(config["theorem_names"][4:],
                         [f"LeanCirclePacking.packing{n}_lower" for n in GEN.BOUNDS])
        folder = ROOT / "certificates" / "leaps-in-bounds" / "circle-in-circle"
        for n, value in GEN.BOUNDS.items():
            with self.subTest(n=n):
                text = (folder / f"circle-in-circle-{n}-lower-{value.replace('.', 'p')}.yml").read_text()
                self.assertIn(f"constant: circle-in-circle-{n}\n", text)
                self.assertIn(f"value: '{value}'\n", text)
                self.assertIn(f"theorem: LeanCirclePacking.packing{n}_lower\n", text)
                commit = re.search(r"LeanCirclePacking/blob/([^/]+)/Challenge.lean", text).group(1)
                self.assertTrue(commit == "PENDING" or re.fullmatch(r"[0-9a-f]{40}", commit))


if __name__ == "__main__":
    unittest.main()
