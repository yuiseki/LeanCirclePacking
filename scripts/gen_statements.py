#!/usr/bin/env python3
"""Generate Challenge.lean, Solution.lean and the statement-match files.

The fifteen public theorems state `circle-in-circle-n` lower bounds in the form
of Leaps in Bounds' `RadicalLowerBound n terms d`, with every definition
unfolded to Mathlib. `terms` and `d` are the canonical form that Leaps in
Bounds' checker (`parse_radical(value).lean_args()`) produces for the decimal
value: the fraction is reduced, so 5.2 is `[(26, 1)] 5`.

Run `python3 scripts/gen_statements.py --check` to confirm that the committed
files are what this script generates.
"""
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]

# n -> decimal value of the lower bound, equal to 1 + olerRationalCenterThreshold n.
BOUNDS = {
    22: "4.9", 23: "5", 24: "5.2", 25: "5.3", 26: "5.4", 27: "5.5", 28: "5.6",
    29: "5.7", 30: "5.8", 31: "5.9", 32: "5.9", 33: "6", 34: "6.1", 35: "6.2",
    36: "6.3",
}

LEAPS_COMMIT = "cbc48d5282a51b9dcf0d0cab440239f67dcbf9cc"


def lean_args(value: str) -> tuple[int, int]:
    """Numerator and denominator of a rational value, as Leaps writes them."""
    q = Fraction(value)
    return q.numerator, q.denominator


def name(n: int) -> str:
    return f"packing{n}_lower"


def statement(n: int, indent: str = "    ") -> str:
    a, d = lean_args(BOUNDS[n])
    return (
        f"{indent}∀ R : ℝ, ∀ c : Fin {n} → EuclideanSpace ℝ (Fin 2),\n"
        f"{indent}  (0 ≤ R ∧\n"
        f"{indent}    (∀ i, Metric.closedBall (c i) 1 ⊆\n"
        f"{indent}      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧\n"
        f"{indent}    ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →\n"
        f"{indent}  ((([({a}, 1)] : List (ℤ × ℕ)).map\n"
        f"{indent}    fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /\n"
        f"{indent}      (({d} : ℕ) : ℝ)) ≤ R"
    )


HEADER_CHALLENGE = """module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Lower bounds for packing unit circles in a circle

`R(n)` is the radius of the smallest circle that holds `n` closed unit disks
with pairwise disjoint interiors. Each theorem below says `R(n) ≥ v` for one
`n` from 22 to 36. It is Leaps in Bounds' statement
`LeapsInBounds.CircleInCircle.RadicalLowerBound n [(a, 1)] d`, with `v = a / d`,
written out in Mathlib's definitions: for every radius `R` and centers `c`,
if every closed unit disk about `c i` lies in the closed disk of radius `R`
about the origin and the open unit disks are pairwise disjoint, then `v ≤ R`.

The bounds follow from Oler's inequality. They are lower bounds only, not
optimal values. The `sorry` holes are intentional: this file is the
Comparator challenge, and `Solution.lean` proves the same declarations.
-/

namespace LeanCirclePacking
"""

HEADER_SOLUTION = """module

public import LeanCirclePacking

@[expose] public section

/-! Proofs of the declarations in `Challenge.lean`. Each one applies
`LeanCirclePacking.oler_packing_radius_gt_rational_threshold`, which rests on
the ported proof of Oler's inequality, and evaluates the threshold. -/

namespace LeanCirclePacking

open ComputationalGeometry
"""

HEADER_MATCH = f"""module

public import Challenge
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The Challenge statements are Leaps in Bounds' statements

A snapshot of the trusted definitions in Leaps in Bounds commit
`{LEAPS_COMMIT}`, files `formal/LeapsInBounds/Statements/Radical.lean` and
`formal/LeapsInBounds/Statements/CircleInCircle.lean`, copied so that the
check runs in this project's Lean version. Each theorem checks by `Iff.rfl`
that the type of a Challenge declaration is the snapshot's
`RadicalLowerBound`. `research/leaps-external/StatementMatch.lean` makes the
same check against the real files, inside the Leaps in Bounds project.
-/

namespace LeapsInBounds

noncomputable def radical (terms : List (ℤ × ℕ)) (d : ℕ) : ℝ :=
  (terms.map fun t => (t.1 : ℝ) * Real.sqrt t.2).sum / d

namespace CircleInCircle

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsPacking {{n : ℕ}} (R : ℝ) (c : Fin n → Plane) : Prop :=
  0 ≤ R ∧ (∀ i, Metric.closedBall (c i) 1 ⊆ Metric.closedBall (0 : Plane) R) ∧
    ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)

def LowerBound (n : ℕ) (a : ℝ) : Prop :=
  ∀ R, ∀ c : Fin n → Plane, IsPacking R c → a ≤ R

def RadicalLowerBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound n (radical terms d)

end CircleInCircle
end LeapsInBounds

namespace LeanCirclePacking
"""

HEADER_EXTERNAL = f"""module

public import LeapsInBounds.Statements.CircleInCircle

/-!
Run inside Leaps in Bounds' `formal/` project, at commit
`{LEAPS_COMMIT}` or later, with
`lake env lean path/to/StatementMatch.lean`. Each check states one
`Challenge.lean` theorem verbatim and confirms by `Iff.rfl` that it is the
trusted `RadicalLowerBound` statement there. Generated by
`scripts/gen_statements.py`.
-/

namespace LeanCirclePackingStatementMatch
"""


def challenge() -> str:
    parts = [HEADER_CHALLENGE]
    for n in BOUNDS:
        parts.append(f"\n/-- `R({n}) ≥ {BOUNDS[n]}`. -/\ntheorem {name(n)} :\n{statement(n)} := by\n  sorry\n")
    parts.append("\nend LeanCirclePacking\n")
    return "".join(parts)


def solution() -> str:
    parts = [HEADER_SOLUTION]
    for n in BOUNDS:
        parts.append(
            f"\ntheorem {name(n)} :\n{statement(n)} := by\n"
            f"  intro R c hc\n"
            f"  have h := oler_packing_radius_gt_rational_threshold (n := {n})\n"
            f"    (by norm_num) (by norm_num) hc\n"
            f"  norm_num [olerRationalCenterThreshold] at h ⊢\n"
            f"  linarith\n")
    parts.append("\nend LeanCirclePacking\n")
    return "".join(parts)


def match() -> str:
    parts = [HEADER_MATCH]
    for n in BOUNDS:
        a, d = lean_args(BOUNDS[n])
        parts.append(
            f"\ntheorem {name(n)}_matches_external :\n"
            f"    (type_of% LeanCirclePacking.{name(n)}) ↔\n"
            f"      LeapsInBounds.CircleInCircle.RadicalLowerBound {n} [({a}, 1)] {d} :=\n"
            f"  Iff.rfl\n")
    parts.append("\nend LeanCirclePacking\n")
    return "".join(parts)


def external() -> str:
    parts = [HEADER_EXTERNAL]
    for n in BOUNDS:
        a, d = lean_args(BOUNDS[n])
        parts.append(
            f"\nexample :\n  (\n{statement(n, '    ')}) ↔\n"
            f"    LeapsInBounds.CircleInCircle.RadicalLowerBound {n} [({a}, 1)] {d} :=\n"
            f"  Iff.rfl\n")
    parts.append("\nend LeanCirclePackingStatementMatch\n")
    return "".join(parts)


FILES = {
    "Challenge.lean": challenge,
    "Solution.lean": solution,
    "ExternalStatementMatch.lean": match,
    "research/leaps-external/StatementMatch.lean": external,
}


def main(args: list[str]) -> int:
    check = args == ["--check"]
    if args not in ([], ["--check"]):
        print("usage: gen_statements.py [--check]", file=sys.stderr)
        return 2
    stale = []
    for rel, make in FILES.items():
        path = ROOT / rel
        text = make()
        if check:
            if not path.exists() or path.read_text() != text:
                stale.append(rel)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    if stale:
        print("out of date: " + ", ".join(stale), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
