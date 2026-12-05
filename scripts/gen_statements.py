#!/usr/bin/env python3
"""Generate Challenge.lean, Solution.lean, comparator.json and the statement-match files.

The public theorems are four general forms of Oler's inequality (`GENERAL`),
stated with Mathlib definitions only, and fifteen `circle-in-circle-n` lower
bounds derived from them, in the form of Leaps in Bounds'
`RadicalLowerBound n terms d` with every definition unfolded to Mathlib. `terms` and `d` are the canonical form that Leaps in
Bounds' checker (`parse_radical(value).lean_args()`) produces for the decimal
value: the fraction is reduced, so 5.2 is `[(26, 1)] 5`.

Run `python3 scripts/gen_statements.py --check` to confirm that the committed
files are what this script generates.
"""
from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]

# n -> decimal value of the lower bound, equal to 1 + olerRationalCenterThreshold n.
BOUNDS = {
    22: "4.9", 23: "5", 24: "5.2", 25: "5.3", 26: "5.4", 27: "5.5", 28: "5.6",
    29: "5.7", 30: "5.8", 31: "5.9", 32: "5.9", 33: "6", 34: "6.1", 35: "6.2",
    36: "6.3",
}


# The packing hypothesis of Leaps in Bounds' `IsPacking R c`, written out.
PACKING_HYPOTHESIS = """0 ≤ R ∧
      (∀ i, Metric.closedBall (c i) 1 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)"""

# The quantities of the Folkman–Graham inequality, as `let` bindings over
# `x : Fin n → EuclideanSpace ℝ (Fin 2)` and `faces : Finset (Finset (Fin n))`.
COMPLEX_QUANTITIES = """let V := faces.filter fun s => s.card = 1
    let E := faces.filter fun s => s.card = 2
    let F := faces.filter fun s => s.card = 3
    let area : ℝ := (∑ t ∈ F, MeasureTheory.volume (convexHull ℝ (x '' ↑t))).toReal
    let length : Finset (Fin n) → ℝ := fun e => (∑ i ∈ e, ∑ j ∈ e, dist (x i) (x j)) / 2
    let perimeter : ℝ := ∑ e ∈ E, ((2 - (F.filter fun t => e ⊆ t).card : ℕ) : ℝ) * length e
    let euler : ℤ := (V.card : ℤ) - E.card + F.card"""

# (name, docstring, statement after the name, proof)
GENERAL = [
    ("folkman_graham_oler_inequality",
     """/-- Oler's inequality in the form of Folkman and Graham (1969), for a finite
planar simplicial complex whose vertices are pairwise at least one apart.

`faces` is a finite planar simplicial complex on the points `x i`: every face
is a nonempty set of at most three indices (`h_nonempty`, `h_card`) whose
points are affinely independent (`h_affine`); every nonempty subset of a face
is a face (`h_closed`); and the convex hulls of two faces meet exactly in the
convex hull of their common face, the empty set if they share no index
(`h_meet`). The points `x i` are distinct (`h_injective`), and two distinct
indices that occur in faces are at distance at least one (`h_sep`). Holes,
isolated vertices, isolated edges and several components are allowed; no
connectivity, convexity or general position is assumed.

`V`, `E` and `F` are the vertices, edges and triangles; `area` is the sum of
the Lebesgue areas of the triangles; `length e` is `dist (x a) (x b)` for
`e = {a, b}`, since the double sum counts each ordered pair once; `perimeter`
counts each edge `2 - k` times, where `k` is the number of triangles that
contain it, so an isolated edge counts twice and an edge between two triangles
not at all (`k ≤ 2` in a planar complex, so the subtraction in `ℕ` never
truncates); `euler` is the Euler characteristic `|V| - |E| + |F|`. Then
`|V| ≤ (2/√3) area + perimeter / 2 + euler`. -/""",
     """{n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (faces : Finset (Finset (Fin n)))
    (h_injective : Function.Injective x)
    (h_nonempty : ∀ s ∈ faces, s.Nonempty)
    (h_card : ∀ s ∈ faces, s.card ≤ 3)
    (h_affine : ∀ s ∈ faces, AffineIndependent ℝ (fun i : {i // i ∈ s} => x i))
    (h_closed : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces)
    (h_meet : ∀ s ∈ faces, ∀ t ∈ faces,
      convexHull ℝ (x '' ↑s) ∩ convexHull ℝ (x '' ↑t) = convexHull ℝ (x '' ↑(s ∩ t)))
    (h_sep : ∀ i ∈ faces.biUnion id, ∀ j ∈ faces.biUnion id,
      i ≠ j → 1 ≤ dist (x i) (x j)) :
    """ + COMPLEX_QUANTITIES + """
    (V.card : ℝ) ≤ 2 / Real.sqrt 3 * area + perimeter / 2 + euler""",
     """by
  let K : PlanarSimplicialComplex x :=
    { faces := faces
      vertices_injective := h_injective
      face_nonempty := fun s hs => h_nonempty s hs
      face_card_le_three := fun s hs => h_card s hs
      face_affineIndependent := fun s hs => h_affine s hs
      face_closed := fun s t hs hts ht => h_closed s hs t hts ht
      geometric_intersection := fun s t hs ht => h_meet s hs t ht }
  exact PlanarSimplicialComplex.oler_global_bound K h_sep"""),
    ("oler_inequality_in_disk",
     """/-- Oler's inequality for points in a disk: `n` points pairwise at least one
apart in the closed disk of radius `ρ` about the origin satisfy
`n ≤ (2/√3) π ρ² + π ρ + 1`. The points need not be in general position: they
may be collinear, and `n = 0, 1, 2` are included. -/""",
     """{n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (h_sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h_points : ∀ i, ‖x i‖ ≤ ρ) :
    (n : ℝ) ≤ 2 / Real.sqrt 3 * (Real.pi * ρ ^ 2) + Real.pi * ρ + 1""",
     """PlanarSimplicialComplex.oler_bound_in_disk x h_sep hρ h_points"""),
    ("unit_disk_packing_count_bound",
     """/-- Oler's inequality for packings of unit disks in a disk. If `n ≥ 1` closed
unit disks about the points `c i` lie in the closed disk of radius `R` about
the origin and their open interiors are pairwise disjoint, which is Leaps in
Bounds' `IsPacking R c` written out, then
`n ≤ π (R - 1)² / (2√3) + π (R - 1) / 2 + 1`. The hypothesis `n ≥ 1` gives
`R ≥ 1`. -/""",
     """{n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h_packing : """ + PACKING_HYPOTHESIS + """) :
    (n : ℝ) ≤ Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) + Real.pi * (R - 1) / 2 + 1""",
     """by
  obtain ⟨hint, hR⟩ := circleInCircle_of_unfoldedPacking hn h_packing
  exact PlanarSimplicialComplex.oler_unit_circle_packing_bound c hint.2 hR hint.1"""),
    ("unit_disk_packing_radius_lower_bound",
     """/-- The previous inequality solved for `R`: a packing of `n ≥ 1` unit disks, in
the same sense, in a disk of radius `R` has
`R ≥ 1 - √3/2 + √(3/4 + (2√3/π)(n - 1))`. -/""",
     """{n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h_packing : """ + PACKING_HYPOTHESIS + """) :
    1 - Real.sqrt 3 / 2 + Real.sqrt (3 / 4 + 2 * Real.sqrt 3 / Real.pi * ((n : ℝ) - 1)) ≤ R""",
     """by
  have h := oler_packing_radius_lower_bound hn h_packing
  linarith"""),
]

# The two general theorems whose hypothesis is `IsPacking R c`, and their conclusions.
PACKING_CONCLUSIONS = {
    "unit_disk_packing_count_bound":
        "(n : ℝ) ≤ Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) + Real.pi * (R - 1) / 2 + 1",
    "unit_disk_packing_radius_lower_bound":
        "1 - Real.sqrt 3 / 2 + Real.sqrt (3 / 4 + 2 * Real.sqrt 3 / Real.pi * ((n : ℝ) - 1)) ≤ R",
}


def theorem_names() -> list[str]:
    return ([f"LeanCirclePacking.{g[0]}" for g in GENERAL] +
            [f"LeanCirclePacking.{name(n)}" for n in BOUNDS])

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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Oler's inequality and lower bounds for packing unit circles in a circle

The main result is Oler's inequality (Oler 1961), in the general form of
Folkman and Graham (1969) for finite planar simplicial complexes
(`folkman_graham_oler_inequality`). Its specializations follow: to any finite
set of points pairwise at least one apart in a disk, with no general-position
assumption (`oler_inequality_in_disk`); to packings of unit disks in a disk
(`unit_disk_packing_count_bound`); and to a lower bound on the radius of the
container (`unit_disk_packing_radius_lower_bound`). These are formalizations
of known theorems.

As applications, the fifteen theorems `packing22_lower` to `packing36_lower`
say `R(n) ≥ v` for `n` from 22 to 36, where `R(n)` is the radius of the
smallest circle that holds `n` closed unit disks with pairwise disjoint
interiors. Each is Leaps in Bounds' statement
`LeapsInBounds.CircleInCircle.RadicalLowerBound n [(a, 1)] d`, with
`v = a / d`, written out in Mathlib's definitions: for every radius `R` and
centers `c`, if every closed unit disk about `c i` lies in the closed disk of
radius `R` about the origin and the open unit disks are pairwise disjoint,
then `v ≤ R`. They are lower bounds only, not optimal values.

Every statement uses Mathlib's definitions only. The `sorry` holes are
intentional: this file is the Comparator challenge, and `Solution.lean` proves
the same declarations.
-/

namespace LeanCirclePacking
"""

HEADER_SOLUTION = """module

public import LeanCirclePacking

@[expose] public section

/-! Proofs of the declarations in `Challenge.lean`. The four general theorems
apply the ported proofs of Oler's inequality
(`ComputationalGeometry.PlanarSimplicialComplex.oler_global_bound` and its
corollaries); the first builds the library's `PlanarSimplicialComplex` from
the hypotheses, and the statement is the library's by definition. Each lower
bound applies `LeanCirclePacking.oler_packing_radius_gt_rational_threshold`
and evaluates the threshold. -/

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
`RadicalLowerBound`, or, for the two general packing theorems, that their
hypothesis is the snapshot's `IsPacking R c`.
`research/leaps-external/StatementMatch.lean` makes the same checks against
the real files, inside the Leaps in Bounds project.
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
trusted `RadicalLowerBound` statement there, or, for the two general packing
theorems, that their hypothesis is the trusted `IsPacking R c`. Generated by
`scripts/gen_statements.py`.
-/

namespace LeanCirclePackingStatementMatch
"""


def challenge() -> str:
    parts = [HEADER_CHALLENGE]
    for thm, doc, stmt, _ in GENERAL:
        parts.append(f"\n{doc}\ntheorem {thm} {stmt} := by\n  sorry\n")
    for n in BOUNDS:
        parts.append(f"\n/-- `R({n}) ≥ {BOUNDS[n]}`. -/\ntheorem {name(n)} :\n{statement(n)} := by\n  sorry\n")
    parts.append("\nend LeanCirclePacking\n")
    return "".join(parts)


def solution() -> str:
    parts = [HEADER_SOLUTION]
    for thm, _, stmt, proof in GENERAL:
        parts.append(f"\ntheorem {thm} {stmt} :=\n  {proof}\n" if not proof.startswith("by")
                     else f"\ntheorem {thm} {stmt} := {proof}\n")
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


def packing_match(thm: str, plane: str) -> str:
    """The type of a general packing theorem, with `IsPacking R c` as its hypothesis."""
    return (f"    ∀ {{n : ℕ}}, 1 ≤ n → ∀ {{R : ℝ}} {{c : Fin n → {plane}}},\n"
            f"      LeapsInBounds.CircleInCircle.IsPacking R c →\n"
            f"        {PACKING_CONCLUSIONS[thm]}")


def match() -> str:
    parts = [HEADER_MATCH]
    for thm in PACKING_CONCLUSIONS:
        parts.append(
            f"\ntheorem {thm}_hypothesis_is_isPacking :\n"
            f"    (type_of% @LeanCirclePacking.{thm}) ↔\n"
            f"{packing_match(thm, 'LeapsInBounds.CircleInCircle.Plane')} :=\n"
            f"  Iff.rfl\n")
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
    for thm, _, stmt, _ in GENERAL:
        if thm not in PACKING_CONCLUSIONS:
            continue
        stmt_type = "∀ " + stmt.replace(") :\n    ", "),\n    ", 1)
        stmt_type = stmt_type.replace("(hn :", "(_ :").replace("(h_packing :", "(_ :")
        parts.append(
            f"\nexample :\n  ({stmt_type}) ↔\n"
            f"{packing_match(thm, 'LeapsInBounds.CircleInCircle.Plane')} :=\n"
            f"  Iff.rfl\n")
    for n in BOUNDS:
        a, d = lean_args(BOUNDS[n])
        parts.append(
            f"\nexample :\n  (\n{statement(n, '    ')}) ↔\n"
            f"    LeapsInBounds.CircleInCircle.RadicalLowerBound {n} [({a}, 1)] {d} :=\n"
            f"  Iff.rfl\n")
    parts.append("\nend LeanCirclePackingStatementMatch\n")
    return "".join(parts)


SANITY_HEADER = """module

public import Challenge

@[expose] public section

/-!
# The general statements are satisfiable and sharp in small cases

Checks on the statements of `Challenge.lean`, not on their proofs: no `sorry`
of the Challenge is used, only the types of its declarations (`type_of%`).

* Two points at distance one, with faces `{0}`, `{1}`, `{0, 1}`, satisfy every
  hypothesis of `folkman_graham_oler_inequality`, and its two sides are equal
  there: `|V| = 2`, `area = 0`, `perimeter = 2` (an isolated edge counts
  twice), `euler = 1`.
* One point (or one unit disk at the origin, `R = 1`) satisfies the hypotheses
  of the other three general theorems, and each bound is equal to `1` there.

Each `example` applies the Challenge statement to the configuration and gives
the result an explicit type, so a change to a hypothesis or a quantity in the
Challenge breaks this file. Generated by `scripts/gen_statements.py`.
-/

namespace LeanCirclePackingSanity

/-- Two points at distance one. -/
noncomputable def edgePoints : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, EuclideanSpace.single 0 1]

/-- The complex of one edge and its two vertices. -/
def edgeFaces : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

theorem edgePoints_dist : dist (edgePoints 0) (edgePoints 1) = 1 := by
  simp [edgePoints, EuclideanSpace.dist_eq]

theorem edgePoints_ne : edgePoints 0 ≠ edgePoints 1 := by
  intro h
  have := edgePoints_dist
  rw [h, dist_self] at this
  norm_num at this

theorem edgePoints_injective : Function.Injective edgePoints := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h edgePoints_ne
  · exact absurd h.symm edgePoints_ne
  · rfl

theorem edgeFaces_nonempty : ∀ s ∈ edgeFaces, s.Nonempty := by decide

theorem edgeFaces_card : ∀ s ∈ edgeFaces, s.card ≤ 3 := by decide

theorem edgeFaces_affine :
    ∀ s ∈ edgeFaces, AffineIndependent ℝ (fun i : {i // i ∈ s} => edgePoints i) := by
  intro s hs
  simp only [edgeFaces, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · have : Subsingleton {i // i ∈ ({0} : Finset (Fin 2))} :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
        simp only [Finset.mem_singleton] at ha hb; simp only [ha, hb])⟩
    exact affineIndependent_of_subsingleton ℝ _
  · have : Subsingleton {i // i ∈ ({1} : Finset (Fin 2))} :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
        simp only [Finset.mem_singleton] at ha hb; simp only [ha, hb])⟩
    exact affineIndependent_of_subsingleton ℝ _
  · let e : {i // i ∈ ({0, 1} : Finset (Fin 2))} ≃ Fin 2 :=
      Equiv.subtypeUnivEquiv (by decide)
    have h2 : AffineIndependent ℝ edgePoints := by
      have := affineIndependent_of_ne ℝ edgePoints_ne
      convert this using 1
      ext i : 1
      fin_cases i <;> rfl
    exact (affineIndependent_equiv e).mpr h2

theorem edgeFaces_closed : ∀ s ∈ edgeFaces, ∀ t ⊆ s, t.Nonempty → t ∈ edgeFaces := by
  decide

theorem edgeFaces_meet : ∀ s ∈ edgeFaces, ∀ t ∈ edgeFaces,
    convexHull ℝ (edgePoints '' ↑s) ∩ convexHull ℝ (edgePoints '' ↑t) =
      convexHull ℝ (edgePoints '' ↑(s ∩ t)) := by
  have hne := edgePoints_ne
  have h0 : edgePoints 0 ∈ segment ℝ (edgePoints 0) (edgePoints 1) := left_mem_segment ℝ _ _
  have h1 : edgePoints 1 ∈ segment ℝ (edgePoints 0) (edgePoints 1) := right_mem_segment ℝ _ _
  intro s hs t ht
  simp only [edgeFaces, Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    simp [Finset.coe_insert, Set.image_insert_eq, convexHull_pair, hne, hne.symm, h0, h1]

theorem edgeFaces_sep : ∀ i ∈ edgeFaces.biUnion id, ∀ j ∈ edgeFaces.biUnion id,
    i ≠ j → 1 ≤ dist (edgePoints i) (edgePoints j) := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp [edgePoints_dist]
  · simp [dist_comm, edgePoints_dist]
  · exact absurd rfl hij
"""


def sanity() -> str:
    quantities = COMPLEX_QUANTITIES.replace("Fin n", "Fin 2")
    edge_type = (
        "    let x := edgePoints\n"
        "    let faces := edgeFaces\n"
        f"    {quantities}\n")
    parts = [SANITY_HEADER]
    parts.append(
        "\n/-- The unit edge attains equality in the Folkman–Graham inequality. -/\n"
        "theorem unit_edge_equality :\n" + edge_type +
        "    (V.card : ℝ) = 2 / Real.sqrt 3 * area + perimeter / 2 + euler := by\n"
        "  intro x faces V E F area length perimeter euler\n"
        "  have hV : V = {{0}, {1}} := by decide\n"
        "  have hE : E = {{0, 1}} := by decide\n"
        "  have hF : F = ∅ := by decide\n"
        "  have hlen : length {0, 1} = 1 := by\n"
        "    simp only [length, x]\n"
        "    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide),\n"
        "      Finset.sum_pair (by decide)]\n"
        "    rw [dist_comm (edgePoints 1) (edgePoints 0), edgePoints_dist]\n"
        "    simp\n"
        "  have harea : area = 0 := by simp [area, hF]\n"
        "  have hper : perimeter = 2 := by\n"
        "    simp only [perimeter, hE, hF, Finset.sum_singleton, Finset.filter_empty,\n"
        "      Finset.card_empty]\n"
        "    rw [hlen]\n"
        "    norm_num\n"
        "  have heuler : euler = 1 := by\n"
        "    simp only [euler, hV, hE, hF]\n"
        "    decide\n"
        "  rw [harea, hper, heuler, hV]\n"
        "  norm_num\n")
    parts.append(
        "\n/-- The unit edge satisfies every hypothesis of the Challenge statement. -/\n"
        "example (H : type_of% @LeanCirclePacking.folkman_graham_oler_inequality) :\n" + edge_type +
        "    (V.card : ℝ) ≤ 2 / Real.sqrt 3 * area + perimeter / 2 + euler :=\n"
        "  H edgePoints edgeFaces edgePoints_injective edgeFaces_nonempty edgeFaces_card\n"
        "    edgeFaces_affine edgeFaces_closed edgeFaces_meet edgeFaces_sep\n")
    parts.append(r"""
/-- One point at the origin, `ρ = 0`: the disk bound is `1`. -/
example (H : type_of% @LeanCirclePacking.oler_inequality_in_disk) :
    ((1 : ℕ) : ℝ) ≤ 2 / Real.sqrt 3 * (Real.pi * 0 ^ 2) + Real.pi * 0 + 1 :=
  H (fun _ : Fin 1 => 0) (fun i j h => absurd (Subsingleton.elim i j) h) le_rfl
    (fun _ => by simp)

example : 2 / Real.sqrt 3 * (Real.pi * 0 ^ 2) + Real.pi * 0 + 1 = (1 : ℝ) := by simp

/-- One unit disk at the origin satisfies the packing hypothesis with `R = 1`. -/
theorem one_disk_packing :
    0 ≤ (1 : ℝ) ∧
      (∀ i, Metric.closedBall ((fun _ : Fin 1 => (0 : EuclideanSpace ℝ (Fin 2))) i) 1 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ∀ i j, i ≠ j → Disjoint
        (Metric.ball ((fun _ : Fin 1 => (0 : EuclideanSpace ℝ (Fin 2))) i) 1)
        (Metric.ball ((fun _ : Fin 1 => (0 : EuclideanSpace ℝ (Fin 2))) j) 1) :=
  ⟨zero_le_one, fun _ => subset_rfl, fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- One unit disk, `R = 1`: the count bound is `1`. -/
example (H : type_of% @LeanCirclePacking.unit_disk_packing_count_bound) :
    ((1 : ℕ) : ℝ) ≤ Real.pi * (1 - 1) ^ 2 / (2 * Real.sqrt 3) + Real.pi * (1 - 1) / 2 + 1 :=
  H le_rfl one_disk_packing

example : Real.pi * (1 - 1) ^ 2 / (2 * Real.sqrt 3) + Real.pi * (1 - 1) / 2 + 1 = (1 : ℝ) := by
  simp

/-- One unit disk, `R = 1`: the radius bound is `1`. -/
example (H : type_of% @LeanCirclePacking.unit_disk_packing_radius_lower_bound) :
    1 - Real.sqrt 3 / 2 +
      Real.sqrt (3 / 4 + 2 * Real.sqrt 3 / Real.pi * (((1 : ℕ) : ℝ) - 1)) ≤ 1 :=
  H le_rfl one_disk_packing

example : 1 - Real.sqrt 3 / 2 +
    Real.sqrt (3 / 4 + 2 * Real.sqrt 3 / Real.pi * (((1 : ℕ) : ℝ) - 1)) = 1 := by
  have h : (3 / 4 : ℝ) = (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [Nat.cast_one, sub_self, mul_zero, add_zero]
  rw [h, Real.sqrt_sq (by positivity)]
  ring

end LeanCirclePackingSanity
""")
    return "".join(parts)


def comparator() -> str:
    config = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": theorem_names(),
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }
    return json.dumps(config, indent=2, ensure_ascii=False) + "\n"


FILES = {
    "Challenge.lean": challenge,
    "Solution.lean": solution,
    "ExternalStatementMatch.lean": match,
    "research/leaps-external/StatementMatch.lean": external,
    "comparator.json": comparator,
    "StatementSanity.lean": sanity,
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
