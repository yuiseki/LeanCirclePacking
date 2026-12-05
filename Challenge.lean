module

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

/-- Oler's inequality in the form of Folkman and Graham (1969), for a finite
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
`|V| ≤ (2/√3) area + perimeter / 2 + euler`. -/
theorem folkman_graham_oler_inequality {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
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
    let V := faces.filter fun s => s.card = 1
    let E := faces.filter fun s => s.card = 2
    let F := faces.filter fun s => s.card = 3
    let area : ℝ := (∑ t ∈ F, MeasureTheory.volume (convexHull ℝ (x '' ↑t))).toReal
    let length : Finset (Fin n) → ℝ := fun e => (∑ i ∈ e, ∑ j ∈ e, dist (x i) (x j)) / 2
    let perimeter : ℝ := ∑ e ∈ E, ((2 - (F.filter fun t => e ⊆ t).card : ℕ) : ℝ) * length e
    let euler : ℤ := (V.card : ℤ) - E.card + F.card
    (V.card : ℝ) ≤ 2 / Real.sqrt 3 * area + perimeter / 2 + euler := by
  sorry

/-- Oler's inequality for points in a disk: `n` points pairwise at least one
apart in the closed disk of radius `ρ` about the origin satisfy
`n ≤ (2/√3) π ρ² + π ρ + 1`. The points need not be in general position: they
may be collinear, and `n = 0, 1, 2` are included. -/
theorem oler_inequality_in_disk {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (h_sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h_points : ∀ i, ‖x i‖ ≤ ρ) :
    (n : ℝ) ≤ 2 / Real.sqrt 3 * (Real.pi * ρ ^ 2) + Real.pi * ρ + 1 := by
  sorry

/-- Oler's inequality for packings of unit disks in a disk. If `n ≥ 1` closed
unit disks about the points `c i` lie in the closed disk of radius `R` about
the origin and their open interiors are pairwise disjoint, which is Leaps in
Bounds' `IsPacking R c` written out, then
`n ≤ π (R - 1)² / (2√3) + π (R - 1) / 2 + 1`. The hypothesis `n ≥ 1` gives
`R ≥ 1`. -/
theorem unit_disk_packing_count_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h_packing : 0 ≤ R ∧
      (∀ i, Metric.closedBall (c i) 1 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) :
    (n : ℝ) ≤ Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) + Real.pi * (R - 1) / 2 + 1 := by
  sorry

/-- The previous inequality solved for `R`: a packing of `n ≥ 1` unit disks, in
the same sense, in a disk of radius `R` has
`R ≥ 1 - √3/2 + √(3/4 + (2√3/π)(n - 1))`. -/
theorem unit_disk_packing_radius_lower_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h_packing : 0 ≤ R ∧
      (∀ i, Metric.closedBall (c i) 1 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) :
    1 - Real.sqrt 3 / 2 + Real.sqrt (3 / 4 + 2 * Real.sqrt 3 / Real.pi * ((n : ℝ) - 1)) ≤ R := by
  sorry

/-- `R(22) ≥ 4.9`. -/
theorem packing22_lower :
    ∀ R : ℝ, ∀ c : Fin 22 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(49, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(23) ≥ 5`. -/
theorem packing23_lower :
    ∀ R : ℝ, ∀ c : Fin 23 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(5, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((1 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(24) ≥ 5.2`. -/
theorem packing24_lower :
    ∀ R : ℝ, ∀ c : Fin 24 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(26, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(25) ≥ 5.3`. -/
theorem packing25_lower :
    ∀ R : ℝ, ∀ c : Fin 25 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(53, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(26) ≥ 5.4`. -/
theorem packing26_lower :
    ∀ R : ℝ, ∀ c : Fin 26 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(27, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(27) ≥ 5.5`. -/
theorem packing27_lower :
    ∀ R : ℝ, ∀ c : Fin 27 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(11, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((2 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(28) ≥ 5.6`. -/
theorem packing28_lower :
    ∀ R : ℝ, ∀ c : Fin 28 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(28, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(29) ≥ 5.7`. -/
theorem packing29_lower :
    ∀ R : ℝ, ∀ c : Fin 29 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(57, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(30) ≥ 5.8`. -/
theorem packing30_lower :
    ∀ R : ℝ, ∀ c : Fin 30 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(29, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(31) ≥ 5.9`. -/
theorem packing31_lower :
    ∀ R : ℝ, ∀ c : Fin 31 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(59, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(32) ≥ 5.9`. -/
theorem packing32_lower :
    ∀ R : ℝ, ∀ c : Fin 32 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(59, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(33) ≥ 6`. -/
theorem packing33_lower :
    ∀ R : ℝ, ∀ c : Fin 33 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(6, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((1 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(34) ≥ 6.1`. -/
theorem packing34_lower :
    ∀ R : ℝ, ∀ c : Fin 34 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(61, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(35) ≥ 6.2`. -/
theorem packing35_lower :
    ∀ R : ℝ, ∀ c : Fin 35 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(31, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  sorry

/-- `R(36) ≥ 6.3`. -/
theorem packing36_lower :
    ∀ R : ℝ, ∀ c : Fin 36 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(63, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  sorry

end LeanCirclePacking
