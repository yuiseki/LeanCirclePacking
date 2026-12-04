module

public import LeanComputationalGeometry.Extremal.Packing.OlerComplex
public import LeanComputationalGeometry.Extremal.Packing.LeapsInBounds

@[expose] public section

/-!
# Oler bounds for packings in the Leaps in Bounds form

The Leaps in Bounds statement `LeapsInBounds.CircleInCircle.IsPacking R c`
asks for closed unit disks inside the closed disk of radius `R` about the
origin, with pairwise disjoint open unit disks. `UnfoldedPacking` is that
predicate with its definition written out in Mathlib's terms, so that the
public theorems mention no definition of this project.

The bridge to the center-coordinate predicate of the ported library is
`ComputationalGeometry.isBallPacking_iff_isCircleInCirclePacking`, the same
step used by `LeapsInBoundsCompat.isPacking_iff_internal`.
-/

namespace LeanCirclePacking

open ComputationalGeometry

/-- The Leaps in Bounds packing predicate, unfolded to Mathlib definitions. -/
abbrev UnfoldedPacking {n : ℕ} (R : ℝ) (c : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ R ∧
    (∀ i, Metric.closedBall (c i) 1 ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
    ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)

/-- A nonempty packing in the unfolded form gives the center-coordinate
packing predicate of the ported library, and a container radius at least one. -/
theorem circleInCircle_of_unfoldedPacking {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin 2)} (hc : UnfoldedPacking R c) :
    IsCircleInCirclePacking R c ∧ 1 ≤ R := by
  have hball : IsBallPacking (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) 1 c :=
    ⟨zero_le_one, hc.2.1, hc.2.2⟩
  have hint := isBallPacking_iff_isCircleInCirclePacking.mp hball
  exact ⟨hint, one_le_radius_of_isCircleInCirclePacking hn hint⟩

/-- Oler's inequality for an arbitrary packing of `n ≥ 1` unit disks in a
disk of radius `R`, in the closed form of the README:
`R ≥ 1 - √3/2 + √(3/4 + (2√3/π)(n - 1))`. No general-position assumption. -/
theorem oler_packing_radius_lower_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin 2)} (hc : UnfoldedPacking R c) :
    1 + (Real.sqrt (3 / 4 + (2 * Real.sqrt 3 / Real.pi) * ((n : ℝ) - 1)) -
      Real.sqrt 3 / 2) ≤ R := by
  obtain ⟨hint, hR⟩ := circleInCircle_of_unfoldedPacking hn hc
  have hbound := PlanarSimplicialComplex.oler_unit_circle_packing_bound c hint.2 hR hint.1
  exact oler_unit_disk_container_radius_lower_bound hn hR hbound

/-- The rational thresholds of `olerRationalCenterThreshold`, shifted by the
unit radius, are strict lower bounds on the container radius for every
`22 ≤ n ≤ 36`. -/
theorem oler_packing_radius_gt_rational_threshold {n : ℕ} (hn₁ : 22 ≤ n) (hn₂ : n ≤ 36)
    {R : ℝ} {c : Fin n → EuclideanSpace ℝ (Fin 2)} (hc : UnfoldedPacking R c) :
    1 + (olerRationalCenterThreshold n : ℝ) < R := by
  obtain ⟨hint, hR⟩ := circleInCircle_of_unfoldedPacking (by omega) hc
  exact PlanarSimplicialComplex.oler_unit_circle_packing_radius_gt_rational_threshold
    hn₁ hn₂ hR c hint.2 hint.1

end LeanCirclePacking
