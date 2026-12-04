module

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
