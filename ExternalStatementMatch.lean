module

public import Challenge
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The Challenge statements are Leaps in Bounds' statements

A snapshot of the trusted definitions in Leaps in Bounds commit
`cbc48d5282a51b9dcf0d0cab440239f67dcbf9cc`, files `formal/LeapsInBounds/Statements/Radical.lean` and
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

def IsPacking {n : ℕ} (R : ℝ) (c : Fin n → Plane) : Prop :=
  0 ≤ R ∧ (∀ i, Metric.closedBall (c i) 1 ⊆ Metric.closedBall (0 : Plane) R) ∧
    ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)

def LowerBound (n : ℕ) (a : ℝ) : Prop :=
  ∀ R, ∀ c : Fin n → Plane, IsPacking R c → a ≤ R

def RadicalLowerBound (n : ℕ) (terms : List (ℤ × ℕ)) (d : ℕ) : Prop :=
  LowerBound n (radical terms d)

end CircleInCircle
end LeapsInBounds

namespace LeanCirclePacking

theorem unit_disk_packing_count_bound_hypothesis_is_isPacking :
    (type_of% @LeanCirclePacking.unit_disk_packing_count_bound) ↔
    ∀ {n : ℕ}, 1 ≤ n → ∀ {R : ℝ} {c : Fin n → LeapsInBounds.CircleInCircle.Plane},
      LeapsInBounds.CircleInCircle.IsPacking R c →
        (n : ℝ) ≤ Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) + Real.pi * (R - 1) / 2 + 1 :=
  Iff.rfl

theorem unit_disk_packing_radius_lower_bound_hypothesis_is_isPacking :
    (type_of% @LeanCirclePacking.unit_disk_packing_radius_lower_bound) ↔
    ∀ {n : ℕ}, 1 ≤ n → ∀ {R : ℝ} {c : Fin n → LeapsInBounds.CircleInCircle.Plane},
      LeapsInBounds.CircleInCircle.IsPacking R c →
        1 - Real.sqrt 3 / 2 + Real.sqrt (3 / 4 + 2 * Real.sqrt 3 / Real.pi * ((n : ℝ) - 1)) ≤ R :=
  Iff.rfl

theorem packing22_lower_matches_external :
    (type_of% LeanCirclePacking.packing22_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 22 [(49, 1)] 10 :=
  Iff.rfl

theorem packing23_lower_matches_external :
    (type_of% LeanCirclePacking.packing23_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 23 [(5, 1)] 1 :=
  Iff.rfl

theorem packing24_lower_matches_external :
    (type_of% LeanCirclePacking.packing24_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 24 [(26, 1)] 5 :=
  Iff.rfl

theorem packing25_lower_matches_external :
    (type_of% LeanCirclePacking.packing25_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 25 [(53, 1)] 10 :=
  Iff.rfl

theorem packing26_lower_matches_external :
    (type_of% LeanCirclePacking.packing26_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 26 [(27, 1)] 5 :=
  Iff.rfl

theorem packing27_lower_matches_external :
    (type_of% LeanCirclePacking.packing27_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 27 [(11, 1)] 2 :=
  Iff.rfl

theorem packing28_lower_matches_external :
    (type_of% LeanCirclePacking.packing28_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 28 [(28, 1)] 5 :=
  Iff.rfl

theorem packing29_lower_matches_external :
    (type_of% LeanCirclePacking.packing29_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 29 [(57, 1)] 10 :=
  Iff.rfl

theorem packing30_lower_matches_external :
    (type_of% LeanCirclePacking.packing30_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 30 [(29, 1)] 5 :=
  Iff.rfl

theorem packing31_lower_matches_external :
    (type_of% LeanCirclePacking.packing31_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 31 [(59, 1)] 10 :=
  Iff.rfl

theorem packing32_lower_matches_external :
    (type_of% LeanCirclePacking.packing32_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 32 [(59, 1)] 10 :=
  Iff.rfl

theorem packing33_lower_matches_external :
    (type_of% LeanCirclePacking.packing33_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 33 [(6, 1)] 1 :=
  Iff.rfl

theorem packing34_lower_matches_external :
    (type_of% LeanCirclePacking.packing34_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 34 [(61, 1)] 10 :=
  Iff.rfl

theorem packing35_lower_matches_external :
    (type_of% LeanCirclePacking.packing35_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 35 [(31, 1)] 5 :=
  Iff.rfl

theorem packing36_lower_matches_external :
    (type_of% LeanCirclePacking.packing36_lower) ↔
      LeapsInBounds.CircleInCircle.RadicalLowerBound 36 [(63, 1)] 10 :=
  Iff.rfl

end LeanCirclePacking
