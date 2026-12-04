module

public import LeanCirclePacking

@[expose] public section

/-! Proofs of the declarations in `Challenge.lean`. Each one applies
`LeanCirclePacking.oler_packing_radius_gt_rational_threshold`, which rests on
the ported proof of Oler's inequality, and evaluates the threshold. -/

namespace LeanCirclePacking

open ComputationalGeometry

theorem packing22_lower :
    ∀ R : ℝ, ∀ c : Fin 22 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(49, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 22)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing23_lower :
    ∀ R : ℝ, ∀ c : Fin 23 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(5, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((1 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 23)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing24_lower :
    ∀ R : ℝ, ∀ c : Fin 24 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(26, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 24)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing25_lower :
    ∀ R : ℝ, ∀ c : Fin 25 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(53, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 25)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing26_lower :
    ∀ R : ℝ, ∀ c : Fin 26 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(27, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 26)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing27_lower :
    ∀ R : ℝ, ∀ c : Fin 27 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(11, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((2 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 27)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing28_lower :
    ∀ R : ℝ, ∀ c : Fin 28 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(28, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 28)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing29_lower :
    ∀ R : ℝ, ∀ c : Fin 29 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(57, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 29)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing30_lower :
    ∀ R : ℝ, ∀ c : Fin 30 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(29, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 30)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing31_lower :
    ∀ R : ℝ, ∀ c : Fin 31 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(59, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 31)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing32_lower :
    ∀ R : ℝ, ∀ c : Fin 32 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(59, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 32)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing33_lower :
    ∀ R : ℝ, ∀ c : Fin 33 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(6, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((1 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 33)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing34_lower :
    ∀ R : ℝ, ∀ c : Fin 34 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(61, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 34)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing35_lower :
    ∀ R : ℝ, ∀ c : Fin 35 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(31, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((5 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 35)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

theorem packing36_lower :
    ∀ R : ℝ, ∀ c : Fin 36 → EuclideanSpace ℝ (Fin 2),
      (0 ≤ R ∧
        (∀ i, Metric.closedBall (c i) 1 ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
        ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) →
      ((([(63, 1)] : List (ℤ × ℕ)).map
        fun t => (t.1 : ℝ) * Real.sqrt t.2).sum /
          ((10 : ℕ) : ℝ)) ≤ R := by
  intro R c hc
  have h := oler_packing_radius_gt_rational_threshold (n := 36)
    (by norm_num) (by norm_num) hc
  norm_num [olerRationalCenterThreshold] at h ⊢
  linarith

end LeanCirclePacking
