module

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
  let K : PlanarSimplicialComplex x :=
    { faces := faces
      vertices_injective := h_injective
      face_nonempty := fun s hs => h_nonempty s hs
      face_card_le_three := fun s hs => h_card s hs
      face_affineIndependent := fun s hs => h_affine s hs
      face_closed := fun s t hs hts ht => h_closed s hs t hts ht
      geometric_intersection := fun s t hs ht => h_meet s hs t ht }
  exact PlanarSimplicialComplex.oler_global_bound K h_sep

theorem oler_inequality_in_disk {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (h_sep : ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h_points : ∀ i, ‖x i‖ ≤ ρ) :
    (n : ℝ) ≤ 2 / Real.sqrt 3 * (Real.pi * ρ ^ 2) + Real.pi * ρ + 1 :=
  PlanarSimplicialComplex.oler_bound_in_disk x h_sep hρ h_points

theorem unit_disk_packing_count_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h_packing : 0 ≤ R ∧
      (∀ i, Metric.closedBall (c i) 1 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) :
    (n : ℝ) ≤ Real.pi * (R - 1) ^ 2 / (2 * Real.sqrt 3) + Real.pi * (R - 1) / 2 + 1 := by
  obtain ⟨hint, hR⟩ := circleInCircle_of_unfoldedPacking hn h_packing
  exact PlanarSimplicialComplex.oler_unit_circle_packing_bound c hint.2 hR hint.1

theorem unit_disk_packing_radius_lower_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {c : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h_packing : 0 ≤ R ∧
      (∀ i, Metric.closedBall (c i) 1 ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) :
    1 - Real.sqrt 3 / 2 + Real.sqrt (3 / 4 + 2 * Real.sqrt 3 / Real.pi * ((n : ℝ) - 1)) ≤ R := by
  have h := oler_packing_radius_lower_bound hn h_packing
  linarith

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
