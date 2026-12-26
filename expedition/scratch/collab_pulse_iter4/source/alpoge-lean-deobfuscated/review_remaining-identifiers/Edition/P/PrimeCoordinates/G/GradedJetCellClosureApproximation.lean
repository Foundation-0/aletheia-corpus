/- Reading edition
Uses sums of intersection valuations to show that sufficiently fine graded jets approach
the cell closures of earlier jets formed from glued shifted cells.
-/

module

public import P.PrimeCoordinates.F.FrobeniusJetSplittingComparison
public import P.PrimeCoordinates.P.PrimePowerGradingDigitBounds

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {α α' : M.F} (h : Filtration2.IsOpposite α α') {ϱ : ℕ}

def gradedIntersectionValSum (ϱ f : ℕ) (x : ApproximableFamily (FrobeniusData.iterateFrobenius2 K p) M) (i : ℕ) : ℝ :=
  intersectionValSum (fun n => (primePowerCell p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (ApproximableFamily.gradedJetMap (f + i) (0 : K) (primePowerCell p h (f + i) 0 ϱ) x)

theorem dist_split_le_intersection_sum_error {I : Type} [Fintype I] {e c : LocalModels.CellDecomposition M} {Γ Γ₀ Γ₁ : Set ℝ}
    (C : GaussianRayAgreement e α α' ϱ Γ I) (h₁ : Filtration2.CancelsOnSteps e.z e.z' α) (h₂ : Filtration2.CancelsOnSteps e.z e.z' α')
    {f i₀ i i' : ℕ} {τ : ℤ → ℝ} (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1)
    (hc : GluedAlongPieces e c fun m => primePowerCell p h (f + i) (τ m) ϱ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree)
    (hXe : ∀ u : M.toSubmoduleModel.endomorphismAlgebra, (∀ S, Filtration2.IsCellSplit e.z e.z' S → S.mapEnd u ≤ S) →
      ∀ q, (X.b q).mapEnd u ≤ X.b q)
    (g₀ : shiftedGrid (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, shiftedGrid (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : shiftedGrid (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ}
    (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀) (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁)
    (b₀ : val (C.E (C.le_ack_five_factorial_add Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.le_ack_five_factorial_add Γ₁ δ₁)) ≤ β) :
    ValuedLattice.dist2 (ApproximableFamily.gradedJetMap (f + i') (0 : K) (primePowerCell p h (f + i') 0 ϱ) (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX))
      ((primePowerCell p h (f + i') 0 ϱ).cellClosure Unit
        (ApproximableFamily.gradedJetMap (f + i) (0 : K) c (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (gradedIntersectionValSum h ϱ f (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX) i' -
          gradedIntersectionValSum h ϱ f (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX) i₀) := by
  have hN : (1 : ℝ) ≤ (p : ℝ) ^ f := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
  have hp : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have cast : ∀ n, (p : ℝ) ^ (f + n) = (p : ℝ) ^ f * ((p ^ n : ℕ) : ℝ) := fun n => by
    push_cast; ring
  let x : I → ℤ := fun k => ⌊(p : ℝ) ^ f * C.a k⌋
  let w₀ : I → ℤ := fun k => digitValue (p ^ i₀) 0 ((p : ℝ) ^ f * C.a k)
  let w : I → ℤ := fun k => digitValue (p ^ i) (τ (C.m k)) ((p : ℝ) ^ f * C.a k)
  let w' : I → ℤ := fun k => digitValue (p ^ i') 0 ((p : ℝ) ^ f * C.a k)
  have hx : ∀ k, |x k| ≤ (ϱ * p ^ f : ℕ) := C.abs_floor_prime_pow_mul_le (p := p) f
  have hY : C.IsFiberStable C.m (C.weightedJetProjection x (ϱ * p ^ f) (X.jets (chartMatrix (0 : K)) _)) :=
    ProjectionDecomposition.weighted_jet_projection_fiber_stable fun n => jets_invariant_of_idempotent X (by rw [ProjectionDecomposition.P_mul_P, Set.inter_self])
      (fun q => invariant_iff_map_le.2 (hXe _ (C.eval_pairing_cancels n) q)) _ _
  have r' := C.represents_prime_pow_digit_expansion h h₁ h₂ f i' g'
  obtain ⟨c₂, hc₂⟩ := C.exists_represented_grading fun k => (p ^ i : ℕ) * x k + w k
  have e₀ := ProjectionDecomposition.generated_eval_zero_eq_jet_splits p (w := w₀) hx f i₀ hX (fun k => digit_nonneg_and_lt (hp i₀) le_rfl _)
    (C.represents_prime_pow_digit_expansion h h₁ h₂ f i₀ (g₀.trans s₀))
  have e' := ProjectionDecomposition.generated_eval_zero_eq_jet_splits p (w := w') hx f i' hX (fun k => digit_nonneg_and_lt (hp i') le_rfl _) r'
  have e₂ := ProjectionDecomposition.generated_eval_zero_eq_jet_splits p (w := w) hx f i hX (fun k => digit_nonneg_and_lt (hp i) (hτ _).1 _) hc₂
  have hFloorFamily := C.represents_of_piecewise_gradings (f := fun m k => ⌊(p : ℝ) ^ (f + i) * C.a k + τ m⌋) hc fun k =>
      C.represents_shifted_floor h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  have hComparison := C.gradedJetSpace_dist_le_four_dim hc₂ hFloorFamily (fun k hk =>
      (C.floor_eq_mul_add_digit_off_boundary hN (hp i) (hτ _) ((prime_pow_grid_subset p f i₀).trans g₀) hδ₀ hk).symm.trans
        (by congr 1; rw [cast]; ring)) (X.pull (frobeniusPowerData K p i)) (γ := chartMatrix (0 : K))
    (by simp [det_chartMatrix])
  simp only [← generated_eval_zero_eq_pull_jets p f i hX, e₂] at hComparison
  have hStepEq4 : ∀ n : ℤ, (primePowerCell p h f 0 ϱ).z'.step n = C.E {k | n ≤ (-x) k} := fun n => by
    simpa [x, le_neg (a := n)] using (C.represents_shifted_floor h h₁ h₂ f (θ := 0) ⟨le_rfl, one_pos⟩
      ((prime_pow_grid_subset p f i').trans g')).opposite_step_neg_eq (-n)
  have core := C.dist_successive_splits_le (w₀ := w₀) (w := w) (w' := w') hY
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg (x k)).trans_le (hx k))))
    (c' := fun k => (p ^ i' : ℕ) * x k + w' k)
    (fun k l e => by simp only [x] at e ⊢; simp only [e, add_le_add_iff_left])
    (C.digit_order_refines_off_boundary hN (hp i) (hp i') (θ := τ) (θ' := fun _ => 0) (fun _ => ⟨le_rfl, one_pos⟩)
      (fun k => by rw [← cast]; exact g₁ k) hδ₁)
    (C.digit_order_refines_off_boundary hN (hp i₀) (hp i) (Γ₀ := Γ₀) (θ := fun _ => 0) (θ' := τ) hτ
      (fun _ => by rw [← cast]; exact g₀) hδ₀)
  have hcard : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) =
      2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1 := by
    rw [Int.card_Icc]; norm_cast; omega
  rw [hcard] at core
  simp only [gradedIntersectionValSum, hStepEq4]
  rw [r'.cellClosure, e', e₀]
  refine (ValuedLattice.valDist_triangle _ _ _).trans
    ((add_le_add core ((C.dist_graphSubgroup_le _ _ _).trans hComparison)).trans ?_)
  nlinarith [(by positivity : (0 : ℝ) ≤ (ϱ * p ^ f : ℕ))]

theorem eventually_dist_generated_split_le (ϱ f : ℕ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : LocalModels.CellDecomposition M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toSubmoduleModel.endomorphismAlgebra, (∀ S, Filtration2.IsCellSplit e.z e.z' S → S.mapEnd u ≤ S) →
        ∀ q, (X.b q).mapEnd u ≤ X.b q) →
      Filtration2.CancelsOnSteps e.z e.z' α → Filtration2.CancelsOnSteps e.z e.z' α' → GluedAlongPieces e c (fun m => primePowerCell p h j (τ m) ϱ) →
        ∀ᶠ j' in atTop,
        ValuedLattice.dist2 (ApproximableFamily.gradedJetMap j' (0 : K) (primePowerCell p h j' 0 ϱ) (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX))
          ((primePowerCell p h j' 0 ϱ).cellClosure Unit (ApproximableFamily.gradedJetMap j (0 : K) c (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX))) ≤
            η := by
  have hEtaDivEightPos : 0 < η / 8 := by positivity
  obtain ⟨i₀, hi₀⟩ := (frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop
    (f := gradedIntersectionValSum h ϱ f (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX)) fun i => by
      unfold gradedIntersectionValSum intersectionValSum; exact Finset.sum_nonneg fun n _ => CompleteValuedLattice.val_nonneg _)
    (sub_lt_self _ hEtaDivEightPos)).exists
  have ev := eventually_lt_of_limsup_lt (f := atTop) (lt_add_of_pos_right _ hEtaDivEightPos)
    (isBoundedUnder_of (u := gradedIntersectionValSum h ϱ f (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX))
      ⟨_, fun i => intersection_val_sum_le_card_mul_mass _ _ _⟩)
  obtain ⟨β, hβ, hBetaMulLt⟩ := exists_pos_mul_lt (half_pos hη) (8 + 16 * (2 * ((ϱ * p ^ f : ℕ) : ℝ) + 1))
  have hIntervalEstimate := shifted_grid_inter_Icc_finite (prime_pow_real_pos p (f + i₀)) 0 (-(ϱ : ℝ)) (ϱ + 1)
  obtain ⟨δ₀, hδ₀, hb₀⟩ := exists_range_eq_approxClosure α α' ϱ hIntervalEstimate hβ
  obtain ⟨i₁, hi₁⟩ := eventually_two_div_prime_pow_le p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ : ∃ i, j = f + i := ⟨j - f, by omega⟩
  obtain ⟨Γ₁, hGammaOneInterFinite, g₁⟩ : ∃ Γ₁ : Set ℝ, (Γ₁ ∩ Set.Icc (-(ϱ : ℝ)) (ϱ + 1)).Finite ∧
      ∀ m : ℤ, |m| ≤ e.R → shiftedGrid ((p : ℝ) ^ (f + i)) (τ m) ⊆ Γ₁ :=
    ⟨⋃ m ∈ Finset.Icc (-(e.R : ℤ)) e.R, shiftedGrid ((p : ℝ) ^ (f + i)) (τ m), by
      rw [Set.iUnion₂_inter]
      exact (Finset.finite_toSet _).biUnion fun m _ => shifted_grid_inter_Icc_finite (prime_pow_real_pos p _) _ _ _,
      fun m hm => Set.subset_iUnion₂_of_subset m (Finset.mem_Icc.2 (abs_le.1 hm)) subset_rfl⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := exists_range_eq_approxClosure α α' ϱ hGammaOneInterFinite hβ
  obtain ⟨i₂, hi₂⟩ := eventually_two_div_prime_pow_le p hδ₁
  filter_upwards [eventually_ge_atTop (f + max i₂ i₀), (tendsto_sub_atTop_nat f).eventually ev]
    with j' hj' hu'
  obtain ⟨i', rfl⟩ : ∃ i', j' = f + i' := ⟨j' - f, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hu'
  obtain ⟨I, _, ⟨C⟩⟩ := local_model_log_estimate p h ϱ e h₁ h₂ (Γ := shiftedGrid ((p : ℝ) ^ (f + i')) 0 ∪
    shiftedGrid ((p : ℝ) ^ (f + i₀)) 0 ∪ Γ₁) (.subset (by
      simp only [Set.union_inter_distrib_right]
      exact ((shifted_grid_inter_Icc_finite (prime_pow_real_pos p _) 0 _ _).union hIntervalEstimate).union hGammaOneInterFinite)
        (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl (by linarith))))
  refine (dist_split_le_intersection_sum_error h C h₁ h₂ hτ hc hX hXe subset_rfl (fun k => g₁ _ (C.mLeN k))
    (fun _ ht => .inl (.inl ht)) (fun _ ht => .inl (.inr ht)) (fun _ ht => .inr ht)
    (hi₁ i (by omega)) (hi₂ i' (by omega)) (hb₀ e _ I C fun _ ht => .inl (.inr ht))
    (hb₁ e _ I C fun _ ht => .inr ht)).trans ?_
  linarith
end AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
