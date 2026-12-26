/- Reading edition
Bounds logarithmic derivative volume by the number of rows times the row bound and uses a
supremum to obtain approximate stabilization under enlargement.
-/

module
public import P.Vojta.F.FirstIntegralsFromBoundedRowsAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Main9.VolumeStabilizationOfBoundedRowTransforms
open Filter Matrix ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.AbcCriteria.stages2

theorem det_le_component_entropy_factorial_mul_pow {r : ℕ} (w : AbsoluteValue ℚ ℝ) (N : Matrix (Fin r) (Fin r) ℚ) {B : ℝ}
    (hB : ∀ b c, w (N b c) ≤ B) : w N.det ≤ archimedeanFactor2 w (r.factorial : ℝ) * B ^ r := by
  have hTermBound : ∀ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) ≤ B ^ r := by
    intro σ
    have h1 : w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) = w (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, map_prod]
    calc ∏ i, w (N (σ i) i) ≤ ∏ _i : Fin r, B :=
          Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
      _ = B ^ r := by simp
  rw [Matrix.det_apply]
  unfold archimedeanFactor2
  split_ifs with hna
  · have hNonzero : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := Finset.univ_nonempty
    rw [one_mul]
    exact (hna.apply_sum_le_sup hNonzero).trans (Finset.sup'_le hNonzero _ fun σ _ => hTermBound σ)
  · calc w (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, N (σ i) i)
        ≤ ∑ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) := w.sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := Finset.sum_le_sum fun σ _ => hTermBound σ
      _ = (r.factorial : ℝ) * B ^ r := by simp [Fintype.card_perm]

theorem component_entropy_factorial_nonneg (w : AbsoluteValue ℚ ℝ) (r : ℕ) : 0 ≤ archimedeanFactor2 w (r.factorial : ℝ) := by
  unfold archimedeanFactor2
  split_ifs <;> positivity

theorem bound_nonneg3 (𝒮 : ProductCompatibility) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 ≤ bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_nonneg]

theorem place_norm_det_mul_local_volume_le (slot_optional_label_card_le : ProductFormulaProperties) {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes)
    (hDet26 : 𝒮.𝔸.val i e.det = (e.map (𝒮.𝔸.val i)).det)
    (hmul : ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.logDerivVector v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.logDerivVector v f a))
    (hRowBound5 : ∀ f ∈ Φ, X.admissibleTermAssignment i w f → ∀ c, placeNorm w (𝒮.𝔸.val i ((e *ᵥ X.logDerivVector v f) c)) ≤ bound 𝒮 (-μ) i w) :
    placeNorm w (𝒮.𝔸.val i e.det) * determinantValue (stageFactor w) (admissiblePlaceMatrix X Φ (logDerivFamily X v) i w) ≤
      archimedeanFactor2 (stageFactor w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r * 1 := by
  have hw : ∀ x, placeNorm w x = stageFactor w x := fun x => (slot_optional_label_card_le.1 w x).symm
  have hB0 := bound_nonneg3 𝒮 (-μ) i w
  have hR : 0 ≤ archimedeanFactor2 (stageFactor w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r :=
    mul_nonneg (component_entropy_factorial_nonneg _ r) (pow_nonneg hB0 r)
  rw [mul_one, hDet26, hw, determinantValue, Real.mul_iSup_of_nonneg ((stageFactor w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases imported_bound_spec : ∀ b, X.admissibleTermAssignment i w (f b).1
  · have hM : (Matrix.of fun b a => admissiblePlaceMatrix X Φ (logDerivFamily X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose =
        Matrix.of fun b c => 𝒮.𝔸.val i ((e *ᵥ X.logDerivVector v (f b).1) c) := by
      ext b c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply, admissiblePlaceMatrix,
        imported_bound_spec b, ↓reduceIte]
      rw [hmul _ (f b).2 c]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← map_mul, show (e.map (𝒮.𝔸.val i)).det * (Matrix.of fun b a => admissiblePlaceMatrix X Φ (logDerivFamily X v) i w (f b) a).det =
        ((Matrix.of fun b a => admissiblePlaceMatrix X Φ (logDerivFamily X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose).det by
      rw [Matrix.det_mul, Matrix.det_transpose, mul_comm], hM]
    refine det_le_component_entropy_factorial_mul_pow (stageFactor w) _ fun b c => ?_
    rw [Matrix.of_apply, ← hw]
    exact hRowBound5 _ (f b).2 (imported_bound_spec b) c
  · obtain ⟨b, hb⟩ := not_forall.1 imported_bound_spec
    have hz : (Matrix.of fun b a => admissiblePlaceMatrix X Φ (logDerivFamily X v) i w (f b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [admissiblePlaceMatrix, hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem volume_le_image_dim_log_add_cost (values : PlaceResidueProperties) (slot_optional_label_card_le : ProductFormulaProperties) (limitData : VolumeLimitIdentification) (sum : LimitInequalityTransfer) {𝒮 : ProductCompatibility}
    (X : ScaledEmbedding 𝒮) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) (hΦ : X.RepresentsWithOpposite Φ)
    (hWitness : X.IndependentVerticalDerivations v) (hs : X.HasBoundedRowTransform Φ v μ) : X.volume3 Φ (X.logDerivVector v) ≤ r * μ := by
  obtain ⟨e, he, hRowBound5⟩ := hs
  obtain ⟨-, -, -, -, -, hsum, -, hDet26⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨hBdd, hlim⟩ := limitData 𝒮 X Φ (Fin r) v r v hΦ hWitness hWitness rfl
  have hmul : ∀ᶠ i in 𝒮.U, ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.logDerivVector v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.logDerivVector v f a) := by
    refine (Filter.eventually_all_finset Φ).2 fun f _ => Filter.eventually_all.2 fun c => ?_
    filter_upwards [hsum (Fin r) Finset.univ (fun a => e c a * X.logDerivVector v f a),
      Filter.eventually_all.2 fun a => 𝒮.𝔸.val_mul (e c a) (X.logDerivVector v f a)] with i h1 h2
    rw [show (e *ᵥ X.logDerivVector v f) c = ∑ a ∈ Finset.univ, e c a * X.logDerivVector v f a from rfl, h1.1]
    exact Finset.sum_congr rfl fun a _ => h2 a
  have hEventAll := Filter.eventually_all.2 hRowBound5
  have key : X.volume3 Φ (X.logDerivVector v) + (r : ℝ) * (-μ) ≤ 0 := by
    refine sum 𝒮 (fun i w => determinantValue (stageFactor w) (admissiblePlaceMatrix X Φ (logDerivFamily X v) i w)) (fun _ _ => 1)
      (X.volume3 Φ (X.logDerivVector v)) 0 (-μ) (r.factorial : ℝ) r e.det he ?_ hlim ?_
    · filter_upwards [hBdd, hmul, hEventAll, hDet26 (Fin r) e] with i hg hm hs hd
      refine ⟨hg.2, by simp, fun w => ⟨hg.1 w, one_pos, ?_⟩⟩
      refine place_norm_det_mul_local_volume_le slot_optional_label_card_le X Φ v e μ i w hd hm fun f hf ha c => ?_
      have hb : bound 𝒮 (-μ) i w = w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1 := by
        cases w <;> simp [bound]
      rw [hb]
      exact hs c w f hf ha
    · simp
  linarith

end ArithmeticCore.V.AbcCriteria.Main9.VolumeStabilizationOfBoundedRowTransforms

namespace ArithmeticCore.V.AbcCriteria.Main9

theorem volume_stabilization_step : VolumeStabilizationStep := by
  intro values slot_optional_label_card_le limitData sum 𝒮 X Φ r v μ hΦ hWitness hRowBound5 η hη
  let V : Set ℝ := {x | ∃ Φ', X.RepresentsWithOpposite Φ' ∧ Φ ⊆ Φ' ∧ X.volume3 Φ' (X.logDerivVector v) = x}
  have hNonzero : V.Nonempty := ⟨_, Φ, hΦ, subset_rfl, rfl⟩
  have hbdd : BddAbove V := ⟨r * μ, by
    rintro _ ⟨Φ', h1, h2, rfl⟩
    exact VolumeStabilizationOfBoundedRowTransforms.volume_le_image_dim_log_add_cost values slot_optional_label_card_le limitData sum X Φ' v μ h1 hWitness (hRowBound5 Φ' h1 h2)⟩
  obtain ⟨_, ⟨Φ₁, h1, h2, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hNonzero (sub_lt_self (sSup V) hη)
  refine ⟨Φ₁, h1, h2, fun Φ' hPhiMem h2' => ?_⟩
  have : X.volume3 Φ' (X.logDerivVector v) ≤ sSup V := le_csSup hbdd ⟨Φ', hPhiMem, h2.trans h2', rfl⟩
  linarith

end ArithmeticCore.V.AbcCriteria.Main9
