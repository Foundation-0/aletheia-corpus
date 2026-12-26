/- Reading edition
Develops support, measurability and size properties for reversed and assigned profiles,
sum identities over affine lines and buckets, and mass bounds for secondary buckets and
line matrix entries.
-/

module

public import P.Zeta.P.ProfileLabelBucketing

@[expose] public section

namespace ZetaTheory.ParameterEstimates.ProfileBucketFacts

open ZeroEstimates ZeroEstimates.Field.Quantitative2 Real

section ForGenericSequence

variable {G : Type*} [Group G] [Fintype G]

open Classical in
noncomputable def restrictToSite (f : G → ℝ → ℝ) (selectedElement : G) : G → ℝ → ℝ :=
  fun τ u => if τ = selectedElement then f selectedElement u else 0

theorem restrictToSite_shiftChain {f : G → ℝ → ℝ} (hf : ShiftChainCondition f) (selectedElement : G) : ShiftChainCondition (restrictToSite f selectedElement) := by
  intro τ
  by_cases h : τ = selectedElement
  · have e : restrictToSite f selectedElement τ = f selectedElement := by funext u; simp [restrictToSite, h]
    rw [e]; exact hf selectedElement
  · have e : restrictToSite f selectedElement τ = fun _ => 0 := by funext u; simp [restrictToSite, h]
    rw [e]; exact ⟨measurable_const, 0, fun _ =>     by simp⟩

theorem abs_mass_le_of_short_support {f : G → ℝ → ℝ} (hf : ShiftChainCondition f) {n A w T : ℝ} (hw : 0 ≤ w)
    (hn : ∀ τ u, |f τ u| ≤ n) (hs : ∀ τ u, f τ u ≠ 0 → A ≤ u ∧ u < A + w) :
    |dampedMass T f| ≤ Fintype.card G * (n * w * rexp (-A)) ∧
      |mass2 T f| ≤ Fintype.card G * (n * w) := by
  have hnNonneg : 0 ≤ n := (abs_nonneg _).trans (hn 1 0)
  have key : ∀ selectedElement : G, |∫ u in (0 : ℝ)..T, f selectedElement u * rexp (-u)| ≤ n * w * rexp (-A) ∧
      |∫ u in (0 : ℝ)..T, f selectedElement u| ≤ n * w := by
    intro selectedElement
    obtain ⟨h1, h2⟩ := abs_mass_le_of_single_site (T := T) (restrictToSite_shiftChain hf selectedElement) hw
      (fun τ u => by
        by_cases h : τ = selectedElement
        · rw [show restrictToSite f selectedElement τ u = f selectedElement u by simp [restrictToSite, h]]; exact hn selectedElement u
        · rw [show restrictToSite f selectedElement τ u = 0 by simp [restrictToSite, h], abs_zero]; exact hnNonneg)
      selectedElement (fun τ h u => by simp [restrictToSite, h])
      (fun u hu => hs selectedElement u (by simpa [restrictToSite] using hu))
    have e1 : dampedMass T (restrictToSite f selectedElement) = ∫ u in (0 : ℝ)..T, f selectedElement u * rexp (-u) := by
      rw [dampedMass, Finset.sum_eq_single selectedElement (fun τ _ h => by simp [restrictToSite, h]) (by simp)]
      simp [restrictToSite]
    have e2 : mass2 T (restrictToSite f selectedElement) = ∫ u in (0 : ℝ)..T, f selectedElement u := by
      rw [mass2, Finset.sum_eq_single selectedElement (fun τ _ h => by simp [restrictToSite, h]) (by simp)]
      simp [restrictToSite]
    rw [← e1, ← e2]
    exact ⟨h1, h2⟩
  constructor
  · calc |dampedMass T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u * rexp (-u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ groupElem : G, n * w * rexp (-A) := Finset.sum_le_sum fun τ _ => (key τ).1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · calc |mass2 T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ groupElem : G, n * w := Finset.sum_le_sum fun τ _ => (key τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_affine_dampedMass_eq (T : ℝ) (e : ι → F) (X : ι → F → G → ℝ → ℝ)
    (hX : ∀ i u, ShiftChainCondition (X i u)) :
    ∑ selectedCoordinates : F × F, dampedMass T (affineLineSum e X selectedCoordinates) =
      (Fintype.card F : ℝ) ^ 2 * dampedMass T (∑ i, fiberAverage (X i)) := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inner : ∀ i, ∑ selectedCoordinates : F × F, dampedMass T (X i (selectedCoordinates.1 * e i + selectedCoordinates.2)) =
      Fintype.card F * ∑ u, dampedMass T (X i u) := by
    intro i
    have h1 : ∀ a : F, ∑ b : F, dampedMass T (X i (a * e i + b)) = ∑ u, dampedMass T (X i u) :=
      fun a => Fintype.sum_equiv (Equiv.addLeft (a * e i)) _ _ fun b => rfl
    rw [Fintype.sum_prod_type' (fun a b => dampedMass T (X i (a * e i + b)))]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : ∀ i, ShiftChainCondition (fiberAverage (X i)) := fun i =>
    ShiftChainCondition.smul _ (shift_chain_condition_sum _ _ fun u _ => hX i u)
  have rhs : dampedMass T (∑ i, fiberAverage (X i)) =
      ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, dampedMass T (X i u) := by
    rw [dampedMass_finset_sum T _ _ fun i _ => hm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fiberAverage, dampedMass_smul, dampedMass_finset_sum T _ _ fun u _ => hX i u]
  calc ∑ selectedCoordinates : F × F, dampedMass T (affineLineSum e X selectedCoordinates)
      = ∑ selectedCoordinates : F × F, ∑ i, dampedMass T (X i (selectedCoordinates.1 * e i + selectedCoordinates.2)) :=
        Finset.sum_congr rfl fun selectedCoordinates _ => dampedMass_finset_sum T _ _ fun i _ => hX i _
    _ = ∑ i, ∑ selectedCoordinates : F × F, dampedMass T (X i (selectedCoordinates.1 * e i + selectedCoordinates.2)) := Finset.sum_comm
    _ = ∑ i, (Fintype.card F : ℝ) * ∑ u, dampedMass T (X i u) :=
        Finset.sum_congr rfl fun i _ => inner i
    _ = _ := by
        rw [rhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]

theorem sum_eq_card_sq_mul_pairAverage (Φ : F × F → ℝ) :
    ∑ selectedCoordinates, Φ selectedCoordinates = (Fintype.card F : ℝ) ^ 2 * pairAverage Φ := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pairAverage, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

end ForGenericSequence

section EffectiveMixedShimuraModelForm

theorem reverse_eq_zero_of_large_index {depth2 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (depth2 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < depth2) (j : ℕ) (hj : β₀ < ((j : ℝ) + 1) * η) :
    (reverseShift depth2 f j : ℝ) = 0 := by
  by_contra h
  have h' : f ((depth2 : ℤ) - 1 - j) ≠ 0 := fun h0 => h (by simp [reverseShift, h0])
  obtain ⟨h1, -⟩ := hf _ h'
  have h2 : ((j : ℝ) + 1) ≤ depth2 := by exact_mod_cast (by omega : j + 1 ≤ depth2)
  have := mul_le_mul_of_nonneg_right h2 hη.le
  linarith

theorem firstVariableCoeff_reverse_props {depth2 m : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (depth2 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < depth2) (hm : ∀ k, f k ≤ m) (s : ℕ) :
    Measurable (shiftedStepFunction η (fun j => (reverseShift depth2 f j : ℝ)) s) ∧
      (∀ u, |shiftedStepFunction η (fun j => (reverseShift depth2 f j : ℝ)) s u| ≤ m) ∧
      (∀ u, 0 ≤ shiftedStepFunction η (fun j => (reverseShift depth2 f j : ℝ)) s u) ∧
      ∀ u, shiftedStepFunction η (fun j => (reverseShift depth2 f j : ℝ)) s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < s * η + β₀ := by
  refine ⟨measurable_firstVariableCoeff _ _ _, fun u => abs_firstVariableCoeff_le (Nat.cast_nonneg _) (fun j => ?_) _ _,
    fun u => ?_, fun u hu => firstVariableCoeff_support hη (fun j hj => reverse_eq_zero_of_large_index hη hβ hf j hj) hu⟩
  · show |(reverseShift depth2 f j : ℝ)| ≤ m
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hm ((depth2 : ℤ) - 1 - j)
  · unfold shiftedStepFunction
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem shifted_gridWeight_eq_integral {x η : ℝ} (hx : 0 < x) (hη : 0 < η) {K s depth2 m : ℕ}
    (hK : (K : ℝ) * η = Real.log x) (hs : s + depth2 ≤ K) (d : ℤ → ℕ)
    (hd : ∀ i, d i ≠ 0 → 0 ≤ i ∧ i < depth2) (hdm : ∀ i, d i ≤ m) :
    Real.exp ((((K : ℤ) - s - depth2 : ℤ) : ℝ) * η) * WeightSystem.wt (WeightSystem.indicatorBelow d) η m 0 depth2 =
      x * ∫ u in (0 : ℝ)..Real.log x, shiftedStepFunction η (fun j => (reverseShift depth2 d j : ℝ)) s u * Real.exp (-u) := by
  have h1 := gridWeight_profile_eq_integral hx hη hK (s := s) (m := m) (ψ := reverseShift depth2 d) (fun j => hdm _)
    (fun j hj => by
      have hj' : d ((depth2 : ℤ) - 1 - j) ≠ 0 := hj
      obtain ⟨h1, -⟩ := hd _ hj'
      omega)
  rw [← h1]
  have h2 : reversedProfile K s (reverseShift depth2 d) = fun i => d (i - ((K : ℤ) - s - depth2)) :=
    reversedProfile_reverse_eq_shift K s depth2 d hd hs
  rw [h2]
  show _ = WeightSystem.wt (fun j k => WeightSystem.indicatorBelow d j (k - ((K : ℤ) - s - depth2))) η m 0 K
  rw [gridWeight_eq_of_support (fun j k => WeightSystem.indicatorBelow d j (k - ((K : ℤ) - s - depth2))) η m
    (k₀' := 0 + ((K : ℤ) - s - depth2)) (k₁' := (depth2 : ℤ) + ((K : ℤ) - s - depth2)) (fun j k hjk => ?_),
    wt_shift]
  have hdNe : d (k - ((K : ℤ) - s - depth2)) ≠ 0 := by
    intro h0
    apply hjk
    simp [WeightSystem.indicatorBelow, h0]
  obtain ⟨h3, h4⟩ := hd _ hdNe
  constructor <;> constructor <;> omega

end EffectiveMixedShimuraModelForm

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem combineProfiles_bounds (D : ProfileCodeData F) {depth2 : ℕ}
    (hGcdLe : ∀ n t k, D.g n t k ≤ n) (hStepHyp : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < depth2)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < depth2) (n : ℕ) (τ : L ≃ₐ[ℚ] L)
    (ν : Fin (D.rowCount n) ⊕ Fin (D.GaloisTransferData n)) (τ' : L ≃ₐ[ℚ] L) :
    (∀ k, combineProfiles L (D.g n) (D.g' n) τ ν τ' k ≤ n) ∧
      ∀ k, combineProfiles L (D.g n) (D.g' n) τ ν τ' k ≠ 0 → 0 ≤ k ∧ k < depth2 := by
  rcases ν with t | t
  · by_cases h : τ' = τ
    · have e : combineProfiles L (D.g n) (D.g' n) τ (.inl t) τ' = D.g n t := by simp [combineProfiles, h]
      rw [e]; exact ⟨hGcdLe n t, hg n t⟩
    · have e : combineProfiles L (D.g n) (D.g' n) τ (.inl t) τ' = fun _ => 0 := by simp [combineProfiles, h]
      rw [e]; exact ⟨fun _ => Nat.zero_le _, fun _ hk => absurd rfl hk⟩
  · exact ⟨hStepHyp n t _, hg' n t _⟩

open Classical in
theorem profileAssignment_eq_reverse (D : ProfileCodeData F) (num : ι → ℕ) (component2 : ι → (L ≃ₐ[ℚ] L)) (depth2 : ℕ) (k : ι) (a : F)
    (r : Fin (D.Q (num k))) (ν : Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k))) (τ' : L ≃ₐ[ℚ] L) :
    profileAssignment L D num component2 depth2 ⟨k, a, r, ν⟩ τ' =
      reverseShift depth2 (combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ') := by
  rcases ν with t | t
  · funext j
    by_cases h : τ' = component2 k
    · simp [profileAssignment, combineProfiles, reverseShift, h]
    · simp [profileAssignment, combineProfiles, reverseShift, h]
  · rfl

theorem assignment_coeff_props (D : ProfileCodeData F) (num : ι → ℕ) (component2 : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {depth2 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (depth2 : ℝ) * η ≤ β₀)
    (hGcdLe : ∀ n t k, D.g n t k ≤ n) (hStepHyp : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < depth2)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < depth2) (n : LabelIndex D num) (τ : L ≃ₐ[ℚ] L) :
    Measurable (shiftedStepFunction η (fun j => (profileAssignment L D num component2 depth2 n τ j : ℝ)) (start n.1)) ∧
      (∀ u, |shiftedStepFunction η (fun j => (profileAssignment L D num component2 depth2 n τ j : ℝ)) (start n.1) u| ≤ num n.1) ∧
      (∀ u, 0 ≤ shiftedStepFunction η (fun j => (profileAssignment L D num component2 depth2 n τ j : ℝ)) (start n.1) u) ∧
      ∀ u, shiftedStepFunction η (fun j => (profileAssignment L D num component2 depth2 n τ j : ℝ)) (start n.1) u ≠ 0 →
        (start n.1 : ℝ) * η ≤ u ∧ u < start n.1 * η + β₀ := by
  obtain ⟨k, a, r, ν⟩ := n
  obtain ⟨hle, hsupp⟩ := combineProfiles_bounds L D hGcdLe hStepHyp hg hg' (num k) (component2 k) ν τ
  rw [profileAssignment_eq_reverse]
  exact firstVariableCoeff_reverse_props hη hβ hsupp hle (start k)

theorem assignment_coeff_shiftChain (D : ProfileCodeData F) (num : ι → ℕ) (component2 : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {depth2 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (depth2 : ℝ) * η ≤ β₀)
    (hGcdLe : ∀ n t k, D.g n t k ≤ n) (hStepHyp : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < depth2)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < depth2) (n : LabelIndex D num) :
    ShiftChainCondition (fun τ u => shiftedStepFunction η (fun j => (profileAssignment L D num component2 depth2 n τ j : ℝ)) (start n.1) u) := fun τ =>
  let h := assignment_coeff_props L D num component2 start hη hβ hGcdLe hStepHyp hg hg' n τ
  ⟨h.1, num n.1, h.2.1⟩

open Classical in
theorem sum_buckets_dampedMass_eq_sum {ν β : Type} [Fintype ν] [Fintype β] (T η : ℝ) (matrixBlock : ν → β)
    (start : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ)
    (hψ : ∀ n, ShiftChainCondition (fun τ u => shiftedStepFunction η (fun j => (ψ n τ j : ℝ)) (start n) u)) :
    ∑ b, dampedMass T (bucketProfileSum L η matrixBlock start ψ b) =
      ∑ n, dampedMass T (fun τ u => shiftedStepFunction η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
  calc ∑ b, dampedMass T (bucketProfileSum L η matrixBlock start ψ b)
      = ∑ b, ∑ n ∈ Finset.univ.filter (fun n => matrixBlock n = b),
          dampedMass T (fun τ u => shiftedStepFunction η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← dampedMass_finset_sum T _ _ fun n _ => hψ n]
        congr 1
        funext τ u
        simp only [bucketProfileSum, Finset.sum_apply]
    _ = _ := Finset.sum_fiberwise _ _ _

open Classical in
theorem secondary_bucket_mass_bounds (D : ProfileCodeData F) (e : ι → F) (component2 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    {depth2 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (depth2 : ℝ) * η ≤ β₀)
    (hStepHyp : ∀ n t b k, D.g' n t b k ≤ n)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < depth2) (T : ℝ)
    (x : Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.GaloisTransferData (num k))) :
    (0 ≤ T → 0 ≤ dampedMass T
        (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inr x))) ∧
      |dampedMass T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀ * rexp (-((start x.1 : ℝ) * η))) ∧
      |mass2 T (bucketProfileSum L η (bucketMap D e num) (fun n => start n.1) (profileAssignment L D num component2 depth2) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀) := by
  obtain ⟨k, a, r, t⟩ := x
  rw [bucketProfileSum_inr_eq]
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have fa := fun τ : L ≃ₐ[ℚ] L => firstVariableCoeff_reverse_props hη hβ (hg' (num k) t (decide (τ = component2 k)))
    (hStepHyp (num k) t (decide (τ = component2 k))) (start k)
  have hf : ShiftChainCondition (fun τ u => shiftedStepFunction η
      (fun j => (reverseShift depth2 (D.g' (num k) t (decide (τ = component2 k))) j : ℝ)) (start k) u) :=
    fun τ => ⟨(fa τ).1, num k, (fa τ).2.1⟩
  obtain ⟨h1, h2⟩ := abs_mass_le_of_short_support (T := T) hf hw (fun τ u => (fa τ).2.1 u)
    (fun τ u hu => (fa τ).2.2.2 u hu)
  refine ⟨fun hT => ?_, h1, h2⟩
  exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
    mul_nonneg ((fa τ).2.2.1 u) (Real.exp_pos _).le

open Classical in
theorem lineMatrix_props (D : ProfileCodeData F) {depth2 : ℕ} {η β₀ : ℝ} (hη : 0 < η)
    (hβ : (depth2 : ℝ) * η ≤ β₀) (hGcdLe : ∀ n t k, D.g n t k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < depth2) (component2 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (T : ℝ) (i : ι) :
    (∀ u, ShiftChainCondition (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start i u)) ∧
      (∀ u τ v, 0 ≤ indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start i u τ v) ∧
      ∑ u, dampedMass T (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start i u) *
          mass2 T (indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start i u) ≤
        (D.rowCount (num i) * D.Q (num i) : ℕ) *
          ((num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η))) := by
  set X := indexedShiftedStepCoeff η (fun n => Fin (D.rowCount n)) (reversedProfileReal D depth2) D.ρ component2 num start i with hFunctionDef
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have hRowBound : ∀ o : Option (Fin (D.rowCount (num i))), (∀ j, |optionProfile (reversedProfileReal D depth2 (num i)) o j| ≤ num i) ∧
      (∀ j, 0 ≤ optionProfile (reversedProfileReal D depth2 (num i)) o j) ∧
      ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → optionProfile (reversedProfileReal D depth2 (num i)) o j = 0 := by
    intro o
    cases o with
    | none => exact ⟨fun _ => by simp [optionProfile], fun _ => le_rfl, fun _ _ => rfl⟩
    | some t =>
      refine ⟨fun j => ?_, fun j => Nat.cast_nonneg _, fun j hj => reverse_eq_zero_of_large_index hη hβ (hg _ t) j hj⟩
      show |(reverseShift depth2 (D.g (num i) t) j : ℝ)| ≤ num i
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hGcdLe (num i) t ((depth2 : ℤ) - 1 - j)
  have hX : ∀ u, ShiftChainCondition (X u) := by
    intro u τ
    refine ⟨?_, num i, fun v => ?_⟩
    · rw [hFunctionDef]; unfold indexedShiftedStepCoeff
      split_ifs
      · exact measurable_firstVariableCoeff _ _ _
      · exact measurable_const
    · rw [hFunctionDef]; unfold indexedShiftedStepCoeff
      split_ifs
      · exact abs_firstVariableCoeff_le (Nat.cast_nonneg _) (hRowBound _).1 _ _
      · simp
  have hpos : ∀ u τ v, 0 ≤ X u τ v := by
    intro u τ v
    rw [hFunctionDef]; unfold indexedShiftedStepCoeff
    split_ifs
    · unfold shiftedStepFunction
      split_ifs
      · exact (hRowBound _).2.1 _
      · exact le_rfl
    · exact le_rfl
  refine ⟨hX, hpos, ?_⟩
  set b := (num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η)) with hb
  have hbNonneg : 0 ≤ b := by positivity
  have hP : ∀ u, dampedMass T (X u) * mass2 T (X u) ≤ if (∃ p, D.y (num i) p = u) then b else 0 := by
    intro u
    split_ifs with hu
    · obtain ⟨h1, h2⟩ := abs_mass_le_of_single_site (T := T) (hX u) hw (n := num i) (A := (start i : ℝ) * η)
        (fun τ v => by
          rw [hFunctionDef]; unfold indexedShiftedStepCoeff
          split_ifs
          · exact abs_firstVariableCoeff_le (Nat.cast_nonneg _) (hRowBound _).1 _ _
          · simp)
        (component2 i) (fun τ hτ v => by rw [hFunctionDef]; simp [indexedShiftedStepCoeff, Ne.symm hτ])
        (fun v hv => by
          rw [hFunctionDef] at hv; unfold indexedShiftedStepCoeff at hv
          split_ifs at hv
          · exact firstVariableCoeff_support hη (hRowBound _).2.2 hv
          · exact absurd rfl hv)
      calc dampedMass T (X u) * mass2 T (X u) ≤ |dampedMass T (X u) * mass2 T (X u)| := le_abs_self _
        _ = |dampedMass T (X u)| * |mass2 T (X u)| := abs_mul _ _
        _ ≤ (num i * β₀ * rexp (-((start i : ℝ) * η))) * (num i * β₀) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = b := by rw [hb]; ring
    · have h0 : X u = 0 := by
        funext τ v
        rw [hFunctionDef]
        simp [indexedShiftedStepCoeff, ProfileCodeData.ρ, hu, optionProfile, shiftedStepFunction]
      simp [h0, dampedMass, mass2]
  have hcard : (Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card ≤
      D.rowCount (num i) * D.Q (num i) := by
    calc _ ≤ (Finset.univ.image (D.y (num i))).card :=
          Finset.card_le_card fun u hu => by simpa using hu
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = _ := by simp
  calc ∑ u, dampedMass T (X u) * mass2 T (X u)
      ≤ ∑ u, (if (∃ p, D.y (num i) p = u) then b else 0) := Finset.sum_le_sum fun u _ => hP u
    _ = ((Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card : ℝ) * b := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hbNonneg

end Field

end ZetaTheory.ParameterEstimates.ProfileBucketFacts
