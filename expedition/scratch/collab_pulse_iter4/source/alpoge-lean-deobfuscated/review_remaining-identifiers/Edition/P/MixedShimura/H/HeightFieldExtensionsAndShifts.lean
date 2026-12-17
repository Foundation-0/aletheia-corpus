/- Reading edition
Controls degrees of field extensions adjoining roots, shows projective heights are
nonnegative, realizes prescribed quadratic coordinates by symmetric matrices and assembles
the main bound.
-/

import P.MixedShimura.E.EffectiveSymplecticProductReduction
import P.MixedShimura.M.MixedThetaCoordinatesUnderLowFixingAction
import P.MixedShimura.T.ThetaWeightParallelogram

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.Assembly7
open Matrix Complex Siegel2 MixedShimura2.PointedDifferentialAlgebra
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio GlobalSections2)
open MixedShimura2.MixedArithmeticBounds (firstRadius HeightAxioms Le hqFixed shiftedCentralBlock)
open MixedShimura2.B (quadraticFormValue normExponent pairSupportIndicator realPeriodCoords intVecToReal)

variable {g r M : ℕ}

theorem exists_field_containing_root (k : ComplexSubfield) [FiniteDimensional ℚ k] {n : ℕ} (n0 : 0 < n) {x : ℂ} (h : x ^ n ∈ k) : ∃ K : ComplexSubfield,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * n ∧ x ∈ K := by
  have hp := Polynomial.monic_X_pow_sub_C (⟨_, h⟩ : k) n0.ne'
  have hr : Polynomial.aeval x (Polynomial.X ^ n - Polynomial.C (⟨_, h⟩ : k)) = 0 := by simp
  have hi : IsIntegral k x := ⟨_, hp, hr⟩
  haveI := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin k {x}).restrictScalars ℚ,
    Module.Finite.trans (R := ℚ) k (IntermediateField.adjoin k {x}),
    fun y hy => (IntermediateField.adjoin k {x}).algebraMap_mem ⟨y, hy⟩,
    (Module.finrank_mul_finrank ℚ k (IntermediateField.adjoin k {x})).ge.trans (Nat.mul_le_mul_left _ ?_),
    IntermediateField.mem_adjoin_simple_self k x⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (Polynomial.natDegree_le_natDegree (minpoly.min k x hp hr)).trans Polynomial.natDegree_X_pow_sub_C.le

theorem exists_extension_finrank_le_pow_card {ι : Type} (k : ComplexSubfield) [FiniteDimensional ℚ k] (γ : ι → ℂ) (N : ℕ)
    (h : ∀ i (K : ComplexSubfield), FiniteDimensional ℚ K → k ≤ K → ∃ K' : ComplexSubfield, FiniteDimensional ℚ K' ∧ K ≤ K' ∧
      Module.finrank ℚ K' ≤ Module.finrank ℚ K * N ∧ γ i ∈ K') (s : Finset ι) : ∃ K : ComplexSubfield, FiniteDimensional ℚ K ∧
      k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * N ^ s.card ∧ ∀ i ∈ s, γ i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨K, f, l, d, m⟩ := ih
    obtain ⟨K', f', l', d', m'⟩ := h a K f l
    refine ⟨K', f', l.trans l', ?_, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ m') fun h => l' (m i h)⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact d'.trans (Nat.mul_le_mul_right _ d)

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem projective_height_le_of_scaled_coords (h1 : HeightAxioms) {x : κ → ℂ} {y : κ' → ℂ} (hy : HasBoundedAnnihilatingPolynomial y) (x0 : x ≠ 0) {s : ℂ} (s0 : s ≠ 0)
    (h : ∀ i, ∃ j, s * x i = y j) : HasBoundedAnnihilatingPolynomial x ∧ projectiveHeight x ≤ projectiveHeight y := by
  have l : Le 0 (s • x) y := fun Γ _ ν t _ => by
    rw [pow_zero, one_mul]
    exact Finset.sup_le fun i _ => by
      obtain ⟨j, e⟩ := h i
      rw [Pi.smul_apply, smul_eq_mul, e]
      exact Finset.le_sup (f := fun j => ν (y j)) (Finset.mem_univ j)
  obtain ⟨a, b⟩ := (h1.1 _ _ _ _ _ l).2 hy (smul_ne_zero s0 x0)
  have c := (h1.2.1 _ _ a).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at c
  exact ⟨c.1, by rw [c.2]; simpa using b⟩

theorem slice_dimension_reduction (h0 : GlobalSections2) {k : ComplexSubfield} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : firstRadius k x) (x0 : x ≠ 0) : HasBoundedAnnihilatingPolynomial x :=
  (h0.1 κ x).2.1.2 ⟨x0, fun i j => (IsAlgebraic.of_finite ℚ (⟨_, h i j⟩ : k)).algHom k.val⟩

theorem projectiveHeight_nonneg (h0 : GlobalSections2) {x : κ → ℂ} (h : HasBoundedAnnihilatingPolynomial x) : 0 ≤ projectiveHeight x :=
  let ⟨t, ht⟩ := h; ((h0.1 κ x).1 t ht).1 ▸ ((h0.1 κ x).1 t ht).2

theorem projective_height_mul_prod_choices_le (h1 : HeightAxioms) {ι : Type} {x : κ → ℂ} (hx : HasBoundedAnnihilatingPolynomial x) (x0 : x ≠ 0) {γ : ι → ℂ} {H : ℝ}
    (hγ : ∀ p, HasBoundedAnnihilatingPolynomial ![1, γ p] ∧ projectiveHeight ![1, γ p] ≤ H) {e : ι → κ → ℂ} (e0 : ∀ p i, e p i ≠ 0)
    (he : ∀ p i, ∃ b, e p i = ![1, γ p] b) (s : Finset ι) :
    HasBoundedAnnihilatingPolynomial (fun i => x i * ∏ p ∈ s, e p i) ∧ projectiveHeight (fun i => x i * ∏ p ∈ s, e p i) ≤ projectiveHeight x + s.card * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert a s ha ih =>
    obtain ⟨i₀, h0⟩ := Function.ne_iff.1 x0
    obtain ⟨p1, p2⟩ := h1.2.2 _ _ _ _ ih.1 (hγ a).1
    obtain ⟨hSchemeBound, hPairSumBound⟩ := projective_height_le_of_scaled_coords h1 (x := fun i => x i * ∏ p ∈ insert a s, e p i) p1 (Function.ne_iff.2
      ⟨i₀, mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun p _ => e0 p i₀)⟩) one_ne_zero fun i => by
        obtain ⟨b, hb⟩ := he a i
        exact ⟨(i, b), by rw [one_mul, Finset.prod_insert ha, hb, mul_comm (![1, γ a] b), mul_assoc]⟩
    refine ⟨hSchemeBound, hPairSumBound.trans ?_⟩
    rw [p2, Finset.card_insert_of_notMem ha]
    push_cast
    linarith [ih.2, (hγ a).2]

end

theorem shift (base_ad_cube_mul_vec : MixedCoordinateStatement) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm) :
    T + idempotent_combination_mul g S ∈ siegelBlockMatrices g r ∧ tau2 (T + idempotent_combination_mul g S) = tau2 T ∧ lowerUnit (T + idempotent_combination_mul g S) = lowerUnit T ∧
      hSignSq (T + idempotent_combination_mul g S) = hSignSq T + S ∧ ∀ k : PreservesUpper g r M, co M (T + idempotent_combination_mul g S) k = co M T k * ex (quadraticFormValue S k.1 / 2) := by
  obtain ⟨-, a2, -, hTBound⟩ := (base_ad_cube_mul_vec g r).1 T hT
  obtain ⟨hScaledNOneLe, hMulNOneLeTagCapacity, hFirstIndexCardLe, hFirstCostLeSize, -⟩ := (base_ad_cube_mul_vec g r).2.1 (tau2 T) hT.2 (lowerUnit T) _ (a2.add hS)
  rw [hTBound]
  refine ⟨hScaledNOneLe, hMulNOneLeTagCapacity, hFirstIndexCardLe, hFirstCostLeSize, fun ⟨o, c⟩ => ?_⟩
  rw [B.coord_eq_levelTheta_mul_exp hScaledNOneLe, B.coord_eq_levelTheta_mul_exp hT, hMulNOneLeTagCapacity, hFirstIndexCardLe, hFirstCostLeSize, B.quadValue_add, add_div, B.ex_add, mul_assoc]

theorem exists_symm_of_vanishing_none (t : UpperIndex r → ℂ) (h : t none = 0) : ∃ S : CoordinateFamily r, S.IsSymm ∧ ∀ o, quadraticFormValue S o = t o := by
  obtain ⟨S, s1, s2, hUpperEntries⟩ : ∃ S : CoordinateFamily r, S.IsSymm ∧ (∀ i, S i i = t (B.degree4 i)) ∧ ∀ i j (h : i < j),
      S i j = (t (some ⟨(i, j), h.le⟩) - (t (B.degree4 i) + t (B.degree4 j))) / 2 := by
    refine ⟨Matrix.of fun i j => if i = j then t (B.degree4 i) else
      (t (some ⟨(min i j, max i j), min_le_max⟩) - (t (B.degree4 i) + t (B.degree4 j))) / 2, IsSymm.ext fun i j => ?_,
      fun i => if_pos rfl, fun i j h => ?_⟩
    · by_cases e : i = j
      · rw [e]
      · simp only [Matrix.of_apply, if_neg e, if_neg (Ne.symm e), min_comm j i, max_comm j i, add_comm (t (B.degree4 j))]
    · simp only [Matrix.of_apply, if_neg h.ne, min_eq_left h.le, max_eq_right h.le]
  refine ⟨S, s1, ?_⟩
  rintro (_ | ⟨⟨i, j⟩, h'⟩)
  · simp [quadraticFormValue, h, dotProduct, realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator]
  rcases h'.eq_or_lt with e | e
  · obtain rfl : i = j := e
    exact Eq.trans (by simp [quadraticFormValue, show realPeriodCoords (normExponent (some ⟨(i, i), h'⟩)) = _ from B.complexPairVector_diag_eq_single i]) (s2 i)
  · have e' : i < j := e
    have : realPeriodCoords (normExponent (some ⟨(i, j), h'⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator, a, e'.ne]
      · by_cases b : k = j
        · simp [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator, b, e'.ne']
        · simp [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator, a, b]
    have h2 : quadraticFormValue S (some ⟨(i, j), h'⟩) = S i i + S j i + (S i j + S j j) := by simp [quadraticFormValue, this, mulVec_add, add_dotProduct]
    rw [h2, s1.apply i j, s2, s2, hUpperEntries i j e']
    ring

theorem main_bound_holds : ProductDescentHeightReduction := by
  intro X h0 h1 hXAux hds beta g₁
  obtain ⟨M₀, p0, hb⟩ := beta g₁
  refine ⟨2 * M₀, by omega, fun M hM hd g₀ r => ?_⟩
  obtain ⟨c₂, hb⟩ := hb M hM ((dvd_mul_left _ _).trans hd) r
  obtain ⟨c₁, ho⟩ := hXAux r
  have base_ad_cube_mul_vec := X.zero_add_shift_eq_mixed_add_zero.2.2.1
  have hCoeffExistsNeZero : ∀ {g : ℕ}, ∀ T ∈ siegelBlockMatrices g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (tau2 T) hT.2).1 (lowerUnit T *ᵥ normExponent o))
    exact ⟨i, by rw [B.coord_eq_levelTheta_mul_exp hT]; exact mul_ne_zero hi (B.ex_ne_zero _)⟩
  have hCoeffNeZero : ∀ {g : ℕ}, ∀ T ∈ siegelBlockMatrices g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := hCoeffExistsNeZero T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, hAEq⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (PreservesUpper g₁ r M) * Fintype.card (PreservesUpper (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨hAdjointPairs, hKAddTwo, hLower, hFirstTerm⟩ ⟨⟨_, hAtomTight, hTU, tb⟩, _, sU, hRatSympBilin⟩ ad hV => ?_⟩
  choose c hc using hCoeffExistsNeZero T₁ t₁
  obtain ⟨S₁, hSOneSpec, q₁⟩ := exists_symm_of_vanishing_none (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) base_ad_cube_mul_vec t₀ hSOneSpec.neg
  obtain ⟨u₁, hLeMul, hShiftDifference, u4, hShiftComparison2⟩ := shift (M := M) base_ad_cube_mul_vec t₁ hSOneSpec
  have hNegSOneBound := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ hSOneSpec.neg
  rw [neg_neg] at hNegSOneBound
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [hNegSOneBound] at hz
  have hη : ∀ o, co M (T₁ + idempotent_combination_mul g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [hShiftComparison2, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← hLeMul] at ad
  rw [← hShiftDifference] at hV
  have hCoeffNone := hc none
  clear hLeMul hShiftDifference hShiftComparison2 q₁ hNegSOneBound hc
  generalize co M T₁ (none, c none) = η at hη hCoeffNone
  generalize T₁ + idempotent_combination_mul g₁ S₁ = T at u₁ u4 hz hη ad hV
  have hj : ∀ o x y, ∃ j, co M (T₀ + idempotent_combination_mul g₀ (-S₁)) (o, x) * co M T (o, y) = co M (diagonalPullProduct T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + idempotent_combination_mul g₀ (-S₁)) i = co M (diagonalPullProduct T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = coordinateRatio (co M (diagonalPullProduct T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := hCoeffExistsNeZero _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [coordinateRatio, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := slice_dimension_reduction h0 hFirstTerm (hCoeffNeZero _ hAdjointPairs)
  have z0 := projectiveHeight_nonneg h0 az
  obtain ⟨hXShift, hXBound⟩ := projective_height_le_of_scaled_coords h1 az (hCoeffNeZero _ u₀) hCoeffNone hx
  obtain ⟨ar, pr⟩ := MixedShimura2.MixedArithmeticBounds.I.products_height_le_card_mul h1 az z0
  obtain ⟨ay, hYBound⟩ := projective_height_le_of_scaled_coords h1 ar (hCoeffNeZero _ u₁) (inv_ne_zero hCoeffNone) hy
  obtain ⟨hYAux, hYEstimate⟩ := MixedShimura2.MixedArithmeticBounds.I.products_height_le_card_mul h1 ay (projectiveHeight_nonneg h0 ay)
  have hShiftedCoeff : firstRadius k (co M (T₀ + idempotent_combination_mul g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ hCoeffNone, e, e']; exact hFirstTerm j j'
  have ry : firstRadius k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero hCoeffNone), e, e']; exact div_mem (hFirstTerm _ _) (hFirstTerm _ _)
  obtain ⟨D, χ, hDSpec, D1, hχ, hL⟩ := ho L Y hAtomTight hRatSympBilin
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hDSpec.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : CoordinateFamily r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * hSignSq T).trace := ⟨_, rfl⟩
  have hSTwoSymm : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have hYAddTwoPos : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [hAEq, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) hYAddTwoPos
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have hZeroQuotientMap : realMatrix (hqFixed 1 (0 : MixedShimura2.IsPowerProductForm g₁ r ℤ)) = 0 := by ext i j; simp [realMatrix, hqFixed]
  have step : ∀ (p : Fin r × Fin r) (K : ComplexSubfield), FiniteDimensional ℚ K → k ≤ K → ∃ K' : ComplexSubfield, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      HasBoundedAnnihilatingPolynomial ![1, ex (S₂ p.1 p.2 / 2)] ∧ projectiveHeight ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (projectiveHeight (coordinateRatio (co M T)) + 1) := by
    intro p K degreeBound23 hMemK2
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, degreeBound23, hMemK2 hLower, fun i j => hMemK2 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos hYAddTwoPos))
      (sU.trans (Submodule.span_mono fun w ⟨hWidthBound, Z, hALePow2, hOneLePow17⟩ => ⟨hWidthBound, Z, fun i j => (hALePow2 i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), hOneLePow17⟩))
      (fun w hw => by
        have := ad.2.2
        generalize hcLe2 (tau2 T) = evalSup at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, hTU b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [hZeroQuotientMap, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have hZeroQuotientEq : shiftedCentralBlock T (hqFixed 1 0) = hSignSq T := by
      rw [shiftedCentralBlock, hZeroQuotientMap]; ext i j; simp [scaledBoxBudget, local_rules]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * shiftedCentralBlock T (hqFixed 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.ex_pow_eq_ex_mul, hZeroQuotientEq, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have hTwoDNPos : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := exists_field_containing_root K₁ hTwoDNPos m₁
    have hExpPair : HasBoundedAnnihilatingPolynomial ![1, ex (S₂ p.1 p.2 / 2)] := slice_dimension_reduction h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, hExpPair, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ hExpPair).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (projectiveHeight_nonneg h0 hExpPair) (Nat.one_le_cast.2 hTwoDNPos)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [projectiveHeight_nonneg h0 hYAux]))))
  obtain ⟨K, degreeBound23, hMemK2, hKBound, hKSpec⟩ := exists_extension_finrank_le_pow_card k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → PreservesUpper g₀ r M → ℂ := fun p i => ex (realPeriodCoords (normExponent i.1) p.1 * (S₂ p.1 p.2 * realPeriodCoords (normExponent i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, realPeriodCoords (normExponent i.1) j = 0 ∨ realPeriodCoords (normExponent i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator]
      · simp only [realPeriodCoords, normExponent, intVecToReal, pairSupportIndicator, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.ex_zero]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.ex_zero]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, hShiftComparison⟩ := shift (M := M) base_ad_cube_mul_vec t₀ (hSOneSpec.neg.add hSTwoSymm)
  have hCoeffShiftProd : co M (T₀ + idempotent_combination_mul g₀ (-S₁ + S₂)) = fun i => co M (T₀ + idempotent_combination_mul g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [hShiftComparison, (shift base_ad_cube_mul_vec t₀ hSOneSpec.neg).2.2.2.2, B.quadValue_add, add_div, B.ex_add, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, quadraticFormValue, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have hPairCard : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, hSOneSpec.neg.add hSTwoSymm, ?_, hMemK2, hKBound.trans ?_, ⟨v₀, degreeBound23, hMemK2 hLower, fun i j => ?_⟩, ?_⟩
  · have := (baseChangeSubmodule ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (hSignSq T) ((base_ad_cube_mul_vec g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [hPairCard, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hYAddTwoPos (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, hKSpec p hp]
    rw [hCoeffShiftProd, mul_div_mul_comm]
    exact mul_mem (hMemK2 (hShiftedCoeff i j)) (div_mem (m i) (m j))
  · rw [hCoeffShiftProd]
    refine (projective_height_mul_prod_choices_le h1 hXShift (hCoeffNeZero _ u₀) (fun p => (step p k hKAddTwo le_rfl).elim fun _ h => h.2) (fun _ _ => B.ex_ne_zero _) he
      Finset.univ).2.trans ?_
    have hWidthBound : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have hALePow2 : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have hOneLePow17 := one_le_pow₀ (n := a) hWidthBound
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hALePow2 (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ hWidthBound (Nat.le_add_left _ _)))) (by linarith))
    have hMulEstimate := hYEstimate.trans (mul_le_mul_of_nonneg_left (hYBound.trans pr) (Nat.cast_nonneg _))
    rw [hPairCard, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at hMulEstimate
    generalize Fintype.card (PreservesUpper g₁ r M) * Fintype.card (PreservesUpper (g₀ + g₁) r M) = q at hMulEstimate ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at hOneLePow17 ⊢
    have hCoeffAddOneLe : projectiveHeight (coordinateRatio (co M T)) + 1 ≤ ((q : ℝ) + 1) * (projectiveHeight (co M (diagonalPullProduct T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hCoeffAddOneLe (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans hOneLePow17)),
      mul_le_mul_of_nonneg_right hOneLePow17 z0]

end MixedShimura2.Assembly7
