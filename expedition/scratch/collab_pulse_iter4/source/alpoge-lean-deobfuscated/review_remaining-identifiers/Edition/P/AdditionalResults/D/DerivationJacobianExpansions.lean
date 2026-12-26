/- Reading edition
Constructs dual derivations and Taylor-type power series homomorphisms, relates
logarithmic and ordinary Jacobians, computes chart determinants, and assembles a
specialized valuation estimate at projective charts.
-/

import P.AdditionalResults.P.PowerSeriesValuationData
import P.AdditionalResults.F.FiniteLogJacobianDerivativeBounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupportingContext.HeightAndValuationLemmas.GenericEvaluationAux
open SupplementaryConditions MvPolynomial Module BoundContext SupportingContext.HeightAndValuationLemmas
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem sum_smul_derivation_apply9 {ι : Type} (M : ι → K) (D' : ι → Derivation κ K K) (s : Finset ι) (g : K) :
    (∑ c ∈ s, M c • D' c) g = ∑ c ∈ s, M c * D' c g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc, Finset.sum_insert hc, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem exists_dual_derivations_of_jacobian_ne_zero (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) {u : Fin ν → K}
    (hu : base_scale_input D u ≠ 0) : ∃ D' : Fin ν → Derivation κ K K, (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ CommutingDerivations D' ∧
      ∀ u', base_scale_input D u' = base_scale_input D u * base_scale_input D' u' := by
  classical
  set M : Matrix (Fin ν) (Fin ν) K := Matrix.of fun a b => D a (u b) with hM
  have hDetUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  set Q := M⁻¹ with hQ
  have hQMul : Q * M = 1 := Matrix.nonsing_inv_mul M hDetUnit
  have hMulQ : M * Q = 1 := Matrix.mul_nonsing_inv M hDetUnit
  have hDualBasis : ∀ a b, (∑ c, Q a c • D c) (u b) = if a = b then 1 else 0 := by
    intro a b
    rw [sum_smul_derivation_apply9]
    have := congrFun (congrFun hQMul a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  refine ⟨fun a => ∑ c, Q a c • D c, hDualBasis, ?_, ?_⟩
  · intro a b g
    show (∑ c, Q a c • D c) ((∑ c, Q b c • D c) g) = (∑ c, Q b c • D c) ((∑ c, Q a c • D c) g)
    set E := ⁅(∑ c, Q a c • D c), (∑ c, Q b c • D c)⁆ with hEEq
    have hEZero : ∀ b', E (u b') = 0 := by
      intro b'
      rw [hEEq, Derivation.commutator_apply, hDualBasis a b', hDualBasis b b']
      split_ifs <;> simp
    let e : Fin ν → K := fun c => E (y c)
    have h0 : Matrix.vecMul e M = 0 := by
      funext b'
      show ∑ c, E (y c) * D c (u b') = 0
      rw [← (dual_derivations_commute2 hy hD).2 E (u b')]
      exact hEZero b'
    have he : e = Matrix.vecMul (Matrix.vecMul e M) Q := by
      rw [Matrix.vecMul_vecMul, hMulQ, Matrix.vecMul_one]
    rw [h0, Matrix.zero_vecMul] at he
    have hEgZero : E g = 0 := by
      rw [(dual_derivations_commute2 hy hD).2 E g]
      have : ∀ c, E (y c) = 0 := fun c => congrFun he c
      simp [this]
    rw [hEEq, Derivation.commutator_apply, sub_eq_zero] at hEgZero
    exact hEgZero
  · intro u'
    have hm : (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)) = Q * Matrix.of fun a b => D a (u' b) := by
      ext a b
      rw [Matrix.of_apply, sum_smul_derivation_apply9, Matrix.mul_apply]
      rfl
    show (Matrix.of fun a b => D a (u' b)).det = M.det * (Matrix.of fun a b => (∑ c, Q a c • D c) (u' b)).det
    rw [hm, Matrix.det_mul, ← mul_assoc, ← Matrix.det_mul, hMulQ, Matrix.det_one, one_mul]

theorem jacobian_chart_mul_pow_eq_sign (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (c : Fin (ν + 1)) :
    base_scale_input D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) (c.succAbove b) / (Fin.cons 1 y : Fin (ν + 1) → K) c) *
      (Fin.cons 1 y : Fin (ν + 1) → K) c ^ (ν + 1) = (-1) ^ (c : ℕ) := by
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  cases c using Fin.cases with
  | zero =>
    have e : base_scale_input D (fun b => (Fin.cons 1 y : Fin (ν + 1) → K) ((0 : Fin (ν + 1)).succAbove b) /
        (Fin.cons 1 y : Fin (ν + 1) → K) 0) = 1 := by
      unfold base_scale_input
      convert (Matrix.det_one : (1 : Matrix (Fin ν) (Fin ν) K).det = 1) using 2
      ext a b
      simp [hD, Matrix.one_apply]
    rw [e]
    simp
  | succ c' =>
    obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by have := c'.2; omega⟩
    have hyNe : y c' ≠ 0 := hy0 c'
    have hxc : (Fin.cons 1 y : Fin (n + 1 + 1) → K) c'.succ = y c' := Fin.cons_succ _ _ _
    rw [hxc]
    have e : base_scale_input D (fun b => (Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c') =
        (-1) ^ (c' : ℕ) * (-((y c')⁻¹ ^ 2)) * ((y c')⁻¹ ^ n) := by
      unfold base_scale_input
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single c']
      · have hMinimal20 : (Matrix.of fun a b => D a ((Fin.cons 1 y : Fin (n + 1 + 1) → K) (c'.succ.succAbove b) / y c')).submatrix
            c'.succAbove Fin.succ = (y c')⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := by
          ext a b
          have hSuccAboveNe : c'.succAbove a ≠ c' := Fin.succAbove_ne c' a
          simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_succAbove_succ, Fin.cons_succ,
            Derivation.leibniz_div, smul_eq_mul, hD, if_neg hSuccAboveNe, Fin.succAbove_right_inj, Matrix.smul_apply,
            Matrix.one_apply, mul_zero, sub_zero]
          split_ifs <;> simp only [mul_one, mul_zero, sub_zero, zero_mul] <;> field_simp
        rw [hMinimal20, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
        simp only [Matrix.of_apply, Fin.succ_succAbove_zero, Fin.cons_zero, Derivation.leibniz_div, smul_eq_mul,
          Derivation.map_one_eq_zero, hD, if_pos rfl, ↓reduceIte]
        ring
      · intro i _ hi
        simp [Fin.succ_succAbove_zero, Derivation.leibniz_div, hD, hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [e, Fin.val_succ, pow_succ]
    have h2 : (y c')⁻¹ ^ (2 + n) * y c' ^ (2 + n) = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hyNe)]
    linear_combination (-(-1 : K) ^ (c' : ℕ)) * h2

theorem shift_derivation_algebra_map_of_ne_nil (D' : Fin ν → Derivation κ K K) (a : κ) (l : List (Fin ν)) (hl : l ≠ []) :
    shiftDerivation D' l (algebraMap κ K a) = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    rw [shiftDerivation_cons]
    by_cases h : l = []
    · subst h
      rw [shiftDerivation_nil]
      exact (D' i).map_algebraMap a
    · rw [ih h, map_zero]
theorem toList_length_eq_degree (α : Fin ν →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
  rfl
theorem prod_pow_eq_pow_degree (ρ : K) (α : Fin ν →₀ ℕ) : (α.prod fun _ m => ρ ^ m) = ρ ^ α.degree := by
  rw [Finsupp.degree_apply, Finsupp.prod]
  exact Finset.prod_pow_eq_pow_sum _ _ _
theorem exists_scaled_taylor_hom_with_bound {D' : Fin ν → Derivation κ K K} (h : CommutingDerivations D') (ρ : K) : ∃ T : K →+* PowerSeries2 ν K,
    (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧ (∀ g, (T g).coeff 0 = g) ∧
    (∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D' a g) ∧ ∀ (O : ValuationSubring K) (N : ℕ) (g : K), (∀ q : ℚ, (q : K) ∈ O) →
      (∀ l : List (Fin ν), l.length ≤ N → O.valuation (ρ ^ l.length * shiftDerivation D' l g) ≤ 1) → Control O N (T g) 1 := by
  obtain ⟨hBoundK, hBasisProp⟩ := exists_taylor_hom_of_commuting (k := κ) h
  have := charZero_of_field_extension κ K
  have hc : ∀ g (α : Fin ν →₀ ℕ), MvPowerSeries.coeff α (hBoundK g) =
      shiftDerivation D' α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K) := fun g α => by
    rw [eq_div_iff (multiFactorial_cast_ne_zero κ K α), mul_comm, hBasisProp]
  refine ⟨(MvPowerSeries.rescale (fun _ => ρ)).comp hBoundK, ?_, ?_, ?_, ?_⟩
  · intro a
    ext α
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C, hc]
    by_cases hα : α = 0
    · subst hα
      simp [shiftDerivation_nil]
    · simp only [hα, ↓reduceIte]
      rw [shift_derivation_algebra_map_of_ne_nil D' a _ (fun h' => hα (by simpa using congrArg Multiset.toFinsupp (Multiset.toList_eq_nil.mp h'))), zero_div, mul_zero]
  · intro g
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc]
    simp [shiftDerivation_nil]
  · intro g a
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, Finsupp.toMultiset_single]
    simp [shiftDerivation_cons, shiftDerivation_nil]
  · intro O N g hq hg α hα
    rw [RingHom.comp_apply, MvPowerSeries.coeff_rescale, hc, prod_pow_eq_pow_degree, mul_div_assoc', div_eq_mul_inv]
    have h1 := hg α.toMultiset.toList (by rw [toList_length_eq_degree]; exact hα)
    rw [toList_length_eq_degree] at h1
    have h2 : (((α.prod fun _ n => n.factorial : ℕ) : K))⁻¹ ∈ O := by
      have := hq (((α.prod fun _ n => n.factorial : ℕ) : ℚ))⁻¹
      push_cast at this ⊢
      exact this
    exact (O.valuation_le_one_iff _).2 (mul_mem ((O.valuation_le_one_iff _).1 h1) h2)
theorem log_jacobian_det_eq_prod_inv_mul_det2 (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) :
    logJacobianDet2 D₁ u = (∏ i, (u i)⁻¹) * base_scale_input D₁ u := by
  rw [logJacobianDet2, base_scale_input, ← Matrix.det_mul_row]
  congr 1
  ext a i
  simp [div_eq_inv_mul]
theorem jacobian_ne_zero_of_logJacobian_ne_zero (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K) (h : logJacobianDet2 D₁ u ≠ 0) :
    base_scale_input D₁ u ≠ 0 ∧ ∀ i, u i ≠ 0 := by
  rw [log_jacobian_det_eq_prod_inv_mul_det2] at h
  refine ⟨right_ne_zero_of_mul h, fun i hi => ?_⟩
  apply left_ne_zero_of_mul h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, inv_zero])
theorem valuation_logJacobian_eq_of_units (O : ValuationSubring K) (D₁ : Fin ν → Derivation κ K K) (u : Fin ν → K)
    (h : ∀ i, O.valuation (u i) = 1) : O.valuation (logJacobianDet2 D₁ u) = O.valuation (base_scale_input D₁ u) := by
  rw [log_jacobian_det_eq_prod_inv_mul_det2, map_mul, map_prod]
  simp [map_inv₀, h]
theorem valuation_inv_sq_pow_mul_le_one (O : ValuationSubring K) (a b : K) (n : ℕ) (ha : a ≠ 0)
    (h : O.valuation b ≤ O.valuation a ^ (2 * n)) : O.valuation (((a ^ 2)⁻¹) ^ n * b) ≤ 1 := by
  have hWitness : O.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [map_mul, map_pow, map_inv₀, map_pow]
  calc ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation b ≤ ((O.valuation a ^ 2)⁻¹) ^ n * O.valuation a ^ (2 * n) :=
        by gcongr
    _ = 1 := by rw [inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hWitness)]
theorem det_eq_signed_scaled_jacobian_det (T : K →+* PowerSeries2 ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (r : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hr : r c = 1) :
    (constantLinearCoeffMatrix fun a => T (r a)).det = (-1) ^ (c : ℕ) * ρ ^ ν * base_scale_input D₁ (fun b => r (c.succAbove b)) := by
  rw [Matrix.det_succ_row _ c, Finset.sum_eq_single 0]
  · have hCoeffOne : (constantLinearCoeffMatrix fun a => T (r a)) c 0 = 1 := by simp [constantLinearCoeffMatrix, h0, hr]
    have hsub : (constantLinearCoeffMatrix fun a => T (r a)).submatrix c.succAbove (0 : Fin (ν + 1)).succAbove =
        Matrix.transpose (ρ • Matrix.of fun a b => D₁ a      (r (c.succAbove b))) := by
      ext b i
      rw [Matrix.submatrix_apply, Matrix.transpose_apply,    Matrix.smul_apply, Fin.succAbove_zero]
      simp only [constantLinearCoeffMatrix, Matrix.of_apply, Fin.cons_succ,    h1, smul_eq_mul]
    rw [hCoeffOne, hsub, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin]
    simp only [Fin.val_zero, add_zero, mul_one, base_scale_input]
    ring
  · intro j _ hj
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ i => simp [constantLinearCoeffMatrix, h1, hr]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem det_linearPart_chart_ratio (T : K →+* PowerSeries2 ν K) (ρ : K) (D₁ : Fin ν → Derivation κ K K)
    (h0 : ∀ g, (T g).coeff 0 = g) (h1 : ∀ g a, (T g).coeff (Finsupp.single a 1) = ρ * D₁ a g)
    (x : Fin (ν + 1) → K) (c : Fin (ν + 1)) (hc : x c ≠ 0) :
    (constantLinearCoeffMatrix fun a => T (x a / x c)).det = (-1) ^ (c : ℕ) * ρ ^ ν * base_scale_input D₁ (fun b => x (c.succAbove b) / x c) :=
  det_eq_signed_scaled_jacobian_det T ρ D₁ h0 h1 (fun a => x a / x c) c (div_self hc)
theorem one_le_mul_pow_of_product_eq_one (O : ValuationSubring K) (W r a b : O.ValueGroup) (j : ℕ)
    (h : W * r ^ (2 * ν) * a = 1) (hr : r ^ j ≤ b) (ha : a ≤ b) : 1 ≤ W ^ j * b ^ (j + 2 * ν) := by
  calc (1 : O.ValueGroup) = (W * r ^ (2 * ν) * a) ^ j := by rw [h, one_pow]
    _ = W ^ j * (r ^ j) ^ (2 * ν) * a ^ j := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * ν) j]
    _ ≤ W ^ j * b ^ (2 * ν) * b ^ j := by gcongr
    _ = W ^ j * b ^ (j + 2 * ν) := by rw [pow_add, mul_assoc, mul_comm (b ^ (2 * ν))]

theorem exists_finset_log_jacobian_valuation_bound (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, logJacobianDet2 D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* PowerSeries2 ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, Control O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → Control O N (T g) 1) ∧
        1 ≤ O.valuation (constantLinearCoeffMatrix fun a => T (x a / x c)).det ^ j * O.valuation (logJacobianDet2 D u * x c ^ (ν + 1)) ^ (j + 2 * ν) := by
  classical
  subst hx
  set x : Fin (ν + 1) → K := Fin.cons 1 y with hxd
  have hy0 : ∀ b, y b ≠ 0 := fun b hb => by
    have h := hD b b
    rw [hb, map_zero, if_pos rfl] at h
    exact zero_ne_one h
  have hx0 : ∀ a, x a ≠ 0 := fun a => by
    refine Fin.cases ?_ (fun b => ?_) a
    · simp [x]
    · simp [x, hy0]
  have hjc : ∀ c : Fin (ν + 1), base_scale_input D (fun b => x (c.succAbove b) / x c) * x c ^ (ν + 1) = (-1) ^ (c : ℕ) :=
    fun c => jacobian_chart_mul_pow_eq_sign hD c
  have hDetNe : ∀ c : Fin (ν + 1), base_scale_input D (fun b => x (c.succAbove b) / x c) ≠ 0 := fun c h => by
    have h' := hjc c
    rw [h, zero_mul] at h'
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h'.symm
  choose chartAt2 hDataBound2 hDAuxBound2 hDLogAux using
    (fun u hu => exists_dual_derivations_of_jacobian_ne_zero hy hD hu : ∀ u : Fin ν → K, base_scale_input D u ≠ 0 → ∃ D' : Fin ν → Derivation κ K K,
      (∀ a b, D' a (u b) = if a = b then 1 else 0) ∧ CommutingDerivations D' ∧ ∀ u', base_scale_input D u' = base_scale_input D u * base_scale_input D' u')
  obtain ⟨S', hS'⟩ : ∃ S' : Set K, S' = S₀ ∪ {1} ∪ Set.range (fun q : Fin (ν + 1) × Fin (ν + 1) => x q.1 / x q.2) :=
    ⟨_, rfl⟩
  have hSPrimeFinite : S'.Finite := hS' ▸ (hS.union (Set.finite_singleton 1)).union (Set.finite_range _)
  have hOneMemSPrime : (1 : K) ∈ S' := by rw [hS']; exact Or.inl (Or.inr rfl)
  have hRatioMemSPrime : ∀ a c, x a / x c ∈ S' := fun a c => by rw [hS']; exact Or.inr ⟨(a, c), rfl⟩
  have hSubset : ∀ g ∈ S₀, g ∈ S' := fun g hg => by rw [hS']; exact Or.inl (Or.inl hg)
  choose outputKeys hProjectionSpec hExistsOutput using fun (u : Fin ν → K) (hu : base_scale_input D u ≠ 0) =>
    exists_finite_log_jacobian_bounds (chartAt2 u hu) u (hDataBound2 u hu) ⊤ (fun _ _ _ => Subfield.mem_top _) (fun _ => Subfield.mem_top _) S' hSPrimeFinite
      (fun _ _ => Subfield.mem_top _) N
  obtain ⟨stepSet, hOutputDef⟩ : ∃ stepSet : (Fin ν → K) → Finset (Fin ν → K),
      stepSet = fun u => if hu : base_scale_input D u ≠ 0 then outputKeys u hu else ∅ := ⟨_, rfl⟩
  have hStepMem : ∀ u u', u' ∈ stepSet u → ∃ hu : base_scale_input D u ≠ 0, u' ∈ outputKeys u hu := fun u u' h => by
    by_cases hu : base_scale_input D u ≠ 0
    · refine ⟨hu, ?_⟩
      have e : stepSet u = outputKeys u hu := by rw [hOutputDef]; exact dif_pos hu
      rwa [e] at h
    · have e : stepSet u = ∅ := by rw [hOutputDef]; exact dif_neg hu
      rw [e] at h
      simp at h
  obtain ⟨Lv, hLvSpec2, hLvSpec⟩ : ∃ Lv : Fin (ν + 1) → ℕ → Finset (Fin ν → K),
      (∀ c, Lv c 0 = {fun b => x (c.succAbove b) / x c}) ∧ ∀ c i, Lv c (i + 1) = (Lv c i).biUnion stepSet :=
    ⟨fun c i => Nat.rec {fun b => x (c.succAbove b) / x c} (fun _ s => s.biUnion stepSet) i, fun _ => rfl, fun _ _ => rfl⟩
  have hinv : ∀ c i, ∀ u ∈ Lv c i, base_scale_input D u ≠ 0 ∧ ∀ k, u k ≠ 0 := by
    intro c i
    induction i with
    | zero =>
      intro u hu
      rw [hLvSpec2, Finset.mem_singleton] at hu
      subst hu
      exact ⟨hDetNe c, fun k => div_ne_zero (hx0 _) (hx0 _)⟩
    | succ i ih =>
      intro u' hu'
      rw [hLvSpec, Finset.mem_biUnion] at hu'
      obtain ⟨u, hu, h'⟩ := hu'
      obtain ⟨hu0, h''⟩ := hStepMem u u' h'
      obtain ⟨h1, h2⟩ := jacobian_ne_zero_of_logJacobian_ne_zero _ _ (hProjectionSpec u hu0 u' h'').1
      exact ⟨by rw [hDLogAux u hu0 u']; exact mul_ne_zero hu0 h1, h2⟩
  refine ⟨Finset.univ.biUnion fun c => Lv c j, fun u hu => ?_, fun O hO c hc => ?_⟩
  · rw [Finset.mem_biUnion] at hu
    obtain ⟨c, -, hu⟩ := hu
    obtain ⟨h1, h2⟩ := hinv c j u hu
    rw [log_jacobian_det_eq_prod_inv_mul_det2]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (h2 k)) h1
  have hExistsStep : ∀ u : Fin ν → K, ∃ u' : Fin ν → K, base_scale_input D u ≠ 0 → (∀ k, u k ∈ O) → ∃ hu : base_scale_input D u ≠ 0,
      u' ∈ stepSet u ∧ (∀ k, O.valuation (u' k) = 1) ∧ 1 ≤ O.valuation (logJacobianDet2 (chartAt2 u hu) u') ∧
      ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (shiftDerivation (chartAt2 u hu) l g) ≤ O.valuation (logJacobianDet2 (chartAt2 u hu) u') ^ (2 * l.length) := by
    intro u
    by_cases hu : base_scale_input D u ≠ 0
    · by_cases hNotMem55 : ∀ k, u k ∈ O
      · obtain ⟨u', hu', h1, h2, h3⟩ := hExistsOutput u hu O hNotMem55 1 hOneMemSPrime one_ne_zero
        refine ⟨u', fun _ _ => ⟨hu, ?_, fun k => ?_, h2, fun l hl g hg hMemO16 => (h3 l hl).1 g hg hMemO16⟩⟩
        · have e : stepSet u = outputKeys u hu := by rw [hOutputDef]; exact dif_pos hu
          rw [e]
          exact hu'
        · rcases h1 k with e | e
          · exact e
          · rw [e, map_one]
      · exact ⟨u, fun _ h => absurd h hNotMem55⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose f hf using hExistsStep
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → Fin ν → K, p 0 = (fun b => x (c.succAbove b) / x c) ∧ ∀ i, p (i + 1) = f (p i) :=
    ⟨fun i => f^[i] (fun b => x (c.succAbove b) / x c), rfl, fun i => Function.iterate_succ_apply' f i _⟩
  have hQ : ∀ i, p i ∈ Lv c i ∧ ∀ k, p i k ∈ O := by
    intro i
    induction i with
    | zero => exact ⟨by rw [hp0, hLvSpec2]; exact Finset.mem_singleton_self _, fun k => by rw [hp0]; exact hc _⟩
    | succ i ih =>
      obtain ⟨hu, h1, h2, -⟩ := hf (p i) (hinv c i _ ih.1).1 ih.2
      rw [hpS]
      refine ⟨?_, fun k => (O.valuation_le_one_iff _).1 (h2 k).le⟩
      rw [hLvSpec, Finset.mem_biUnion]
      exact ⟨p i, ih.1, h1⟩
  have hG : ∀ i, ∃ hu : base_scale_input D (p i) ≠ 0, p (i + 1) ∈ stepSet (p i) ∧ (∀ k, O.valuation (p (i + 1) k) = 1) ∧
      1 ≤ O.valuation (logJacobianDet2 (chartAt2 (p i) hu) (p (i + 1))) ∧ ∀ l : List (Fin ν), l.length ≤ N → ∀ g ∈ S', g ∈ O →
        O.valuation (shiftDerivation (chartAt2 (p i) hu) l g) ≤ O.valuation (logJacobianDet2 (chartAt2 (p i) hu) (p (i + 1))) ^ (2 * l.length) :=
    fun i => by rw [hpS]; exact hf (p i) (hinv c i _ (hQ i).1).1 (hQ i).2
  choose hu hnx hunit hR1 hScale43 using hG
  obtain ⟨ratio, hRatioEq⟩ : ∃ ratio : ℕ → O.ValueGroup, ∀ i, ratio i = O.valuation (logJacobianDet2 (chartAt2 (p i) (hu i)) (p (i + 1))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJEq⟩ : ∃ J : ℕ → O.ValueGroup, ∀ i, J i = O.valuation (base_scale_input D (p i)) * O.valuation (x c) ^ (ν + 1) :=
    ⟨_, fun _ => rfl⟩
  have hv1 : O.valuation ((-1 : K) ^ (c : ℕ)) = 1 := by rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have hJZero : J 0 = 1 := by rw [hJEq, hp0, ← map_pow, ← map_mul, hjc, hv1]
  have hJSucc : ∀ i, J (i + 1) = J i * ratio i := fun i => by
    rw [hJEq, hJEq, hRatioEq, hDLogAux (p i) (hu i) (p (i + 1)), map_mul, ← valuation_logJacobian_eq_of_units O _ _ (hunit i)]
    exact mul_right_comm _ _ _
  have hRatioGeOne : ∀ i, 1 ≤ ratio i := fun i => by rw [hRatioEq]; exact hR1 i
  have hJProd : ∀ m, J m = ∏ i ∈ Finset.range m, ratio i := by
    intro m
    induction m with
    | zero => rw [hJZero, Finset.prod_range_zero]
    | succ m ih => rw [hJSucc, ih, Finset.prod_range_succ]
  have hJMono : Monotone J := monotone_nat_of_le_succ fun i => by
    rw [hJSucc]
    exact le_mul_of_one_le_right' (hRatioGeOne i)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨i0, hi0Mem, hMinimal20⟩ := (Finset.range (j' + 1)).exists_min_image ratio ⟨0, by simp⟩
  have hPowLe : ratio i0 ^ (j' + 1) ≤ J (j' + 1) := by
    rw [hJProd]
    have h := Finset.pow_card_le_prod (Finset.range (j' + 1)) ratio (ratio i0) hMinimal20
    rwa [Finset.card_range] at h
  have hJLe : J i0 ≤ J (j' + 1) := hJMono (Finset.mem_range.1 hi0Mem).le
  have hPairDetNeZero : logJacobianDet2 (chartAt2 (p i0) (hu i0)) (p (i0 + 1)) ≠ 0 := by
    obtain ⟨hu', h'⟩ := hStepMem _ _ (hnx i0)
    exact (hProjectionSpec (p i0) hu' _ h').1
  obtain ⟨T, hTSpec, hBasisProp, hTFirst, hTSecond⟩ := exists_scaled_taylor_hom_with_bound (hDAuxBound2 (p i0) (hu i0)) ((logJacobianDet2 (chartAt2 (p i0) (hu i0)) (p (i0 + 1)) ^ 2)⁻¹)
  have hTBounded : ∀ g ∈ S', g ∈ O → Control O N (T g) 1 := fun g hg hMemO16 =>
    hTSecond O N g hO fun l hl => valuation_inv_sq_pow_mul_le_one O _ _ _ hPairDetNeZero (hScale43 i0 l hl g hg hMemO16)
  refine ⟨p (j' + 1), Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, (hQ _).1⟩, hunit j', T, hTSpec, hBasisProp,
    fun a => hTBounded _ (hRatioMemSPrime a c) (hc a), fun g hg hMemO16 => hTBounded g (hSubset g hg) hMemO16, ?_⟩
  have hlast : O.valuation (logJacobianDet2 D (p (j' + 1)) * x c ^ (ν + 1)) = J (j' + 1) := by
    rw [hJEq, map_mul, valuation_logJacobian_eq_of_units O _ _ (hunit j'), map_pow]
  rw [hlast]
  refine one_le_mul_pow_of_product_eq_one O _ (ratio i0) (J i0) _ _ ?_ hPowLe hJLe
  rw [det_linearPart_chart_ratio T _ _ hBasisProp hTFirst x c (hx0 c), hJEq, hRatioEq]
  have hch := hjc c
  rw [hDLogAux (p i0) (hu i0) (fun b => x (c.succAbove b) / x c)] at hch
  have hWitness := congrArg O.valuation hch
  rw [hv1, map_mul, map_mul, map_pow] at hWitness
  have hr0 : O.valuation (logJacobianDet2 (chartAt2 (p i0) (hu i0)) (p (i0 + 1))) ≠ 0 := (Valuation.ne_zero_iff _).2 hPairDetNeZero
  simp only [map_mul, map_pow, map_inv₀, Valuation.map_neg, map_one, one_pow, one_mul]
  calc ((O.valuation (logJacobianDet2 (chartAt2 (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
        O.valuation (base_scale_input (chartAt2 (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
        O.valuation (logJacobianDet2 (chartAt2 (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν) *
        (O.valuation (base_scale_input D (p i0)) * O.valuation (x c) ^ (ν + 1))
      = (((O.valuation (logJacobianDet2 (chartAt2 (p i0) (hu i0)) (p (i0 + 1))) ^ 2)⁻¹) ^ ν *
          O.valuation (logJacobianDet2 (chartAt2 (p i0) (hu i0)) (p (i0 + 1))) ^ (2 * ν)) *
        (O.valuation (base_scale_input D (p i0)) * O.valuation (base_scale_input (chartAt2 (p i0) (hu i0)) fun b => x (c.succAbove b) / x c) *
          O.valuation (x c) ^ (ν + 1)) := by ac_rfl
    _ = 1 := by rw [hWitness, mul_one, inv_pow, ← pow_mul, inv_mul_cancel₀ (pow_ne_zero _ hr0)]

end
end SupportingContext.HeightAndValuationLemmas.GenericEvaluationAux
