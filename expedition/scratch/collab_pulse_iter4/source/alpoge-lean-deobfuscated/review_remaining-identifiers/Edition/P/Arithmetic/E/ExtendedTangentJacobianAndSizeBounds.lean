/- Reading edition
Uses the chain rule and a block triangular Jacobian to verify extended tangent equations
and nonsingularity, then bounds the extended system and its coordinate representations.
-/

import P.Arithmetic.N.NonzeroCoordinateTangentExtension

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm.PolynomialDirectionalCalculus
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem sum_aeval_pderiv_X_mul {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem directional_deriv_var2 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x w : ι → k) (n : ι) :
    directionalDeriv2 c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [directionalDeriv2, pderiv_X, Pi.single_apply]

theorem directional_deriv_lift (c : 𝓛.γ → k) (w : ExtendedIndex 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    directionalDeriv2 c (trivialAbelianVariety 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, evalParamsVars c a (pderiv (.inr m) P) * ∑ l,
          aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv l (coord2 𝓛 a ξ m)) * w l := by
  classical
  have hWitness : (fun n => evalParamsVars c (trivialAbelianVariety 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coord2 𝓛 a ξ l)) n :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [evalParamsVars_eq_aeval7]
    exact aeval_lift_substitution 𝓛 a ξ c
  rw [lift, directional_deriv_aeval, hWitness, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, directional_deriv_param, mul_zero, Finset.sum_const_zero,
      zero_add,
    directional_deriv_rename_inr, evalParamsVars_eq_aeval7]

theorem coord_deriv_extended_tangent {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (hWitness : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv l (coord2 𝓛 a ξ m)) * extendedTangentMatrix 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coord_embedding, sum_aeval_pderiv_X_mul, hWitness]
    rfl
  · rw [coord_complement 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, auxiliaryVar, sum_aeval_pderiv_X_mul, extendedTangentMatrix, Sum.elim_inr,
      Equiv.apply_symm_apply, auxiliaryTangent]

theorem eval_pderiv_rename_inr (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    evalParamsVars c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) =
        aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, evalParamsVars_eq_aeval7, aeval_rename]
  rfl

theorem extended_tangent_annihilates_equation (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (hWitness : IsCompatible4 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : ExtendedVars 𝓛 a ξ) : directionalDeriv2 c (trivialAbelianVariety 𝓛 a ξ) (extendedTangentMatrix 𝓛 a ξ v i)
        (jacobianMatrix 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [jacobianMatrix, directional_deriv_lift]
    simp only [coord_deriv_extended_tangent ξ hWitness.1]
    exact hWitness.2 i u.1 u.2
  · rw [jacobianMatrix, directional_deriv_sub2, directional_deriv_one, auxiliaryVar, rename_X, directional_deriv_var2]
    simp [extendedTangentMatrix, auxiliaryTangent]
  · rw [jacobianMatrix, directional_deriv_sub2, directional_deriv_lift, auxiliaryVar, rename_X, directional_deriv_var2]
    simp only [coord_deriv_extended_tangent ξ hWitness.1, eval_pderiv_rename_inr]
    simp [extendedTangentMatrix, auxiliaryTangent]

end ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformExplicitBoundsForm.PolynomialDirectionalCalculus
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def auxiliaryJacobian (c : 𝓛.γ → k) : Matrix (ExtendedVars 𝓛 a ξ) (ExtendedVars 𝓛 a ξ) k :=
  fun δ δ' => evalParamsVars c (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr (.inr ((finsetEnum 𝓛 a ξ).symm δ'))) (jacobianMatrix 𝓛 a ξ δ))

omit [Field k] in
theorem sum_pderiv_mul_indicator {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k)
    (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem directional_deriv_basis {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : directionalDeriv2 c x (fun l => if l = n then 1 else 0) P =
        evalParamsVars c x (pderiv (.inr n) P) := by
  simp [directionalDeriv2]

theorem aeval_pderiv_coord_complement (m : Fin d) (u : ComplementCoord 𝓛) :
    aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr ((finsetEnum 𝓛 a ξ).symm (.inl u))) (coord2 𝓛 a ξ m)) = if m =
        u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have hENeU : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ e_mem_map_univ 𝓛 j)
    rw [coord_embedding, pderiv_X, if_neg hENeU]
    simp [Pi.single_apply]
  · rw [coord_complement 𝓛 a ξ ⟨m, h⟩, auxiliaryVar]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq,
        Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem aeval_pderiv_coord_extra (m : Fin d) (ε : Unit ⊕ NonvanishingIndex a ξ) :
    aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr ((finsetEnum 𝓛 a ξ).symm (.inr ε))) (coord2 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coord_embedding, pderiv_X]
    simp [Pi.single_apply]
  · rw [coord_complement 𝓛 a ξ ⟨m, h⟩, auxiliaryVar]
    simp [pderiv_X, Pi.single_apply]

theorem eval_pderiv_lift (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : ExtendedVars 𝓛 a ξ) :
    evalParamsVars c (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr (.inr ((finsetEnum 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, evalParamsVars c a (pderiv (.inr m) P) *
        aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr ((finsetEnum 𝓛 a ξ).symm δ)) (coord2 𝓛 a ξ m)) := by
  classical
  rw [← directional_deriv_basis, directional_deriv_lift]
  simp only [sum_pderiv_mul_indicator]

theorem aux_jacobian_complement_block (c : 𝓛.γ → k) (u u' : ComplementCoord 𝓛) :
    auxiliaryJacobian (a := a) ξ c (.inl u) (.inl u') = evalParamsVars c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [auxiliaryJacobian, jacobianMatrix, eval_pderiv_lift]
  simp only [aeval_pderiv_coord_complement, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem aux_jacobian_upper_right_zero (c : 𝓛.γ → k) (u : ComplementCoord 𝓛) (ε : Unit ⊕ NonvanishingIndex a ξ) :
    auxiliaryJacobian (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [auxiliaryJacobian, jacobianMatrix, eval_pderiv_lift]
  simp [aeval_pderiv_coord_extra]

theorem aux_jacobian_extra_block (c : 𝓛.γ → k) (ε ε' : Unit ⊕ NonvanishingIndex a ξ) :
    auxiliaryJacobian (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [auxiliaryJacobian, jacobianMatrix, auxiliaryVar, rename_X, map_sub, pderiv_X, Pi.single_apply,
        Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [auxiliaryJacobian, jacobianMatrix, map_sub, map_sub, eval_pderiv_lift]
    simp only [aeval_pderiv_coord_extra, mul_zero, Finset.sum_const_zero, sub_zero, auxiliaryVar,
        rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem complement_jacobian_det_ne_zero (c : 𝓛.γ → k) (hS : isRegularAtPoint 𝓛 c a) :
    (Matrix.of fun u u' : ComplementCoord 𝓛 => evalParamsVars c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩)
      (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun hMulVecZero ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderiv_subst, aeval_subst, dif_neg u.2, mul_comm]

theorem auxiliary_jacobian_det_ne_zero (c : 𝓛.γ → k) (hS : isRegularAtPoint 𝓛 c a) :
    (auxiliaryJacobian (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (auxiliaryJacobian (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact aux_jacobian_upper_right_zero ξ c u ε
  have hLowerRightEqOne : (auxiliaryJacobian (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, aux_jacobian_extra_block, Matrix.one_apply]
  have hTopLeftBlock : (auxiliaryJacobian (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : ComplementCoord 𝓛 =>
      evalParamsVars c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact aux_jacobian_complement_block ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (auxiliaryJacobian (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂,
      hLowerRightEqOne, Matrix.det_one, mul_one,
    hTopLeftBlock]
  exact complement_jacobian_det_ne_zero c hS

theorem aeval_pderiv_subst_equation (c : 𝓛.γ → k) (i j : Fin (extendedVarsCard 𝓛 a ξ)) :
    aeval (trivialAbelianVariety 𝓛 a ξ) (pderiv (Sum.inr j : ExtendedIndex 𝓛 a ξ)
        (subst c (jacobianMatrix 𝓛 a ξ (finsetEnum 𝓛 a ξ i)))) =
      evalParamsVars c (trivialAbelianVariety 𝓛 a ξ) (pderiv (.inr (.inr j)) (jacobianMatrix 𝓛 a ξ (finsetEnum 𝓛 a ξ i))) := by
  classical
  rw [pderiv_subst, aeval_subst]

theorem extended_jacobian_eval_ne_zero (c : 𝓛.γ → k) (hS : isRegularAtPoint 𝓛 c a) :
    aeval (trivialAbelianVariety 𝓛 a ξ) (ArithmeticCore.V.FourPointHypotheses.jacobianDet9 fun j => subst c ((wittSubstFamily 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [ArithmeticCore.V.FourPointHypotheses.jacobianDet9, AlgHom.map_det]
  have hE : (aeval (trivialAbelianVariety 𝓛 a ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (subst c ((wittSubstFamily 𝓛 a ξ).ρ i))) =
      (auxiliaryJacobian (a := a) ξ c).submatrix (finsetEnum 𝓛 a ξ) (finsetEnum 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        auxiliaryJacobian,
      Equiv.symm_apply_apply]
    exact aeval_pderiv_subst_equation ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact auxiliary_jacobian_det_ne_zero ξ c hS

end ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.UniformSelection.HeightDescent

theorem coeffL1Norm_rename2 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (rename f P) = coeffNatAbsSum5 P := by
  classical
  unfold coeffNatAbsSum5
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem coeffL1Norm_sub_le {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P - Q) ≤
    coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  rw [sub_eq_add_neg]
  exact (coeff_l1_norm_add_le _ _).trans (by rw [coeff_l1_norm_neg])

theorem small_X4 {σ : Type} (n : σ) : Small2 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, coeff_l1_norm_monomial]
  norm_num

theorem small_var_sub_const {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) :
    Small2 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (coeffL1Norm_sub_le _ _).trans ?_⟩
  rw [X, C_apply, coeff_l1_norm_monomial, coeff_l1_norm_monomial]
  norm_num
  omega

theorem aeval_small_bounds {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, Small2 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ coeffNatAbsSum5 (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (aeval_monomial_bounds2 Φ hΦ m _).1.trans (hm m hm'))
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, coeffNatAbsSum5 (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (aeval_monomial_bounds2 Φ hΦ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : RationalPolynomialData (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem small_coord (l : Fin d) : Small2 2 1 (coord2 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coord_embedding]
    exact small_X4 _
  · rw [coord_complement 𝓛 a ξ ⟨l, h⟩, auxiliaryVar]
    exact small_var_sub_const _ (nat_abs_shift_le_one2 a l)

theorem small_lift_substitution (m : 𝓛.γ ⊕ Fin d) :
    Small2 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coord2 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ ExtendedIndex 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact small_X4 _
  · have h := small_coord 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans
        h.1, by rw [Sum.elim_inr, coeffL1Norm_rename2 Sum.inr_injective]; exact h.2⟩

theorem lift_degree_and_coeff_norm_le {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : Bounded2 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ coeffNatAbsSum5 (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  aeval_small_bounds _ (small_lift_substitution 𝓛 a ξ) hP

theorem bounded_rename_of_injective25 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ}
    (hP : Bounded2 b P) : Bounded2 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (coeffL1Norm_rename2 hf P).trans_le hP.2⟩

theorem bounded_jacobianMatrix {g e : ℕ} (hg : 𝓛.Size2 g) (hEndpoint3 : e ≤ g) (hξ : ∀ i, Bounded2 e (ξ i))
    (δ : ExtendedVars 𝓛 a ξ) :
    Bounded2 (2 * g + 1) (jacobianMatrix 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := lift_degree_and_coeff_norm_le 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [jacobianMatrix, auxiliaryVar, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (coeffL1Norm_sub_le _ _).trans ?_⟩
    rw [X, coeff_l1_norm_monomial, coeff_l1_norm_one]
    omega
  · have h := lift_degree_and_coeff_norm_le 𝓛 a ξ (bounded_rename_of_injective25 Sum.inr_injective (hξ z.1))
    rw [jacobianMatrix, auxiliaryVar, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        (h.1.trans (by omega))),
      (coeffL1Norm_sub_le _ _).trans ?_⟩
    rw [X, coeff_l1_norm_monomial]
    have := (h.2.trans (h2 e hEndpoint3))
    simp only [Int.natAbs_one]
    omega

theorem extended_system_size {g e : ℕ} (hg : 𝓛.Size2 g) (hEndpoint3 : e ≤ g) (hξ : ∀ i, Bounded2 e (ξ i)) :
    (wittSubstFamily 𝓛 a ξ).Size2 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [wittSubstFamily], by simp [wittSubstFamily]⟩,
    fun j => bounded_jacobianMatrix 𝓛 a ξ hg hEndpoint3 hξ (finsetEnum 𝓛 a ξ j)⟩

theorem extended_coord_eq_bounded_aeval {e : ℕ} (he : 0 < e) (hξ : ∀ i, Bounded2 e (ξ i)) (l : ExtendedIndex 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, Bounded2 e P ∧ trivialAbelianVariety 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [trivialAbelianVariety]⟩
    have := (small_X4 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [trivialAbelianVariety, Sum.elim_inr]
    rcases finsetEnum 𝓛 a ξ j with u | _ | z
    · have hs := small_var_sub_const u.1 (t := -shift a u.1) (by simpa using nat_abs_shift_le_one2 a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [auxiliaryValue]
    · exact ⟨1, ⟨by simp, by rw [← coeffNatAbsSum5, coeff_l1_norm_one]; exact Nat.one_le_two_pow⟩, by
          simp [auxiliaryValue]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension

end
