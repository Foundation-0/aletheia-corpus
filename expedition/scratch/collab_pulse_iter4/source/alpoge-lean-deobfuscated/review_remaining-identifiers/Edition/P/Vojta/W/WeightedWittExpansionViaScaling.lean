/- Reading edition
Combines Witt polynomial evaluation identities and perturbation weight estimates to
control the degrees of monomials in a fixed weight component.
-/

import P.Vojta.M.MixedWittDegreeAndPerturbationIdeals

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar
    ArithmeticCore.UniformSelection.Approximation3 ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)
open ArithmeticCore.V.FourPointHypotheses.WittPerturbationFiltrations

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem mem_filtration_iff_rational_pair_above {κ S : Type} [CommRing S] {t : ℕ} {P : CoordPolynomial S fun _ : κ => m + 1} :
    P ∈ perturbationWeightIdeal p m κ S t ↔ RationalPairAbove p m t P :=
  Iff.rfl

omit [Fact p.Prime] in
private theorem scale_rename_inl {μ ν Ω : Type} [Field Ω] (q : CoordPolynomial Ω fun _ : μ => m + 1) :
    rightWeightGrading p m μ ν Ω (rename (inlWittCoord (m := m) (ν := ν)) q) =
      Polynomial.C (rename (inlWittCoord (m := m) (ν := ν)) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [rightWeightGrading]
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q v hq =>
    rw [map_mul, map_mul, hq, rename_X, map_mul]
    congr 1
    rw [rightWeightGrading, aeval_X]
    simp [inlWittCoord]

private theorem map_scaled_witt_variables_inr {μ ν Ω : Type} [Field Ω] (k : ν) :
    WittVector.map (rightWeightGrading p m μ ν Ω).toRingHom
        (AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) =
      WittVector.teichmuller p Polynomial.X *
        WittVector.map Polynomial.C
          (AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) := by
  ext n
  rw [WittAuxiliary.teichmuller_mul_coeff2, WittVector.map_coeff, WittVector.map_coeff]
  simp only [AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rightWeightGrading]
    erw [aeval_X]
    rfl
  · simp

private theorem witt_map_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    (WittVector.map (p := p) g).comp (WittVector.map f) = WittVector.map (g.comp f) := by
  ext w n
  simp [WittVector.map_coeff]

private theorem map_eval_witt_polynomial {K ι A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (φ : A →+* B) (hφ : φ.comp (algebraMap K A) = algebraMap K B) (z : CoordinateFamily p ι A)
    (f : MvPolynomial ι (WittVector p K)) :
    WittVector.map φ (evalWittPolynomial p K z f) = evalWittPolynomial p K (fun l => WittVector.map φ (z l)) f := by
  simp only [evalWittPolynomial, coe_eval₂Hom]
  rw [eval₂_comp_left, witt_map_comp, hφ]
  rfl

omit [Fact p.Prime] in
private theorem scale_monomial_eq_monomial {μ ν Ω : Type} [Field Ω] (b : WittMultiIndex fun _ : μ ⊕ ν => m + 1)
    (c : Ω) :
    rightWeightGrading p m μ ν Ω (monomial b c) = Polynomial.monomial (rightWeight4 p m b) (monomial b c) := by
  classical
  rw [rightWeightGrading, aeval_monomial, monomial_eq, rightWeight4, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem coeff_coeff_scale_eq_ite_variable_degree {μ ν Ω : Type} [Field Ω] (P : CoordPolynomial Ω fun _ : μ ⊕ ν => m + 1)
    (k : ℕ)
    (a : WittMultiIndex fun _ : μ ⊕ ν => m + 1) :
    ((rightWeightGrading p m μ ν Ω P).coeff k).coeff a = if rightWeight4 p m a = k then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [scale_monomial_eq_monomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : rightWeight4 p m b = k <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem eval_witt_coeff_linear_perturbation {K μ ν ι Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype ν]
    (f : MvPolynomial ι (WittVector p K)) (x₀ : CoordinateFamily p ι (CoordPolynomial Ω fun _ : μ => m + 1)) (c' : ι → ν → Ω)
    (t j : ℕ) (hj : j ≤ m) (hx₀ : ∀ r ≤ m, RationalPairAbove p m t ((evalWittPolynomial p K x₀ f).coeff r)) :
    (evalWittPolynomial p K (fun l => WittVector.map (rename (inlWittCoord (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
        wittVariables p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)) f).coeff j ∈
      mixedWeightIdeal p m μ ν Ω t (p ^ j) := by
  classical
  set R := CoordPolynomial Ω fun _ : μ ⊕ ν => m + 1
  set renameHom : (CoordPolynomial Ω fun _ : μ => m + 1) →ₐ[Ω] R := rename (inlWittCoord (m := m) (ν := ν))
  set x₁ : CoordinateFamily p ι R := fun l => WittVector.map renameHom.toRingHom (x₀ l) with hx₁
  set y : CoordinateFamily p ι R := fun l => ∑ k : ν, WittVector.teichmuller p (C (c' l k)) *
    wittVariables p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k) with hy
  have hCompAlgebraMap : (rightWeightGrading p m μ ν Ω).toRingHom.comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    refine RingHom.ext fun a => ?_
    change rightWeightGrading p m μ ν Ω (algebraMap K R a) = _
    rw [IsScalarTower.algebraMap_apply K Ω R, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  have hCK : (Polynomial.C : R →+* Polynomial R).comp (algebraMap K R) =
      algebraMap K (Polynomial R) := by
    ext a
    simp [Polynomial.algebraMap_apply]
  have hRK : renameHom.toRingHom.comp (algebraMap K (CoordPolynomial Ω fun _ : μ => m + 1)) = algebraMap K R := by
    ext a
    simp [renameHom, IsScalarTower.algebraMap_apply K Ω R]
  have hMapSumEq : (fun l => WittVector.map (rightWeightGrading p m μ ν Ω).toRingHom (x₁ l + y l)) =
      (fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l) := by
    funext l
    rw [map_add, Pi.add_apply]
    congr 1
    · refine WittVector.ext fun n => ?_
      simp only [x₁, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact scale_rename_inl _
    · simp only [y, map_sum, map_mul, WittVector.map_teichmuller, map_scaled_witt_variables_inr,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : (rightWeightGrading p m μ ν Ω).toRingHom (C (c' l k)) = Polynomial.C (C (c' l k)) := by
        simp [rightWeightGrading, Polynomial.algebraMap_apply]
      rw [hc, mul_left_comm]
  set A : WittVector p (Polynomial R) :=
    eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      (fun l => WittVector.map Polynomial.C (x₁ l)) f
  set B : WittVector p (Polynomial R) :=
    WittVector.map (rightWeightGrading p m μ ν Ω).toRingHom (evalWittPolynomial p K (x₁ + y) f)
  have hB : B = eval₂ (WittVector.map (algebraMap K (Polynomial R)))
      ((fun l => WittVector.map Polynomial.C (x₁ l)) +
        fun l => WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (y l)) f := by
    simp only [B]
    rw [map_eval_witt_polynomial _ hCompAlgebraMap, ← hMapSumEq]
    rfl
  have hdiff : B - A ∈ Ideal.span {WittVector.teichmuller p (Polynomial.X : Polynomial R)} := by
    rw [hB]
    exact eval_add_sub_eval_mem_ideal _ _ _ _
      (fun l => Ideal.mem_span_singleton'.2 ⟨_, mul_comm _ _⟩) f
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 hdiff
  have hA : A = WittVector.map Polynomial.C
      (WittVector.map renameHom.toRingHom (evalWittPolynomial p K x₀ f)) := by
    rw [map_eval_witt_polynomial _ hRK, map_eval_witt_polynomial _ hCK]
    rfl
  set I := Ideal.map (Polynomial.C : R →+* Polynomial R) (perturbationWeightIdeal p m (μ ⊕ ν) Ω t)
  have hCoeffZero : ∀ r ≤ j, (WittVector.map (Ideal.Quotient.mk I) A).coeff r = 0 := by
    intro r hr
    rw [hA, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (mem_filtration_iff_rational_pair_above.2 (perturbationWeight_ge_rename_inl (hx₀ r (hr.trans hj))))
  have hCoeffQuotEq : Ideal.Quotient.mk I (B.coeff j) =
      Ideal.Quotient.mk I (Polynomial.X ^ p ^ j * g.coeff j) := by
    have hBA : B = A + WittVector.teichmuller p Polynomial.X * g := by
      rw [mul_comm, hg]; ring
    rw [← WittVector.map_coeff, hBA, map_add, coeff_add_of_coeff_eq_zero_le _ _ _ hCoeffZero,
      WittVector.map_coeff, WittAuxiliary.teichmuller_mul_coeff2]
  have hmem : B.coeff j - Polynomial.X ^ p ^ j * g.coeff j ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hCoeffQuotEq, sub_self]
  have hCoeffEq : B.coeff j = rightWeightGrading p m μ ν Ω ((evalWittPolynomial p K (x₁ + y) f).coeff j) := by
    simp only [B, WittVector.map_coeff]
    rfl
  rw [mem_mixedWeightIdeal_iff]
  intro a ha
  rcases le_or_gt (p ^ j) (rightWeight4 p m a) with hle | hlt
  · exact Or.inl hle
  right
  have hc := coeff_coeff_scale_eq_ite_variable_degree (p := p) ((evalWittPolynomial p K (x₁ + y) f).coeff j) (rightWeight4 p m a) a
  simp only [ite_true] at hc
  have hk : (rightWeightGrading p m μ ν Ω ((evalWittPolynomial p K (x₁ + y) f).coeff j)).coeff (rightWeight4 p m a) =
      (B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (rightWeight4 p m a) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', hCoeffEq]
    simp [not_le.2 hlt]
  have hab : RationalPairAbove p m t ((B.coeff j - Polynomial.X ^ p ^ j * g.coeff j).coeff (rightWeight4 p m a)) :=
    mem_filtration_iff_rational_pair_above.1 (Ideal.mem_map_C_iff.1 hmem _)
  refine hab a ?_
  rw [mem_support_iff, ← hk, hc]
  exact mem_support_iff.1 ha

private theorem aeval_mapped_constant_coeff_eq_witt_zero {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : CoordinateFamily p ι Ω) (P : MvPolynomial ι (WittVector p K)) :
    aeval (fun l => (x l).coeff 0)
        ((P.map (WittVector.map (algebraMap K Ω))).map WittVector.constantCoeff) =
      (evalWittPolynomial p K x P).coeff 0 := by
  rw [aeval_def, eval₂_map, eval₂_map, ← WittVector.constantCoeff_apply, evalWittPolynomial, coe_eval₂Hom,
    eval₂_comp_left, Algebra.algebraMap_self, RingHom.id_comp]
  rfl

private theorem is_regular_system_at_of_jacobian_ne_zero {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype σ]
    [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) Ω) (h0 : ∀ i, (evalWittPolynomial p K x (ρ i)).coeff 0 = 0)
    (hIndexJ : (evalWittPolynomial p K x (jacobianDet9 ρ)).coeff 0 ≠ 0) :
    IsRegularSystemAt (Finset.univ.map Function.Embedding.inl)
      (fun i => (extendedRelations3 (Ω := Ω) ρ i).map WittVector.constantCoeff) fun l => (x l).coeff 0 := by
  refine ⟨fun i hi => ?_, fun v hWitness hsum => ?_⟩
  · cases i with
    | inl s => exact absurd (by simp) hi
    | inr i => simpa [extendedRelations3, aeval_mapped_constant_coeff_eq_witt_zero] using h0 i
  · let φ : MvPolynomial (σ ⊕ ν) (WittVector p K) →+* Ω :=
      WittVector.constantCoeff.comp (evalWittPolynomial p K x)
    let N : Matrix ν ν Ω := Matrix.of fun i j => φ (pderiv (.inr j) (ρ i))
    have hDetNeZero : N.det ≠ 0 := by
      have h1 : φ (jacobianDet9 ρ) = N.det := by
        rw [jacobianDet9, RingHom.map_det]
        rfl
      rw [← h1]
      simpa [φ, WittVector.constantCoeff_apply] using hIndexJ
    have hN : N.mulVec (fun j => v (.inr j)) = 0 := by
      funext i
      have h := hsum (.inr i) (by simp)
      simp only [extendedRelations3, Sum.elim_inr, pderiv_map, Fintype.sum_sum_type,
        aeval_mapped_constant_coeff_eq_witt_zero] at h
      have hl : ∀ s, v (.inl s) = 0 := fun s => hWitness _ (by simp)
      simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, N, φ, RingHom.coe_comp,
        Function.comp_apply, WittVector.constantCoeff_apply, Pi.zero_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hDetNeZero hN
    funext l
    cases l with
    | inl s => exact hWitness _ (by simp)
    | inr j => exact congrFun hz j

private theorem one_le_witt_level_weight {μ ν : Type} (v : CoordIndex fun _ : μ ⊕ ν => m + 1) :
    1 ≤ wittLevelWeight p m v.1.2 := by
  have h2 : v.1.2 < m + 1 := v.2
  have hp := (Fact.out : p.Prime).pos
  unfold wittLevelWeight
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_pos hp _).ne' (by omega))

private theorem one_le_weight_of_ne_zero2 {μ ν : Type} {b : WittMultiIndex fun _ : μ ⊕ ν => m + 1}
    (hb : b ≠ 0) :
    1 ≤ Finsupp.weight (fun v : CoordIndex fun _ : μ ⊕ ν => m + 1 => wittLevelWeight p m v.1.2) b := by
  obtain ⟨v, hWitness⟩ := Finsupp.ne_iff.mp hb
  have hbvNeZero : b v ≠ 0 := by simpa using hWitness
  have hv' : v ∈ b.support := Finsupp.mem_support_iff.mpr hbvNeZero
  rw [Finsupp.weight_apply, Finsupp.sum]
  calc 1 ≤ b v • wittLevelWeight p m v.1.2 := by
        simp only [smul_eq_mul]
        exact Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero hbvNeZero (Nat.pos_iff_ne_zero.mp (one_le_witt_level_weight v)))
    _ ≤ ∑ x ∈ b.support, b x • wittLevelWeight p m x.1.2 :=
        Finset.single_le_sum (f := fun x => b x • wittLevelWeight p m x.1.2)
          (fun _ _ => Nat.zero_le _) hv'

private theorem le_variable_degree_of_mul_mem_filtration {μ ν Ω : Type} [Field Ω] {w d E : ℕ}
    (F u : CoordPolynomial Ω fun _ : μ ⊕ ν => m + 1) (hF : RationalPairAbove p m w F) (hu : constantCoeff u ≠ 0)
    (h : u ^ E * F ∈ mixedWeightIdeal p m μ ν Ω (w + 1) d) :
    ∀ a ∈ (coordinateSubmodule p m w F).support, d ≤ rightWeight4 p m a := by
  classical
  intro a ha
  set wt : WittMultiIndex (fun _ : μ ⊕ ν => m + 1) →+ ℕ :=
    Finsupp.weight (fun v : CoordIndex fun _ : μ ⊕ ν => m + 1 => wittLevelWeight p m v.1.2) with hwt
  have hmem : ∀ b ∈ (u ^ E * F).support, d ≤ rightWeight4 p m b ∨ w + 1 ≤ perturbationIndexWeight2 p m b := h
  have hpa := mem_support_iff.mp ha
  rw [coordinateSubmodule, coeff_weightedHomogeneousComponent] at hpa
  have hwa :
      (Finsupp.weight fun v : CoordIndex fun _ : μ ⊕ ν => m + 1 => wittLevelWeight p m v.1.2) a = w := by
    by_contra hc
    exact hpa (ite_eq_right hc)
  rw [ite_eq_left hwa] at hpa
  have hcoeff : (u ^ E * F).coeff a = constantCoeff u ^ E * F.coeff a := by
    rw [coeff_mul, Finset.sum_eq_single (0, a)]
    · change (u ^ E).coeff 0 * F.coeff a = _
      rw [← map_pow]
      rfl
    · rintro ⟨b, c⟩ hbc hNonzero
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbc
      simp only at hbc
      by_cases hc : F.coeff c = 0
      · simp [hc]
      · exfalso
        have hb : b ≠ 0 := by
          rintro rfl
          rw [zero_add] at hbc
          exact hNonzero (by rw [hbc])
        have h1 : 1 ≤ wt b := one_le_weight_of_ne_zero2 (p := p) hb
        have h2 : w ≤ wt c := hF c (mem_support_iff.mpr hc)
        have h3 : wt a = wt b + wt c := by rw [← hbc, map_add]
        have h4 : wt a = w := hwa
        omega
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add a)) h0
  have hNonzero : (u ^ E * F).coeff a ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (pow_ne_zero _ hu) hpa
  rcases hmem a (mem_support_iff.mpr hNonzero) with h1 | h1
  · exact h1
  · exfalso
    have h4 : perturbationIndexWeight2 p m a = w := hwa
    omega

private theorem eval_map_eq_eval_witt_polynomial {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω] (x : CoordinateFamily p ι Ω)
    (P : MvPolynomial ι (WittVector p K)) :
    eval x (P.map (WittVector.map (algebraMap K Ω))) = evalWittPolynomial p K x P := by
  rw [MvPolynomial.eval_map]
  rfl

private theorem eval_two_map_C_eq_eval_witt_polynomial {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (y : CoordinateFamily p ι (CoordPolynomial Ω fun _ : κ => m + 1)) (P : MvPolynomial ι (WittVector p K)) :
    eval₂ (WittVector.map C) y (P.map (WittVector.map (algebraMap K Ω))) = evalWittPolynomial p K y P := by
  rw [MvPolynomial.eval₂_map, witt_map_comp]
  change _ = eval₂ (WittVector.map (algebraMap K _)) y P
  rw [IsScalarTower.algebraMap_eq K Ω (CoordPolynomial Ω fun _ : κ => m + 1), MvPolynomial.algebraMap_eq]

theorem normal_degree_bound_of_witt_approximation : NormalDegreeFromWittApproximation := by
  intro hPairNondeg hProb hConditions p _ m θ K Ω σ ν μ _ _ _ _ _ _ _ _ _ _ ρ Q x v c w hV hExpandEq hInvSize hWittDegree hAStep I hI
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have h0 : ∀ i, (evalWittPolynomial p K x (ρ i)).coeff 0 = 0 := fun i =>
    (hExpandEq i 0 (Nat.succ_pos m)).trans (WittVector.zero_coeff _ _ _)
  obtain ⟨x₀, hBaseMem, hBaseProp⟩ := hConditions p m (w + 1) Ω (σ ⊕ ν) μ (Finset.univ.map Function.Embedding.inl)
    (extendedRelations3 (Ω := Ω) ρ) x v (by
      rintro (s | i) hi
      · exact absurd (by simp) hi
      · simp only [extendedRelations3, Sum.elim_inr, eval_map_eq_eval_witt_polynomial]
        exact hExpandEq i)
    (is_regular_system_at_of_jacobian_ne_zero ρ x h0 hInvSize) (by
      rintro (s | i) hi k
      · exact absurd (by simp) hi
      · simp only [extendedRelations3, Sum.elim_inr, MvPolynomial.pderiv_map, eval_map_eq_eval_witt_polynomial]
        exact hWittDegree i k)
  have hCoeffBound : ∀ i, ∀ r ≤ m, RationalPairAbove p m (w + 1) ((evalWittPolynomial p K x₀ (ρ i)).coeff r) := by
    intro i r hr
    have := hBaseProp (.inr i) (by simp) r hr
    simp only [extendedRelations3, Sum.elim_inr, eval_two_map_C_eq_eval_witt_polynomial] at this
    exact this
  let J₁ : σ ⊕ ν → μ ⊕ ν → Ω := fun l => Sum.elim 0 fun k => if l = .inr k then c k else 0
  have hNondegZero := (hPairNondeg p m Ω (σ ⊕ ν) (μ ⊕ ν) 0 J₁).1
  have hSplitEq := isWeightedPerturbation_add_zero_base hPairNondeg x (fun l => Sum.elim (v l) (0 : ν → Ω)) J₁ _ _
    (isWeightedPerturbation_rename_inl (ν := ν) x v x₀ hBaseMem) hNondegZero
  let x'' : CoordinateFamily p (σ ⊕ ν) (CoordPolynomial Ω fun _ : μ ⊕ ν => m + 1) := fun l =>
    WittVector.map (rename (inlWittCoord (m := m) (ν := ν))).toRingHom (x₀ l) +
      ∑ k : ν, WittVector.teichmuller p (C (if l = .inr k then c k else 0)) *
        wittVariables p (fun _ : μ ⊕ ν => m + 1) Ω (.inr k)
  have hx'' : ((fun l => WittVector.map (rename (inlWittCoord (m := m) (ν := ν))).toRingHom (x₀ l)) +
      fun l => WittVector.map C ((0 : CoordinateFamily p (σ ⊕ ν) Ω) l) +
        ∑ k, WittVector.teichmuller p (C (J₁ l k)) *
        wittVariables p (fun _ : μ ⊕ ν => m + 1) Ω k) = x'' := by
    funext l
    simp [x'', J₁, Fintype.sum_sum_type]
  have hIndexJ : ((fun l => Sum.elim (v l) (0 : ν → Ω)) + J₁) =
      fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0 := by
    funext l k
    rcases k with a | k <;> simp [J₁]
  rw [hx'', hIndexJ] at hSplitEq
  obtain ⟨hProbLeft, hProbRight⟩ := hProb p m K Ω (σ ⊕ ν) (μ ⊕ ν) Q x _ x'' w hAStep hSplitEq
  rw [← hProbRight] at hI
  obtain ⟨E, hE⟩ := hV
  have hEvalMem := Ideal.mem_map_of_mem (ev K (fun _ : σ ⊕ ν => m + 1) x'') hE
  rw [Ideal.map_span] at hEvalMem
  have hsub : Ideal.span (⇑(ev K (fun _ : σ ⊕ ν => m + 1) x'') ''
      (⇑(ev K (fun _ : ν => m + 1)
          fun i => evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
        {P | P ∈ weightAtLeast p (fun _ : ν => m + 1) K 1 θ})) ≤ mixedWeightIdeal p m μ ν Ω (w + 1) (θ * p ^ m) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    have hcomp : ev K (fun _ : σ ⊕ ν => m + 1) x''
        (ev K (fun _ : ν => m + 1)
          (fun i => evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P) =
        aeval (fun u : CoordIndex fun _ : ν => m + 1 => (evalWittPolynomial p K x'' (ρ u.1.1)).coeff u.1.2) P := by
      have hEvEq : ev K (fun _ : ν => m + 1)
          (fun i => evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) P = aeval (fun u :
            CoordIndex fun _ : ν => m + 1 =>
              (evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ u.1.1)).coeff u.1.2) P := rfl
      rw [hEvEq, MvPolynomial.comp_aeval_apply]
      refine congrArg (fun g => aeval g P) (funext fun u => ?_)
      exact ev_coeff_evalWittPolynomial_wittVariables2 x'' (ρ u.1.1) (Nat.lt_succ_iff.mp u.2)
    rw [hcomp]
    exact aeval_mem_mixedWeightIdeal_of_weightAtLeast _ (fun u => eval_witt_coeff_linear_perturbation (ρ u.1.1) x₀ _ (w + 1) u.1.2
      (Nat.lt_succ_iff.mp u.2) (hCoeffBound u.1.1)) hP
  have hmem := hsub hEvalMem
  rw [map_mul, map_pow, ev_coeff_evalWittPolynomial_wittVariables2 x'' (jacobianDet9 ρ) (Nat.zero_le m)] at hmem
  have hu : constantCoeff ((evalWittPolynomial p K x'' (jacobianDet9 ρ)).coeff 0) ≠ 0 := by
    rw [constantCoeff_evalWittPolynomial_coeff_zero x _ x'' hSplitEq]
    exact hInvSize
  have := le_variable_degree_of_mul_mem_filtration _ _ hProbLeft hu hmem I hI
  rwa [rightWeight_eq_sum_slotDegree] at this

end ArithmeticCore.V.FourPointHypotheses
