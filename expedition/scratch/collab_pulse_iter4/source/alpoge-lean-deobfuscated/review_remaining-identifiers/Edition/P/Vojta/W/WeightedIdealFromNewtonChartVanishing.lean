/- Reading edition
Combines nonvanishing of the chart transform with weighted ideal membership from
coefficient vanishing to establish a conditional Newton reduction result.
-/

import P.Vojta.W.WittChartConstructionAndDescentCriteria
import P.Vojta.C.ChartVanishingPolynomialConstruction
import P.Vojta.C.ChartWeightTailsAndHomogenization
import P.Vojta.W.WittChartRescalingByClearingPowers

section

namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

private lemma aeval_C_X_eq_C {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem witt_reduction_statement : WittReductionStatement := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : WittCoordinatePolynomial K (m + 1) ι →ₐ[K] ChartPolynomial (MvPolynomial (Fin n) K) n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => zeroCoordIdx5 m (e.symm i)) (q.coeff b') *
        (∏ i, X (zeroCoordIdx5 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b')) *
        ∏ v ∈ b'.support, X (succCoordIdx m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b')) * monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => zeroCoordIdx5 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert aeval_C_X_eq_C (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (zeroCoordIdx5 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [zeroCoordIdx5]
    have h3 :
        Φ (∏ v ∈ b'.support, X (succCoordIdx m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [succCoordIdx]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (homogenizedWittLift p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b) := by
    unfold homogenizedWittLift
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ hNonzero
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h hNonzero, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, coeff_zero_poly] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm

end ArithmeticCore.V.FourPointHypotheses

end

section

noncomputable section

namespace ArithmeticCore.V.FourPointHypotheses

open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open Fintype (card)

private lemma eval_witt_polynomial_rename {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    evalWittPolynomial p K x (rename f P) = evalWittPolynomial p K (x ∘ f) P := by
  simp only [evalWittPolynomial, coe_eval₂Hom, eval₂_rename]

private lemma aeval_constant_coeff_eq_witt_coeff_zero {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (evalWittPolynomial p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalWittPolynomial, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, evalWittPolynomial, coe_eval₂Hom, eval₂_X]

private lemma det_reindexed_jacobian_eq_rename {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (reindexPolynomials e ρ i)).det = rename e (jacobianDet9 ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (reindexPolynomials e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [reindexPolynomials, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, jacobianDet9, AlgHom.map_det]
  rfl

private lemma witt_variables_coeff_zero7 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (wittVariables p (fun _ : ι => m + 1) K a).coeff 0 = X (zeroCoordIdx5 m a) := by
  simp only [wittVariables, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

private lemma witt_variables_coeff_succ {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (wittVariables p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (succCoordIdx m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [wittVariables, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl

private lemma eval_chart_substitution_eq_weighted_sum {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → ChartPolynomial (MvPolynomial (Fin n) K) n M) (q : ChartPolynomial (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * chartVariableWeight p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : WittAuxiliary.WeightedDegreeAtMost (chartVariableWeight p) w q) :
    eval₂ (aeval x₀).toRingHom g (reducedCoeffs p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (rowPrimePowerWeight p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold reducedCoeffs
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hEvalEta : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * chartVariableWeight p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, hEvalEta]
  have hScaledProdEq : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * chartVariableWeight p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (chartVariableWeight p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have hWeightFactorEq : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (chartVariableWeight p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (chartVariableWeight p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [hScaledProdEq, ← hWeightFactorEq]
  ring

section Degree

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}

private lemma mem_weight_at_least_of_le2 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtLeast p dep K ω γ) :
    Q ∈ weightAtLeast p dep K ω γ' :=
  mem_weightAtLeast_iff.2 fun a ha => h.trans (mem_weightAtLeast_iff.1 hQ a ha)

private lemma one_mem_weight_at_least_zero : (1 : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω 0 := by
  classical
  refine mem_weightAtLeast_iff.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [← C_1, coeff_C]; simp [Ne.symm h])
  subst ha0
  simp [indexWeight]

private lemma prod_mem_weight_at_least {α : Type} (s : Finset α) (f : α → CoordPolynomial K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ weightAtLeast p dep K ω (γ i)) : ∏ i ∈ s, f i ∈ weightAtLeast p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one_mem_weight_at_least_zero : (1 : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weight_ge (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma X_pow_mem_weight_at_least (v : CoordIndex dep) (c : ℕ) :
    (X v ^ c : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω (c * (ω v.1.1 * coordWeight p v)) := by
  classical
  refine mem_weightAtLeast_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial, support_monomial] at ha
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

end Degree

private lemma chart_row_weight_eq_sum {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (rowPrimePowerWeight p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [rowPrimePowerWeight, hi']]
  simp [rowPrimePowerWeight]

private lemma eval_monomial_mem_weighted_witt_ideal {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : CoordinateFamily p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (b : Fin n × Fin M →₀ ℕ) (hb : ∀ i, L * p ^ M ≤ Finsupp.weight (rowPrimePowerWeight p i) b) :
    eval₂ f g (monomial b 1) ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ weightAtLeast p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hWeightIndexEq : ∀ (k : ν) (j : Fin M),
      coordWeight p (succCoordIdx M (k, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / p ^ M := by
    intro k j
    change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / p ^ (M + 1) = _
    rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']
  have key : ∀ i, (L : ℝ) ≤
      ∑ j : Fin M, (b (i, j) : ℝ) * ((p : ℝ) ^ ((j : ℕ) + 1) / p ^ M) := by
    intro i
    have h := hb i
    rw [chart_row_weight_eq_sum] at h
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, le_div_iff₀ (pow_pos hp M)]
    exact_mod_cast h
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)),
    Fintype.prod_sum_type]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨∏ k, ∏ j : Fin M, X (succCoordIdx M (k, j)) ^ b (e (.inr k), j), ?_, ?_⟩)
  · refine mem_weight_at_least_of_le2 ?_ (prod_mem_weight_at_least _ _ _ fun k _ => prod_mem_weight_at_least _ _ _ fun j _ =>
      X_pow_mem_weight_at_least (succCoordIdx M (k, j)) (b (e (.inr k), j)))
    calc ((card ν * L : ℕ) : ℝ) = ∑ _k : ν, (L : ℝ) := by simp [Finset.card_univ]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (key (e (.inr k))).trans (le_of_eq
          (Finset.sum_congr rfl fun j _ => by rw [hWeightIndexEq]; simp))
  · simp only [map_prod, map_pow, ev_X, hg]
    rfl

private lemma eval_mem_weighted_witt_ideal {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : CoordinateFamily p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (T : ChartPolynomial (MvPolynomial (Fin n) K) n M)
    (hT : ∀ b ∈ T.support, ∀ i, L * p ^ M ≤ Finsupp.weight (rowPrimePowerWeight p i) b) :
    eval₂ f g T ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ weightAtLeast p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  rw [T.as_sum, eval₂_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  rw [show monomial b (T.coeff b) = C (T.coeff b) * monomial b 1 by rw [C_mul_monomial, mul_one],
    eval₂_mul, eval₂_C]
  exact Ideal.mul_mem_left _ _ (eval_monomial_mem_weighted_witt_ideal e R f g hg L b (hT b hb))

theorem witt_specialization_statement_holds : WittSpecializationStatement := by
  intro p _ K σ ν _ _ _ _ _ _ ρ l y D w e η hη q _ hw hWeightSmall
  set U := wittVariables p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : CoordinateFamily p (Fin (card (σ ⊕ ν))) (WittCoordinatePolynomial K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (evalWittPolynomial p K x (Matrix.of fun i j => pderiv j (reindexPolynomials e ρ i)).det).coeff 0 =
      (evalWittPolynomial p K U (jacobianDet9 ρ)).coeff 0 := by
    rw [det_reindexed_jacobian_eq_rename, eval_witt_polynomial_rename, hxe]
  have hAevalCoeffZero : aeval (fun l => (x l).coeff 0) (reductionDet (p := p) (reindexPolynomials e ρ)) =
      (evalWittPolynomial p K x (Matrix.of fun i j => pderiv j (reindexPolynomials e ρ i)).det).coeff 0 :=
    aeval_constant_coeff_eq_witt_coeff_zero x _
  have hlift : (evalWittPolynomial p K U (jacobianDet9 ρ)).coeff 0 ^ (2 * w) * homogenizedWittLift p K e (2 ^ l) D q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (evalWittPolynomial p K x (reindexPolynomials e ρ v'.1)).coeff (v'.2 + 1))
        (reducedCoeffs p K D w (reductionDet (p := p) (reindexPolynomials e ρ)) η q) := by
    rw [eval_chart_substitution_eq_weighted_sum D w _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [hAevalCoeffZero]; exact hη _ x v) hw, hAevalCoeffZero, hΔ]
    refine congrArg (_ * ·) ?_
    unfold homogenizedWittLift
    refine Finset.sum_congr rfl fun b _ => ?_
    have hAevalReindex : (aeval fun i => (X (zeroCoordIdx5 (2 ^ l) (e.symm i)) : WittCoordinatePolynomial K (2 ^ l + 1) (σ ⊕ ν))) =
        rename fun i => zeroCoordIdx5 (2 ^ l) (e.symm i) := algHom_ext fun i => by simp
    simp only [hx, hU, witt_variables_coeff_zero7, witt_variables_coeff_succ, hAevalReindex]
  unfold MemJacobianSaturatedWittIdeal
  refine ⟨2 * w, ?_⟩
  rw [hlift]
  refine eval_mem_weighted_witt_ideal e (fun i => evalWittPolynomial p K U (ρ i)) _ _ (fun k j => ?_) (l - y - 4) _
    fun b hb i => ?_
  · simp only [hx]
    rw [show reindexPolynomials e ρ (e (.inr k)) = rename e (ρ k) by simp [reindexPolynomials],
      eval_witt_polynomial_rename, hxe]
  · have hNoSmallWeight : ¬ ∃ i, Finsupp.weight (rowPrimePowerWeight p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
      fun h => (mem_support_iff.1 hb) (hWeightSmall b h)
    simp only [not_exists, not_lt] at hNoSmallWeight
    rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (hNoSmallWeight i)

end ArithmeticCore.V.FourPointHypotheses

end

end

section

namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.Approximation3
open Fintype (card)

theorem auxiliary_counting_reduction : auxiliaryCountingReduction := by
  intro hU hSlotAdd hNonzero hWeightSmall hForms hch hCount hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (reindexPolynomials e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold reindexPolynomials
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, hEtaAux, hEtaSpec⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (reindexPolynomials e ρ) hf
  obtain ⟨q, hq2, hc, ht, hw, hQAux, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 hCount η hEtaAux hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨homogenizedWittLift p K e (2 ^ l) (l + 10 * g + 10) q, hNonzero p K _ _ e _ _ q ht' hq2,
    hSlotAdd p K _ _ e _ _ q hc ht', hWeightSmall p K σ ν ρ l y _ _ e η hEtaSpec q ht' hw hk, ?_⟩
  exact hForms p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw hQAux

end ArithmeticCore.V.FourPointHypotheses

end

section

namespace ArithmeticCore.V.FourPointHypotheses

theorem newton_reduction_of_chart_inputs : NewtonReduction :=
  auxiliary_counting_reduction positive_char_specialization2 positive_char_polynomial_statement witt_reduction_statement
    witt_specialization_statement_holds witt_specialization_estimate

end ArithmeticCore.V.FourPointHypotheses

end
