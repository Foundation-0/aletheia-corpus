/- Reading edition
Computes the reduced Jacobian of a linear Witt chart and controls filtered evaluations by
separating nested monomials according to their weights.
-/

import P.Arithmetic.W.WittSubstitutionFiltrationLemmas
import P.Vojta.A.AdaptedBasisWittCoefficientFormula

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)

def wittChartLinearForm {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  if i = ⟨0, hn⟩ then X i
  else C (a ⟨0, hn⟩ : WittVector p K) * X i - C (a i : WittVector p K) * X ⟨0, hn⟩

private lemma witt_chart_jacobian_det {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) :
    (Matrix.of fun i j => pderiv j (wittChartLinearForm (p := p) (K := K) hn a i)).det =
      C (a ⟨0, hn⟩ : WittVector p K) ^ (n - 1) := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  have hM : ∀ i j, (Matrix.of fun i j => pderiv j (wittChartLinearForm (p := p) (K := K) hn a i)) i j =
      if i = z then (if j = z then 1 else 0) else
        C (a z : WittVector p K) * (if j = i then 1 else 0) -
          C (a i : WittVector p K) * (if j = z then 1 else 0) := by
    intro i j
    simp only [Matrix.of_apply, wittChartLinearForm, ← hz]
    split_ifs <;> simp_all [pderiv_X, eq_comm]
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_congr rfl fun i _ => hM i i]
    have : ∀ i : Fin n, (if i = z then
        (if i = z then (1 : MvPolynomial (Fin n) (WittVector p K)) else 0)
        else C (a z : WittVector p K) * (if i = i then 1 else 0) -
          C (a i : WittVector p K) * (if i = z then 1 else 0)) =
        if i = z then 1 else C (a z : WittVector p K) := by
      intro i; split_ifs <;> simp_all
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_ne' Finset.univ z, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    rw [hM]
    have hj : j ≠ z := by
      intro h; subst h; exact absurd hij (Nat.not_lt_zero _)
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [hj, hji]

theorem witt_chart_reduced_jacobian_det {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) :
    reductionDet (p := p) (wittChartLinearForm (K := K) hn a) = C ((a ⟨0, hn⟩ : K) ^ (n - 1)) := by
  unfold reductionDet
  rw [witt_chart_jacobian_det, map_pow, map_C]
  simp

section WeightedDegree4
variable {σ R : Type} [CommRing R] (w : σ → ℕ)

private def weightLowerBoundSubgroup (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, -x ≤ (Finsupp.weight w b : ℤ)}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := fun b hb => by simp at hb
  neg_mem' := fun {P} hP b hb => hP b (by rwa [support_neg] at hb)

private def lowerWeightFiltration2 : Filtration2 (MvPolynomial σ R) where
  F := weightLowerBoundSubgroup w
  one := by
    intro b hb
    rw [← C_1, C_apply] at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    have h1 := hP c hc
    have h2 := hQ d hd
    rw [map_add, Nat.cast_add]
    linarith

private lemma lower_weight_filtration_mono : Monotone (lowerWeightFiltration2 (R := R) w).F := fun x y hxy P hP b hb =>
  le_trans (by linarith) (hP b hb)

private lemma eq_zero_of_disjoint_weight_bounds {N : ℤ} {P : MvPolynomial σ R} (h1 : P ∈ WittPowerSubstitution.admissible2 w N)
    (h2 : P ∈ weightLowerBoundSubgroup w (-(N + 1))) : P = 0 := by
  by_contra hP
  obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hP)
  have a1 := h1 b hb
  have a2 := h2 b hb
  linarith

end WeightedDegree4

private lemma finsupp_prod_pow_mem_filtration2 {A α : Type} [CommRing A] (Ψ : Filtration2 A) (f : α → A) (ω : α → ℤ)
    (hf : ∀ i, f i ∈ Ψ.F (ω i)) (c : α →₀ ℕ) :
    (c.prod fun i e => f i ^ e) ∈ Ψ.F (c.sum fun i e => (e : ℤ) * ω i) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction c.support using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (WittPowerSubstitution.pow_mem_filtration2 Ψ (hf i) (c i)) ih

private lemma eval_nested_monomial_mem_filtration {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : Filtration2 A) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (b : Fin n × Fin m →₀ ℕ) (c : Fin n →₀ ℕ) (k : K) :
    eval₂ (aeval u).toRingHom g (monomial b (monomial c k)) ∈
      Ψ.F ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) := by
  rw [eval₂_monomial]
  refine Ψ.mul ?_ (finsupp_prod_pow_mem_filtration2 Ψ g ω hg b)
  change aeval u (monomial c k) ∈ _
  rw [aeval_monomial]
  simpa using Ψ.mul (hK k) (finsupp_prod_pow_mem_filtration2 Ψ u (fun _ => s) hu c)

private def filterNestedMonomials {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : ChartPolynomial (MvPolynomial (Fin n) K) n m) : ChartPolynomial (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ R.support, monomial b (∑ c ∈ (R.coeff b).support with keep b c,
    monomial c ((R.coeff b).coeff c))

private lemma eq_filter_add_complement {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : ChartPolynomial (MvPolynomial (Fin n) K) n m) :
    R = filterNestedMonomials keep R + filterNestedMonomials (fun b c => ¬ keep b c) R := by
  unfold filterNestedMonomials
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [R.as_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_add, Finset.sum_filter_add_sum_filter_not, ← (R.coeff b).as_sum]

private lemma eval_filtered_terms_mem_filtration {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : Filtration2 A) (hΨ : Monotone Ψ.F) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : ChartPolynomial (MvPolynomial (Fin n) K) n m) (X : ℤ)
    (hX : ∀ b ∈ R.support, ∀ c ∈ (R.coeff b).support, keep b c →
      ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) ≤ X) :
    eval₂ (aeval u).toRingHom g (filterNestedMonomials keep R) ∈ Ψ.F X := by
  unfold filterNestedMonomials
  rw [eval₂_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [map_sum, eval₂_sum]
  refine AddSubgroup.sum_mem _ fun c hc => ?_
  obtain ⟨hc, hk⟩ := Finset.mem_filter.1 hc
  exact hΨ (hX b hb c hc hk) (eval_nested_monomial_mem_filtration Ψ hK u g s ω hu hg b c _)

private lemma witt_nat_cast_degree_bound {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (Ψ : Filtration2 A)
    (hΨ : Monotone Ψ.F) (m k : ℕ) : HasSlopedWittDegreeBound p Ψ 0 0 m (k : WittVector p A) := by
  induction k with
  | zero => simpa using (HasSlopedWittDegreeBound.topPath : HasSlopedWittDegreeBound p Ψ 0 0 m (0 : WittVector p A))
  | succ k ih =>
    rw [Nat.cast_succ]
    refine ih.add hΨ fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using Ψ.one
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
      exact zero_mem _

private lemma witt_chart_eval_degree_bound {p : ℕ} [Fact p.Prime] {K A : Type} [Field K] [CommRing A]
    [CharP A p] [Algebra K A] (Ψ : Filtration2 A) (hΨ : Monotone Ψ.F) {n m : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (γ : ℤ) (y : Fin n → WittVector p A) (hy : ∀ i, HasSlopedWittDegreeBound p Ψ 0 γ m (y i))
    (i : Fin n) : HasSlopedWittDegreeBound p Ψ 0 γ m (evalWittPolynomial p K y (wittChartLinearForm hn a i)) := by
  unfold wittChartLinearForm
  split_ifs
  · simpa [evalWittPolynomial] using hy i
  · have h1 := (witt_nat_cast_degree_bound Ψ hΨ m (a ⟨0, hn⟩)).mul hΨ (hy i)
    have h2 := (witt_nat_cast_degree_bound Ψ hΨ m (a i)).mul hΨ (hy ⟨0, hn⟩)
    rw [zero_add] at h1 h2
    simpa [evalWittPolynomial, sub_eq_add_neg] using h1.add hΨ (h2.neg2 hΨ)

private lemma wittVariables_coeff3 {p : ℕ} {K ι : Type} [CommRing K] (m : ℕ) (l : ι) {j : ℕ}
    (hj : j < m + 1) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex fun _ : ι => m + 1) := by
  simp only [AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

private lemma ev_jet_eq {p : ℕ} {K ι : Type} [Field K] (m : ℕ)
    (Q : WittCoordinatePolynomial K (m + 1) ι) :
    AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (p := p) K (fun _ : ι => m + 1)
      (wittVariables p (fun _ : ι => m + 1) K) Q = Q := by
  have h : (fun v : CoordIndex (fun _ : ι => m + 1) => (wittVariables p (fun _ : ι => m + 1) K v.1.1).coeff v.1.2) =
      X := funext fun v => wittVariables_coeff3 m v.1.1 v.2
  simp only [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev, h, aeval_X_left, AlgHom.coe_id, id_eq]

private lemma map_eval_witt_polynomial3 {p : ℕ} [Fact p.Prime] {K A B σ : Type} [Field K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (y : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ.toRingHom (evalWittPolynomial p K y P) =
      evalWittPolynomial p K (fun i => WittVector.map φ.toRingHom (y i)) P := by
  have h : (WittVector.map (p := p) φ.toRingHom).comp (WittVector.map (algebraMap K A)) =
      WittVector.map (p := p) (algebraMap K B) := by
    ext x j
    simp [WittVector.map_coeff]
  change ((WittVector.map (p := p) φ.toRingHom).comp (eval₂Hom _ y)) P = _
  rw [comp_eval₂Hom, h]
  rfl

private lemma coeff_evalWittPolynomial_congr {p : ℕ} [Fact p.Prime] {K A σ : Type} [Field K] [CommRing A]
    [Algebra K A] (m : ℕ) (y y' : σ → WittVector p A)
    (h : ∀ i, ∀ j ≤ m, (y i).coeff j = (y' i).coeff j) (P : MvPolynomial σ (WittVector p K))
    (j : ℕ) (hj : j ≤ m) : (evalWittPolynomial p K y P).coeff j = (evalWittPolynomial p K y' P).coeff j := by
  have ht : ∀ z : σ → WittVector p A, WittVector.truncate (m + 1) (evalWittPolynomial p K z P) =
      eval₂Hom ((WittVector.truncate (m + 1)).comp (WittVector.map (algebraMap K A)))
        (fun i => WittVector.truncate (m + 1) (z i)) P := by
    intro z
    change ((WittVector.truncate (m + 1)).comp (eval₂Hom _ z)) P = _
    rw [comp_eval₂Hom]
  have hTruncEq : (fun i => WittVector.truncate (m + 1) (y i)) =
      fun i => WittVector.truncate (m + 1) (y' i) := by
    funext i
    ext k
    simp only [WittVector.coeff_truncate]
    exact h i k (by omega)
  have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) ((ht y).trans (hTruncEq ▸ (ht y').symm))
  simpa [WittVector.coeff_truncate] using this

private lemma aeval_witt_constant_coeff {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (evalWittPolynomial p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalWittPolynomial, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, evalWittPolynomial, coe_eval₂Hom, eval₂_X]

private lemma eval_jacobian_cleared_substitution {p : ℕ} {K A : Type} [Field K] [CommRing A]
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

private lemma weight_eq_sum_slotDegree {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (a : WittMultiIndex fun _ : ι => m + 1) :
    Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => p ^ v.1.2) a = ∑ l, slotDegree p a l := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

private lemma X_mem_weight_lower_bound {σ R : Type} [CommRing R] (w : σ → ℕ) (v : σ) :
    (X v : MvPolynomial σ R) ∈ weightLowerBoundSubgroup w (-(w v : ℤ)) := by
  intro b hb
  change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private lemma C_mem_weight_lower_bound {σ R : Type} [CommRing R] (w : σ → ℕ) (k : R) :
    (C k : MvPolynomial σ R) ∈ weightLowerBoundSubgroup w 0 := by
  intro b hb
  simp

private lemma sum_chart_row_weights_eq {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    (∑ i, (Finsupp.weight (rowPrimePowerWeight p i) b : ℤ)) =
      b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp [rowPrimePowerWeight]

private lemma weight_chartWeight2 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) (z : Fin n) :
    (Finsupp.weight (rowPrimePowerWeight p z) b : ℤ) =
      b.sum fun v e => (e : ℤ) * (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [rowPrimePowerWeight]
  split_ifs <;> simp

theorem witt_chart_cleared_weight_estimate (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p]
    {n : ℕ} (hn : 0 < n) (e : ι ≃ Fin n) (m D w L : ℕ) (a : ι → ℕ)
    (ha : (a (e.symm ⟨0, hn⟩) : K) ≠ 0) (η : Fin n × Fin m → ChartPolynomial (MvPolynomial (Fin n) K) n m)
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : CoordinateFamily p (Fin n) A) (v : Fin n × Fin m),
      (evalWittPolynomial p K x (Matrix.of fun i j =>
          pderiv j (wittChartLinearForm hn (a ∘ e.symm) i)).det).coeff 0 ^ (2 * chartVariableWeight p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
          (fun v' => (evalWittPolynomial p K x (wittChartLinearForm hn (a ∘ e.symm) v'.1)).coeff (v'.2 + 1))
          (η v))
    (q : ChartPolynomial (MvPolynomial (Fin n) K) n m) (hq : ∀ b, q.coeff b ∈ wittCoeffSpace p K n m)
    (hSlotDegreeEq : ∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ D * p ^ m) (hw : WeightedDegreeAtMost (chartVariableWeight p) w q)
    (hWeightSmall : ∀ b, (∃ i, Finsupp.weight (rowPrimePowerWeight p i) b < L * p ^ m) →
      (reducedCoeffs p K D w (reductionDet (p := p) (wittChartLinearForm hn (a ∘ e.symm))) η
        q).coeff b = 0) :
    ∀ I ∈ (segmentPoint p m (wittVariables p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) (homogenizedWittLift p K e m D q)).support,
      slotDegree p I () + (n - 1) * (L * p ^ m) ≤ n * ((D + 1) * p ^ m) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e.symm
  set z : Fin n := ⟨0, hn⟩ with hz
  set f := wittChartLinearForm (p := p) (K := K) hn (a ∘ e.symm) with hf
  set R := reducedCoeffs p K D w (reductionDet (p := p) f) η q with hR
  set c : K := (a (e.symm z) : K) ^ (n - 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ ha
  set Q := homogenizedWittLift p K e m D q with hQ
  have key : ∀ (A : Type) [CommRing A] [Algebra K A] (y : CoordinateFamily p ι A),
      algebraMap K A c ^ (2 * w) * AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (p := p) K _ y Q =
        eval₂ (aeval fun i => (y (e.symm i)).coeff 0).toRingHom
          (fun v => (evalWittPolynomial p K (fun i => y (e.symm i)) (f v.1)).coeff (v.2 + 1)) R := by
    intro A _ _ y
    have hΔ : aeval (fun i => (y (e.symm i)).coeff 0) (reductionDet (p := p) f) =
        algebraMap K A c := by
      rw [hf, witt_chart_reduced_jacobian_det, aeval_C]
      rfl
    have hDetCoeffZero : (evalWittPolynomial p K (fun i => y (e.symm i))
        (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 = algebraMap K A c := by
      rw [← aeval_witt_constant_coeff]
      exact hΔ
    rw [hR, eval_jacobian_cleared_substitution D w _ η q _ _ (fun v => (y (e.symm v.1)).coeff (v.2 + 1))
      (fun v => by rw [hΔ, ← hDetCoeffZero]; exact hη A _ v) hw, hΔ]
    congr 1
    rw [hQ]
    unfold homogenizedWittLift
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hEvalPoly : ∀ P : MvPolynomial (Fin n) K,
        AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (p := p) K (fun _ : ι => m + 1) y
          (rename (fun i => zeroCoordIdx5 m (e.symm i)) P) =
          aeval (fun i => (y (e.symm i)).coeff 0) P := by
      intro P
      rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev, aeval_rename]
      rfl
    have h0 : ∀ i, AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (p := p) K (fun _ : ι => m + 1) y
        (X (zeroCoordIdx5 m i)) = (y i).coeff 0 := fun i => by
      rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev, aeval_X]
      rfl
    have h1 : ∀ v : ι × Fin m, AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (p := p) K (fun _ : ι => m + 1) y
        (X (succCoordIdx m v)) = (y v.1).coeff (v.2 + 1) := fun v => by
      rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev, aeval_X]
      rfl
    rw [map_mul, map_mul, map_prod, map_prod, hEvalPoly]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, h0]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, h1]
  set N : ℤ := ((n * ((D + 1) * p ^ m) : ℕ) : ℤ) with hN
  set μ : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → ℤ := fun b c' =>
    (c'.sum fun _ e => (e : ℤ) * 1) + b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
    with hμ
  set lowMonomials := filterNestedMonomials (fun b c' => μ b c' ≤ N) R with hRBound3
  set highMonomials := filterNestedMonomials (fun b c' => ¬ μ b c' ≤ N) R with hHighSet
  have hsplit : R = lowMonomials + highMonomials := eq_filter_add_complement _ R
  set U := wittVariables p (fun _ : ι => m + 1) K with hU
  set ω : CoordIndex (fun _ : ι => m + 1) → ℕ := fun v => p ^ v.1.2 with hω
  set u : Fin n → WittCoordinatePolynomial K (m + 1) ι := fun i => (U (e.symm i)).coeff 0 with hu
  set g : Fin n × Fin m → WittCoordinatePolynomial K (m + 1) ι :=
    fun v => (evalWittPolynomial p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1) with hg
  have hUBound : ∀ i, HasSlopedWittDegreeBound p (WittPowerSubstitution.weightFiltration5 ω) 0 1 m (U (e.symm i)) ∧
      HasSlopedWittDegreeBound p (lowerWeightFiltration2 ω) 0 (-1) m (U (e.symm i)) := by
    intro i
    constructor <;> intro j hj <;> rw [hU, wittVariables_coeff3 m _ (by omega)]
    · exact WittPowerSubstitution.weighted_filtration_monotone ω (le_of_eq (by simp [hω]))
        (WittPowerSubstitution.variable_mem_weight_bound (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
    · exact lower_weight_filtration_mono ω (le_of_eq (by simp [hω]))
        (X_mem_weight_lower_bound (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
  have hEvalUpperBound : ∀ i, HasSlopedWittDegreeBound p (WittPowerSubstitution.weightFiltration5 ω) 0 1 m
      (evalWittPolynomial p K (fun i => U (e.symm i)) (f i)) := fun i =>
    witt_chart_eval_degree_bound _ (WittPowerSubstitution.weighted_filtration_monotone ω) hn _ 1 _ (fun i => (hUBound i).1) i
  have hEvalLowerBound : ∀ i, HasSlopedWittDegreeBound p (lowerWeightFiltration2 ω) 0 (-1) m
      (evalWittPolynomial p K (fun i => U (e.symm i)) (f i)) := fun i =>
    witt_chart_eval_degree_bound _ (lower_weight_filtration_mono ω) hn _ (-1) _ (fun i => (hUBound i).2) i
  have hg1 : ∀ v, g v ∈ (WittPowerSubstitution.weightFiltration5 (R := K) ω).F ((p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using hEvalUpperBound v.1 ((v.2 : ℕ) + 1) (by omega)
  have hg2 : ∀ v, g v ∈ (lowerWeightFiltration2 (R := K) ω).F (-(p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using hEvalLowerBound v.1 ((v.2 : ℕ) + 1) (by omega)
  have hu1 : ∀ i, u i ∈ (WittPowerSubstitution.weightFiltration5 (R := K) ω).F 1 := fun i => by
    simpa using (hUBound i).1 0 (Nat.zero_le _)
  have hu2 : ∀ i, u i ∈ (lowerWeightFiltration2 (R := K) ω).F (-1) := fun i => by
    simpa using (hUBound i).2 0 (Nat.zero_le _)
  have hK1 : ∀ k : K, algebraMap K (WittCoordinatePolynomial K (m + 1) ι) k ∈ (WittPowerSubstitution.weightFiltration5 (R := K) ω).F 0 :=
    fun k => WittPowerSubstitution.constant_mem_weight_bound_zero ω k
  have hK2 : ∀ k : K, algebraMap K (WittCoordinatePolynomial K (m + 1) ι) k ∈ (lowerWeightFiltration2 (R := K) ω).F 0 :=
    fun k => C_mem_weight_lower_bound ω k
  have hQMem : Q ∈ WittPowerSubstitution.admissible2 (R := K) ω N := by
    intro b hb
    have h1 := positive_char_polynomial_statement p K ι n e m D q hq hSlotDegreeEq b hb
    have h2 : Finsupp.weight ω b ≤ n * ((D + 1) * p ^ m) := by
      rw [hω, weight_eq_sum_slotDegree]
      calc ∑ l, slotDegree p b l ≤ ∑ _l : ι, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => h1 l
        _ = n * ((D + 1) * p ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin,
            smul_eq_mul]
    rw [hN]
    exact_mod_cast h2
  have hEvalR : eval₂ (aeval u).toRingHom g R = algebraMap K _ c ^ (2 * w) * Q := by
    rw [← key _ U, hU, ev_jet_eq]
  have hle : eval₂ (aeval u).toRingHom g lowMonomials ∈ (WittPowerSubstitution.weightFiltration5 (R := K) ω).F N :=
    eval_filtered_terms_mem_filtration _ (WittPowerSubstitution.weighted_filtration_monotone ω) hK1 u g 1 _ hu1 hg1 _ R N
      fun b _ c' _ hk => hk
  have hHighUpper : eval₂ (aeval u).toRingHom g highMonomials ∈ (WittPowerSubstitution.weightFiltration5 (R := K) ω).F N := by
    have h : eval₂ (aeval u).toRingHom g highMonomials =
        algebraMap K _ c ^ (2 * w) * Q - eval₂ (aeval u).toRingHom g lowMonomials := by
      rw [← hEvalR, hsplit, eval₂_add]
      ring
    rw [h]
    refine sub_mem ?_ hle
    have := (WittPowerSubstitution.weightFiltration5 (R := K) ω).mul (hK1 (c ^ (2 * w))) hQMem
    rw [zero_add, map_pow] at this
    exact this
  have hHighLower : eval₂ (aeval u).toRingHom g highMonomials ∈ (lowerWeightFiltration2 (R := K) ω).F (-(N + 1)) := by
    refine eval_filtered_terms_mem_filtration _ (lower_weight_filtration_mono ω) hK2 u g (-1) _ hu2 hg2 _ R _
      fun b _ c' _ hk => ?_
    have h : ((c'.sum fun _ e => (e : ℤ) * -1) +
        b.sum fun v e => (e : ℤ) * -(p : ℤ) ^ ((v.2 : ℕ) + 1)) = -μ b c' := by
      simp only [hμ, Finsupp.sum, mul_neg, mul_one, Finset.sum_neg_distrib]
      ring
    rw [h]
    rw [not_le] at hk
    linarith
  have hHighZero : eval₂ (aeval u).toRingHom g highMonomials = 0 := eq_zero_of_disjoint_weight_bounds ω hHighUpper hHighLower
  set P : CoordinateFamily p ι (CoordPolynomial (WittCoordinatePolynomial K (m + 1) ι) fun _ : Unit => m + 1) := fun l =>
    WittVector.map C (U l) + ∑ k : Unit, WittVector.map C ((Matrix.of fun l (_ : Unit) =>
      (a l : WittVector p (WittCoordinatePolynomial K (m + 1) ι))) l k) *
        wittVariables p (fun _ : Unit => m + 1) (WittCoordinatePolynomial K (m + 1) ι) k with hP
  set τ := AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (p := p) K (fun _ : ι => m + 1) P with hτ
  have hTauEq : segmentPoint p m U (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q = τ Q := rfl
  set polyFamily : Fin n → CoordPolynomial (WittCoordinatePolynomial K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun i => (P (e.symm i)).coeff 0 with hUEq5
  set coeffFamily : Fin n × Fin m → CoordPolynomial (WittCoordinatePolynomial K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun v => (evalWittPolynomial p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) with hGEps
  have hTauX : ∀ v : CoordIndex (fun _ : ι => m + 1), τ (X v) = (P v.1.1).coeff v.1.2 := fun v => by
    rw [hτ, AuxiliaryTheory.CoordinateModels.WittPolynomials.ev, aeval_X]
  have hcomp : ∀ X', τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      eval₂ (aeval (R := K) polyFamily).toRingHom coeffFamily X' := by
    intro X'
    have h := MvPolynomial.eval₂_comp_left τ.toRingHom (aeval (R := K) u).toRingHom g X'
    rw [show τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      τ.toRingHom (eval₂ (aeval (R := K) u).toRingHom g X') from rfl, h]
    congr 1
    · refine RingHom.ext fun P' => ?_
      change τ (aeval u P') = aeval polyFamily P'
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      change τ ((wittVariables p (fun _ : ι => m + 1) K (e.symm i)).coeff 0) = (P (e.symm i)).coeff 0
      rw [wittVariables_coeff3 m _ (Nat.succ_pos m)]
      exact hTauX ⟨(e.symm i, 0), Nat.succ_pos m⟩
    · funext v
      change τ.toRingHom ((evalWittPolynomial p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1)) = _
      rw [← WittVector.map_coeff, map_eval_witt_polynomial3 τ]
      refine coeff_evalWittPolynomial_congr m _ _ (fun i j hj => ?_) _ _ (by omega)
      rw [WittVector.map_coeff, hU, wittVariables_coeff3 m _ (by omega)]
      exact hTauX _
  have hCoordEvalZero : eval₂ (aeval (R := K) polyFamily).toRingHom coeffFamily highMonomials = 0 := by rw [← hcomp, hHighZero, map_zero]
  have hε : algebraMap K _ c ^ (2 * w) * τ Q = eval₂ (aeval (R := K) polyFamily).toRingHom coeffFamily lowMonomials := by
    rw [key _ P, hsplit, eval₂_add, hCoordEvalZero, add_zero]
  set weightFn : CoordIndex (fun _ : Unit => m + 1) → ℕ := fun v => p ^ v.1.2 with hWeightFn
  set Ψ := WittPowerSubstitution.weightFiltration5 (R := WittCoordinatePolynomial K (m + 1) ι) weightFn with hΨ
  have hMonotone : Monotone Ψ.F := WittPowerSubstitution.weighted_filtration_monotone weightFn
  have hPb : ∀ l, HasSlopedWittDegreeBound p Ψ 0 1 m (P l) := by
    intro l
    refine HasSlopedWittDegreeBound.add hMonotone (fun j _ => ?_) (HasSlopedWittDegreeBound.sum2 hMonotone fun k _ => ?_)
    · rw [WittVector.map_coeff]
      exact hMonotone (by positivity) (WittPowerSubstitution.constant_mem_weight_bound_zero weightFn _)
    · have h1 : HasSlopedWittDegreeBound p Ψ 0 1 m (wittVariables p (fun _ : Unit => m + 1) (WittCoordinatePolynomial K (m + 1) ι) k) := by
        intro j hj
        rw [wittVariables_coeff3 m _ (show j < m + 1 by omega)]
        exact hMonotone (le_of_eq (by simp [hWeightFn]))
          (WittPowerSubstitution.variable_mem_weight_bound weightFn ⟨(k, j), (show j < m + 1 by omega)⟩)
      have h0 := (witt_nat_cast_degree_bound Ψ hMonotone m (a l)).mul hMonotone h1
      rw [zero_add] at h0
      simpa [Matrix.of_apply, map_natCast] using h0
  have hUnitCoordMem : ∀ i, polyFamily i ∈ Ψ.F 1 := fun i => by simpa using hPb (e.symm i) 0 (Nat.zero_le _)
  have hConstMem : ∀ k : K, algebraMap K (CoordPolynomial (WittCoordinatePolynomial K (m + 1) ι) fun _ : Unit => m + 1) k ∈ Ψ.F 0 :=
    fun k => by rw [MvPolynomial.algebraMap_apply]; exact WittPowerSubstitution.constant_mem_weight_bound_zero weightFn _
  have hCoordPolyMem : ∀ v, coeffFamily v ∈ Ψ.F (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
    intro v
    split_ifs with hWitness
    · have h : evalWittPolynomial p K (fun i => P (e.symm i)) (f v.1) = P (e.symm z) := by
        rw [hWitness, hf]
        simp [wittChartLinearForm, evalWittPolynomial, hz]
      change (evalWittPolynomial p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h]
      simpa using hPb (e.symm z) ((v.2 : ℕ) + 1) (by omega)
    · have h : evalWittPolynomial p K (fun i => P (e.symm i)) (f v.1) = WittVector.map C
          ((a (e.symm z) : WittVector p (WittCoordinatePolynomial K (m + 1) ι)) * U (e.symm v.1) -
            (a (e.symm v.1) : WittVector p (WittCoordinatePolynomial K (m + 1) ι)) * U (e.symm z)) := by
        rw [hf]
        simp only [wittChartLinearForm, ← hz, hWitness, ite_false, evalWittPolynomial, coe_eval₂Hom, eval₂_X,
          map_natCast, hP, map_sub, map_mul, Function.comp_apply, Finset.univ_unique,
          Finset.sum_singleton, Matrix.of_apply]
        ring
      change (evalWittPolynomial p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h, WittVector.map_coeff]
      exact WittPowerSubstitution.constant_mem_weight_bound_zero weightFn _
  have hbound : eval₂ (aeval (R := K) polyFamily).toRingHom coeffFamily lowMonomials ∈
      Ψ.F (N - ((n - 1) * (L * p ^ m) : ℕ)) := by
    refine eval_filtered_terms_mem_filtration Ψ hMonotone hConstMem polyFamily coeffFamily 1 _ hUnitCoordMem hCoordPolyMem _ R _ fun b hb c' _ hk => ?_
    have hWeightLower : ∀ i, L * p ^ m ≤ Finsupp.weight (rowPrimePowerWeight p i) b := by
      intro i
      by_contra hlt
      exact (mem_support_iff.1 hb) (hWeightSmall b ⟨i, not_le.1 hlt⟩)
    have hsum : Finsupp.weight (rowPrimePowerWeight p z) b + (n - 1) * (L * p ^ m) ≤
        ∑ i, Finsupp.weight (rowPrimePowerWeight p i) b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      refine Nat.add_le_add_left ?_ _
      calc (n - 1) * (L * p ^ m) = ∑ _i ∈ Finset.univ.erase z, L * p ^ m := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hWeightLower i
    have hsum' : (Finsupp.weight (rowPrimePowerWeight p z) b : ℤ) + ((n - 1) * (L * p ^ m) : ℕ) ≤
        ∑ i, (Finsupp.weight (rowPrimePowerWeight p i) b : ℤ) := by exact_mod_cast hsum
    rw [← weight_chartWeight2]
    rw [hμ] at hk
    simp only at hk
    rw [← sum_chart_row_weights_eq] at hk
    linarith
  intro I hI
  rw [hTauEq] at hI
  have hCoeffNe : (eval₂ (aeval (R := K) polyFamily).toRingHom coeffFamily lowMonomials).coeff I ≠ 0 := by
    rw [← hε, MvPolynomial.algebraMap_apply, ← map_pow, coeff_C_mul]
    refine mul_ne_zero (pow_ne_zero _ ?_) (mem_support_iff.1 hI)
    exact (map_ne_zero_iff _ (algebraMap K (WittCoordinatePolynomial K (m + 1) ι)).injective).2 hc0
  have hmem := hbound I (mem_support_iff.2 hCoeffNe)
  have hWeightEq : Finsupp.weight weightFn I = slotDegree p I () := by
    rw [hWeightFn, weight_eq_sum_slotDegree]
    simp
  rw [hWeightEq, hN] at hmem
  push_cast at hmem ⊢
  linarith

end ArithmeticCore.FixedDegree2
