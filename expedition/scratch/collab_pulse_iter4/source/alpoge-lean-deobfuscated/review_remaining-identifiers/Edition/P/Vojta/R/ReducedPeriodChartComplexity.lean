/- Reading edition
Bounds the complexity of a reduced period representation by 40(g + 1)³ using estimates for
Hasse derivatives, scaled evaluation and variable substitution.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.P.PeriodRepresentationDenominatorClearing

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open MvPolynomial ArithmeticCore.V.PeriodRepresentation ArithmeticCore.V.PeriodRepresentation.DenominatorClearing2
open Fintype (card)

section Size
variable {ι : Type}

private def coeffAbsSum (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_abs_sum_eq_sum_of_support_subset6 {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : coeffAbsSum P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem coeff_abs_sum_add_le9 (P Q : MvPolynomial ι ℤ) :
    coeffAbsSum (P + Q) ≤ coeffAbsSum P + coeffAbsSum Q := by
  classical
  rw [coeff_abs_sum_eq_sum_of_support_subset6 support_add,
    coeff_abs_sum_eq_sum_of_support_subset6 (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    coeff_abs_sum_eq_sum_of_support_subset6 (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeff_abs_sum_sum_le5 {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    coeffAbsSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffAbsSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffAbsSum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_abs_sum_add_le9 _ _).trans (by omega)

private theorem coeff_abs_sum_monomial_le3 (a : ι →₀ ℕ) (c : ℤ) : coeffAbsSum (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_abs_sum_eq_sum_of_support_subset6 support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem coeff_abs_sum_mul_le4 (P Q : MvPolynomial ι ℤ) :
    coeffAbsSum (P * Q) ≤ coeffAbsSum P * coeffAbsSum Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (coeff_abs_sum_sum_le5 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (coeff_abs_sum_sum_le5 _ _).trans
    (Finset.sum_le_sum fun b _ => (coeff_abs_sum_monomial_le3 _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [coeffAbsSum, coeffAbsSum, Finset.sum_mul_sum]

private theorem bounded_mono94 {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) (h : a ≤ b) :
    Bounded2 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem bounded_zero (a : ℕ) : Bounded2 a (0 : MvPolynomial ι ℤ) := by
  simp [Bounded2]

private theorem bounded_C_of_nat_abs_le4 {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    Bounded2 a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (coeff_abs_sum_monomial_le3 (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this

private theorem bounded_one_at_zero : Bounded2 0 (1 : MvPolynomial ι ℤ) := by
  simpa using bounded_C_of_nat_abs_le4 (ι := ι) (a := 0) (n := 1) (by norm_num)

private theorem bounded_X (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := coeff_abs_sum_monomial_le3 (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)

private theorem bounded_neg2 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) : Bounded2 a (-P) := by
  simpa [Bounded2, support_neg, totalDegree_neg] using hP

private theorem bounded_mul27 {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 a P)
    (hQ : Bounded2 b Q) : Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (coeff_abs_sum_mul_le4 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem bounded_pow {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) (k : ℕ) :
    Bounded2 (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using bounded_one_at_zero
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact bounded_mul27 ih hP

private theorem bounded_prod_sum_bounds {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded2 (b i) (f i)) : Bounded2 (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_one_at_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact bounded_mul27 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem bounded_sum_of_card_le_two_pow {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, Bounded2 a (f i)) (hs : s.card ≤ 2 ^ c) : Bounded2 (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc coeffAbsSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffAbsSum (f i) := coeff_abs_sum_sum_le5 _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs

private theorem bounded_rename_of_injective16 {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : Bounded2 a P) : Bounded2 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem card_support_le_two_pow_of_bounded2 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)

private theorem nat_abs_coeff_le_two_pow_of_bounded4 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2

end Size

section IndexSection
variable {ι : Type}

private theorem univariate_coefficient_bound_mono {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : UnivariateCoefficientBound a q) (h : a ≤ b) : UnivariateCoefficientBound b q :=
  ⟨hq.1.trans h, fun k => bounded_mono94 (hq.2 k) h⟩

private theorem univariate_coefficient_bound_C {a : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 a P) :
    UnivariateCoefficientBound a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, bounded_zero _]

private theorem univariate_coefficient_bound_X {a : ℕ} (h : 1 ≤ a) :
    UnivariateCoefficientBound a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [bounded_mono94 bounded_one_at_zero (Nat.zero_le _), bounded_zero _]

private theorem univariate_coefficient_bound_hasse_deriv {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : UnivariateCoefficientBound a q) (j : ℕ) : UnivariateCoefficientBound (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine bounded_mul27 (bounded_C_of_nat_abs_le4 ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact bounded_zero _

private theorem coeff_aeval_C_mul_X2 {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]

private theorem sum_exponents_le_total_degree2 {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs

private theorem nat_degree_aeval_C_mul_X_le_total_degree {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_aeval_C_mul_X2]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := sum_exponents_le_total_degree2 hs.1
  omega

private theorem bounded_reversed_aeval_C_mul_X_sum {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : Bounded2 g τ)
    (hc : ∀ j, Bounded2 b (c j)) (hw : Bounded2 e w) :
    Bounded2 (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (nat_degree_aeval_C_mul_X_le_total_degree τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact coeff_aeval_C_mul_X2 τ c k
  refine bounded_sum_of_card_le_two_pow _ (fun k _ => bounded_mul27 ?_ (bounded_mono94 (bounded_pow hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine bounded_sum_of_card_le_two_pow _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (card_support_le_two_pow_of_bounded2 hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine bounded_mul27 (bounded_C_of_nat_abs_le4 (nat_abs_coeff_le_two_pow_of_bounded4 hτ hs')) (bounded_mono94
    (bounded_prod_sum_bounds _ fun j _ => bounded_pow (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((sum_exponents_le_total_degree2 hs').trans hτ.1)

end IndexSection

section Cover
variable {γ σ ν ζ φ : Type}

private theorem injective_sum_map_id_sum_map_id_some :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))

private theorem bounded_generic_fiber_projection {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : Bounded2 a P) :
    Bounded2 a (genericFiberProjection γ σ ν P) :=
  bounded_rename_of_injective16 injective_sum_map_id_sum_map_id_some hP

private theorem bounded_flatten_polynomial {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : UnivariateCoefficientBound a q) : Bounded2 (3 * a) (flattenPolynomial q) := by
  rw [flattenPolynomial, q.as_sum_range' (a + 1) (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine bounded_mono94 (bounded_sum_of_card_le_two_pow _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact bounded_mono94 (bounded_mul27 (bounded_generic_fiber_projection (hq.2 k)) (bounded_pow (bounded_X _) k)) (by omega)

variable [Fintype φ]

private theorem period_representation_bound_base (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : periodRepresentationBound g 𝒜) (hτ : Bounded2 g τ) : periodRepresentationBound (40 * (g + 1) ^ 3) (base_proof 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), UnivariateCoefficientBound g q →
      ∀ j, Bounded2 (6 * g) (flattenPolynomial (Polynomial.hasseDeriv j q)) :=
    fun q hq j => bounded_mono94 (bounded_flatten_polynomial (univariate_coefficient_bound_hasse_deriv hq j)) (by omega)
  have hd : Bounded2 (6 * g) (flattenedDerivative 𝒜) := by
    rw [flattenedDerivative, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have hBoundedW : Bounded2 (6 * g) (flattenPolynomial 𝒜.W) := bounded_mono94 (bounded_flatten_polynomial hW) (by omega)
  have hBoundedPow2 : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, Bounded2 (6 * g) P → k ≤ g →
      Bounded2 (6 * g * g) (P ^ k) := fun hP hk =>
    bounded_mono94 (bounded_pow hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, Bounded2 (6 * g + 6 * g * g) (signedHasseNumerator 𝒜 j) := fun j => by
    have h1 : Bounded2 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      bounded_mono94 (bounded_pow (bounded_neg2 bounded_one_at_zero) _) (by simp)
    unfold signedHasseNumerator
    exact bounded_mono94 (bounded_mul27 (bounded_mul27 h1 (hH _ hW _)) (hBoundedPow2 hBoundedW (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      Bounded2 (12 * g * (g + 1)) (signedHasseNumerator 𝒜 j * flattenedDerivative 𝒜 ^ (j : ℕ)) := fun j =>
    bounded_mono94 (bounded_mul27 (hnum j) (hBoundedPow2 hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : Bounded2 (6 * g * g) (flattenedDerivative 𝒜 ^ 𝒜.W.natDegree) := hBoundedPow2 hd hN
  have hBoundedTau : Bounded2 (18 * (g + 1) ^ 3) (clearedSubstitution2 𝒜 τ) := by
    rw [clearedSubstitution2]
    exact bounded_mono94 (bounded_reversed_aeval_C_mul_X_sum rfl hτ hc hw) (by nlinarith)
  have hm : (scaledSubstitutionPolynomial 𝒜 τ).natDegree ≤ g :=
    (nat_degree_aeval_C_mul_X_le_total_degree τ fun j => signedHasseNumerator 𝒜 j * flattenedDerivative 𝒜 ^ (j : ℕ)).trans hτ.1
  have hBoundedProd : ∀ s : Finset φ, Bounded2 (6 * g * g) (∏ f ∈ s, flattenPolynomial (𝒜.β f)) := fun s => by
    refine bounded_mono94 (bounded_prod_sum_bounds s fun f _ => bounded_flatten_polynomial (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have hBoundedAll : Bounded2 (6 * g * g) (flattenedBetaProduct 𝒜) := hBoundedProd _
  have hK : to_exp_poly 𝒜 M ≤ 2 * g + 1 := by unfold to_exp_poly; omega
  have hBoundedPow : ∀ k ≤ to_exp_poly 𝒜 M, Bounded2 (6 * g * (2 * g + 1)) (flattenedDerivative 𝒜 ^ k) := fun k hk =>
    bounded_mono94 (bounded_pow hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have hBoundedD : Bounded2 g (genericFiberProjection γ σ ν 𝒜.D) := bounded_generic_fiber_projection hD
  refine ⟨?_, univariate_coefficient_bound_X (by nlinarith), fun f w => univariate_coefficient_bound_C ?_, fun f => univariate_coefficient_bound_C ?_⟩
  · exact bounded_mono94 (bounded_mul27 (bounded_mul27 (bounded_mul27 hBoundedD (hBoundedPow _ le_rfl)) hBoundedAll) hBoundedTau)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [reductionNumerator]
    · exact bounded_mono94 (bounded_mul27 (bounded_mul27 (bounded_mul27 (bounded_mul27 hBoundedD
        (hBoundedPow _ (Nat.sub_le _ _))) hBoundedAll) hBoundedTau) (hnum j)) (by nlinarith)
    · exact bounded_mono94 (bounded_mul27 (bounded_mul27 (bounded_mul27 (bounded_mul27 (bounded_mul27 hBoundedD
        (hBoundedPow _ (Nat.sub_le _ _))) (hBoundedProd _)) hBoundedTau) (hH _ (hβ f) j))
        (hBoundedPow2 (bounded_neg2 hBoundedW) (by have := j.isLt; omega))) (by nlinarith)
    · exact bounded_mono94 (bounded_mul27 (bounded_mul27 (bounded_mul27 (bounded_mul27
        (hBoundedPow _ (Nat.sub_le _ _)) hBoundedAll) hBoundedTau) (hH _ (hz f i) j))
        (hBoundedPow2 (bounded_neg2 hBoundedW) (by have := j.isLt; omega))) (by nlinarith)
    · exact bounded_mono94 (bounded_mul27 (bounded_mul27 (bounded_mul27 hBoundedD (hBoundedPow _ le_rfl)) hBoundedAll)
        (bounded_pow hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact bounded_mono94 (bounded_mul27 (bounded_mul27 (bounded_mul27 (hBoundedPow _ le_rfl) hBoundedAll) hBoundedTau)
      (bounded_flatten_polynomial (hβ f))) (by nlinarith)

end Cover

private theorem forty_mul_succ_cube_le_growth_iterate {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : 40 * (g + 1) ^ 3 ≤ G^[99] g := by
  have hIdLeG : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  have h2 : G (G g) ≤ G^[99] g := by
    rw [show 99 = 2 + 97 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 2 (Function.id_le_iterate_of_id_le hIdLeG 97 g)
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have hPowLeGG : (G g + 2) ^ 6 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega)
      (by linarith [Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 2])).trans (hG.2 _)
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 9 * (g + 2) ^ 3 := by gcongr <;> norm_num
    _ ≤ (g + 2) ^ 9 * (g + 2) ^ 3 := by gcongr; omega
    _ = ((g + 2) ^ 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ 6 := by gcongr; omega
    _ ≤ G^[99] g := hPowLeGG.trans h2

theorem power_sum_auxiliary_of_lift : powerSumAuxiliaryStep := by
  intro G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  obtain ⟨hD, hW, hz, hβ⟩ := period_representation_bound_base 𝒜 M τ (by omega) h𝒜 hτ
  have hE := (forty_mul_succ_cube_le_growth_iterate hG.1 g).trans (hG.2 g)
  exact ⟨base_proof 𝒜 M τ, ⟨bounded_mono94 hD hE, univariate_coefficient_bound_mono hW hE,
    fun f i => univariate_coefficient_bound_mono (hz f i) hE, fun f => univariate_coefficient_bound_mono (hβ f) hE⟩, cleared_representation_spec 𝒜 M τ⟩

end ArithmeticCore.V.Vojta.TransferCertificate
