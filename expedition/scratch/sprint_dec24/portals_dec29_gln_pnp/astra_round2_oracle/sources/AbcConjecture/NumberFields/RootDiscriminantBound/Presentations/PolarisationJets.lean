import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag

noncomputable section
namespace AbcNumberFields.DegreeFree.Polarisation
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev baseOf (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def typeOf (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (baseOf j) 1

def firstCopies (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem typeOf_apply (J : Finset (Fin (r * k))) (i : Fin r) :
    typeOf J i = (J.filter fun j => baseOf j = i).card := by
  simp [typeOf, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem degree_typeOf (J : Finset (Fin (r * k))) : (typeOf J).degree = J.card := by
  simp [typeOf, map_sum]

theorem prod_typeOf {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (typeOf J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (baseOf j) := by
  rw [typeOf, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem typeOf_firstCopies {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    typeOf (firstCopies (k := k) μ) = μ := by
  ext i
  rw [typeOf_apply]
  have : ((firstCopies (k := k) μ).filter fun j => baseOf j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [firstCopies, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

theorem mem_exps {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ exps r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [exps, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem typeOf_mem_exps {m : ℕ} (I : JetIndex m (r * k)) : typeOf I.1 ∈ exps r m := by
  rw [mem_exps, degree_typeOf]
  exact I.2

def LowOrder {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem LowOrder.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : LowOrder a p) (hq : LowOrder b q) : LowOrder (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem lowOrder_zero {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : LowOrder 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem lowOrder_one {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : LowOrder 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem lowOrder_pow {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : LowOrder 1 p) (n : ℕ) : LowOrder n (p ^ n) := by
  induction n with
  | zero => exact lowOrder_zero _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def monoCoeff {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem lowOrder_aeval_monomial {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    LowOrder ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact lowOrder_zero _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (lowOrder_pow (lowOrder_one (hΦ i)) _).mul ih

theorem monoCoeff_eq_zero {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    monoCoeff Φ μ ν = 0 :=
  lowOrder_aeval_monomial hΦ ν μ h

theorem monomial_eq_C_mul {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem coeff_aeval_monomial {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * monoCoeff Φ μ ν := by
  rw [monomial_eq_C_mul, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, monoCoeff]

theorem coeff_aeval_eq_sum {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ exps r m, T.coeff ν * monoCoeff Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [coeff_aeval_monomial]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [mem_exps, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [monoCoeff_eq_zero hΦ (by omega), mul_zero]

section Jets
variable {F : Type} [Field F]

def derivAt (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * jetRow (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def diagOf (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (typeOf J) (c J)

theorem taylorAt_monomial (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    taylorAt s (monomial (typeOf J) a) =
      ∑ I ∈ J.powerset, monomial (typeOf I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (baseOf j)) := by
  rw [taylorAt, aeval_monomial, prod_typeOf]
  have hadd : ∀ j : Fin (r * k),
      (C (s (baseOf j)) + X (baseOf j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (baseOf j) + C (s (baseOf j)) := fun _ => add_comm _ _
  simp only [hadd]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (baseOf j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (typeOf I) 1 := by
    rw [typeOf, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem taylorAt_diagOf (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    taylorAt s (diagOf c) = ∑ I, monomial (typeOf I) (derivAt s c I) := by
  have h1 : taylorAt s (diagOf c) = ∑ J, taylorAt s (monomial (typeOf J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [taylorAt_monomial, derivAt, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have hpow : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [hpow, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold jetRow
  split_ifs
  · rfl
  · simp

theorem value_eq_aeval (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    value (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (diagOf c) := by
  rw [value, diagOf, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prod_typeOf, jetRow, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem coeff_taylorAt_diagOf {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (taylorAt s (diagOf c))).coeff μ =
      ∑ I : JetIndex m (r * k), monoCoeff Φ μ (typeOf I.1) * derivAt s c I.1 := by
  rw [taylorAt_diagOf, map_sum, coeff_sum]
  simp_rw [coeff_aeval_monomial, mul_comm (derivAt s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : derivAt s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [monoCoeff_eq_zero hΦ (by rw [degree_typeOf]; omega), zero_mul]

end Jets

end AbcNumberFields.DegreeFree.Polarisation
