import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalStages

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma house_zero_eq : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

private lemma house_one_eq : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private def weightedNorm (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)

private lemma weightedNorm_eq_sum (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    weightedNorm ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [house_zero_eq]

private lemma weightedNorm_nonneg (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ weightedNorm ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private lemma house_coeff_mul_exp_le (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ weightedNorm ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [house_zero_eq] using weightedNorm_nonneg ℓ η

private lemma weightedNorm_zero (ℓ : ℝ) : weightedNorm ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [weightedNorm]

private lemma weightedNorm_add_le (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    weightedNorm ℓ (p + q) ≤ weightedNorm ℓ p + weightedNorm ℓ q := by
  classical
  rw [weightedNorm_eq_sum ℓ (S := p.support ∪ q.support) support_add,
    weightedNorm_eq_sum ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    weightedNorm_eq_sum ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _

private lemma weightedNorm_sum_le (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    weightedNorm ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weightedNorm ℓ (f i) :=
  Finset.le_sum_of_subadditive (weightedNorm ℓ) (weightedNorm_zero ℓ).le (weightedNorm_add_le ℓ) s f

private lemma weightedNorm_monomial_le (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    weightedNorm ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [weightedNorm_eq_sum ℓ support_monomial_subset]
  simp

private lemma weightedNorm_mul_le (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    weightedNorm ℓ (p * q) ≤ weightedNorm ℓ p * weightedNorm ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (weightedNorm_sum_le ℓ _ _).trans ?_
  rw [weightedNorm, weightedNorm, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (weightedNorm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (weightedNorm_monomial_le ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring

private lemma weightedNorm_one (ℓ : ℝ) : weightedNorm ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, weightedNorm_eq_sum ℓ support_monomial_subset]
  simp [house_one_eq]

private lemma weightedNorm_prod_le (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    weightedNorm ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, weightedNorm ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedNorm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (weightedNorm_mul_le ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (weightedNorm_nonneg ℓ _))

private lemma weightedNorm_pow_le (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    weightedNorm ℓ (p ^ n) ≤ weightedNorm ℓ p ^ n := by
  induction n with
  | zero => simp [weightedNorm_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (weightedNorm_mul_le ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (weightedNorm_nonneg ℓ _))

private lemma weightedNorm_C_le (ℓ : ℝ) (a : 𝓞 F) :
    weightedNorm ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (weightedNorm_monomial_le ℓ _ _).trans ?_
  simp

private lemma weightedNorm_X_le (ℓ : ℝ) (i : Fin r) :
    weightedNorm ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (weightedNorm_monomial_le ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [house_one_eq]

private lemma le_of_mem_support {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)

private lemma degree_le_of_mem_support {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => le_of_mem_support h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma card_support_le {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (le_of_mem_support h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp

private lemma succ_pow_le_exp (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma weightedNorm_taylorAt_le {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    weightedNorm ℓ (taylorAt s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have hlin : ∀ i, weightedNorm ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := weightedNorm_C_le (r := r) ℓ (s i)
    have h2 := weightedNorm_X_le (F := F) ℓ i
    linarith [weightedNorm_add_le ℓ (C (s i)) (X i), hs i]
  rw [taylorAt, aeval_def, eval₂_eq']
  refine (weightedNorm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (weightedNorm_mul_le ℓ _ _).trans ?_
  have hconst : weightedNorm ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (weightedNorm_C_le ℓ _).trans ?_
    simp
  have hprod : weightedNorm ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (weightedNorm_prod_le ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => weightedNorm_nonneg ℓ _)
      (fun i _ => (weightedNorm_pow_le ℓ _ _).trans
        (pow_le_pow_left₀ (weightedNorm_nonneg ℓ _) (hlin i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst hprod (weightedNorm_nonneg ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring

private lemma jetLe_taylorAt {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : PolyLe ℓ k P B) : JetLe ℓ m (taylorAt s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨hdeg, hcoef⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoef 0)
  intro ν _
  refine (house_coeff_mul_exp_le ℓ _ ν).trans ((weightedNorm_taylorAt_le hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast card_support_le hdeg
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := two_pow_le_exp (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (hcoef μ) (pow_le_pow_right₀ one_le_two (degree_le_of_mem_support hdeg hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact succ_pow_le_exp k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring

open Finset.HasAntidiagonal in
private lemma polyLe_mul {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : PolyLe ℓ k P B) (hP' : PolyLe ℓ k' P' B') :
    PolyLe ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨hdeg, hcoef⟩ := hP
  obtain ⟨hdeg', hcoef'⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoef 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hcoef' 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (hdeg i) (hdeg' i)), fun ν => ?_⟩
  have hterm : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (hcoef _) (hcoef' _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have hcard' : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (card_support_le hdeg)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum hterm
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact succ_pow_le_exp k r

private def indicatorExponent (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private lemma indicatorExponent_apply (J : Finset (Fin r)) (i : Fin r) :
    indicatorExponent J i = if i ∈ J then 1 else 0 := by
  simp [indicatorExponent]

private lemma indicatorExponent_injective :
    Function.Injective (indicatorExponent (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [indicatorExponent_apply] at this
  split_ifs at this <;> simp_all

private lemma degree_indicatorExponent (J : Finset (Fin r)) :
    (indicatorExponent J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [indicatorExponent_apply]

omit [NumberField F] in
private lemma aeval_monomial_indicatorExponent (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (indicatorExponent J) a) = (a : 𝓞 F) * jetRow s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [jetRow, indicatorExponent_apply, pow_ite, Finset.prod_ite_mem]

private lemma coeff_multilinear (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, indicatorExponent J = μ ∧
        (∑ J', monomial (indicatorExponent J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (indicatorExponent J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, indicatorExponent J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [indicatorExponent_injective.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show indicatorExponent J ≠ μ from fun h' => h ⟨J, h'⟩]

omit [NumberField F] in
private lemma exists_polyLe_value (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : WeightLe ℓ c B) : ∃ P, PolyLe ℓ 1 P B ∧ aeval s P = value s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (indicatorExponent J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases coeff_multilinear c μ with ⟨J, rfl, -⟩ | h
    · rw [indicatorExponent_apply]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases coeff_multilinear c μ with ⟨J, rfl, h⟩ | h
    · rw [h, degree_indicatorExponent]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, value]
    exact Finset.sum_congr rfl fun J _ => aeval_monomial_indicatorExponent s J (c J)

theorem normFacts : NormFacts := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => jetLe_taylorAt hs hP, fun P P' hP hP' => polyLe_mul hP hP',
    fun c hc => exists_polyLe_value s hc⟩

theorem normFacts_holds : NormFacts := normFacts

end AbcNumberFields.DegreeFree
