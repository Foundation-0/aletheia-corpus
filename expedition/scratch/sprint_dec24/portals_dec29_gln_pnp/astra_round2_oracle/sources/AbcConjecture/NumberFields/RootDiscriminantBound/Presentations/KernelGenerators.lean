import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.ReducedIntegralBasis

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ}

private def squareFreeExp (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

private def squareFree (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (squareFreeExp J) 1

private def multilinear : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ squareFree

private theorem squareFreeExp_apply (J : Finset (Fin r)) (i : Fin r) :
    squareFreeExp J i = if i ∈ J then 1 else 0 := by
  simp [squareFreeExp, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem squareFreeExp_injective : Function.Injective (squareFreeExp (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [squareFreeExp_apply] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all

private theorem degree_squareFreeExp (J : Finset (Fin r)) : (squareFreeExp J).degree = J.card := by
  simp [squareFreeExp, map_sum, Finsupp.degree_single]

private theorem squareFree_singleton (i : Fin r) : squareFree {i} = X i := by
  simp [squareFree, squareFreeExp, X]

private theorem aeval_squareFree (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (squareFree J) = ∏ i ∈ J, s i := by
  rw [squareFree, squareFreeExp, monomial_sum_one, map_prod]
  simp [aeval_monomial]

private theorem aeval_multilinear (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (multilinear c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [multilinear, Fintype.linearCombination_apply, map_sum, aeval_squareFree]

private theorem value_eq (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    value s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [value, jetRow, zsmul_eq_mul]

private theorem coeff_multilinear (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (multilinear c).coeff (squareFreeExp J) = c J := by
  rw [multilinear, Fintype.linearCombination_apply, coeff_sum]
  simp only [squareFree, coeff_smul, coeff_monomial, smul_eq_mul, squareFreeExp_injective.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp

private theorem coeff_multilinear_of_ne (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, squareFreeExp J ≠ μ) : (multilinear c).coeff μ = 0 := by
  rw [multilinear, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [squareFree, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]

private theorem coeff_multilinear_le {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : WeightLe ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((multilinear c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, squareFreeExp J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [coeff_multilinear, degree_squareFreeExp]
    exact hc J
  · push Not at h
    simp [coeff_multilinear_of_ne c μ h, hB]

private def generator (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  squareFree p.1 * squareFree p.2 - multilinear (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))

private theorem zsmul_generator_mem (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • generator s σ p ∈ Ideal.span (Set.range (generator s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))

private theorem generator_mem [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (multilinear (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    generator s σ p ∈ relations s := by
  rw [relations, RingHom.mem_ker]
  simp [generator, hσ, aeval_squareFree]

private theorem exists_multilinear (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - multilinear c ∈ Ideal.span (Set.range (generator s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : multilinear (r := r) (Pi.single ∅ a) = C a := by
      simp [multilinear, Fintype.linearCombination_apply_single, squareFree, squareFreeExp,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : multilinear c * X i -
        multilinear (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • generator s σ (J, {i}) := by
      simp only [generator, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← squareFree_singleton, multilinear, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - multilinear (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - multilinear c) * X i + ∑ J, c J • generator s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => zsmul_generator_mem s σ _ _)

private theorem multilinear_mem (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (multilinear c) = 0) :
    multilinear c ∈ Ideal.span (Set.range (generator s σ)) := by
  have key : multilinear c = ∑ J, c J • generator s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aeval_multilinear, hc, map_zero]
    have h1 : ∑ J, c J • multilinear (σ (∏ i ∈ J, s i)) =
        multilinear (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : squareFree (r := r) ∅ = 1 := by simp [squareFree, squareFreeExp]
    simp only [generator, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, multilinear, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => zsmul_generator_mem s σ _ _

private theorem span_generator [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (multilinear (σ x)) = x) :
    Ideal.span (Set.range (generator s σ)) = relations s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact generator_mem s σ hσ p
  · obtain ⟨c, hc⟩ := exists_multilinear s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (generator s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact generator_mem s σ hσ p) hQ
      rwa [relations, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [relations, RingHom.mem_ker] at hP
    have hmc : aeval s (multilinear c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (multilinear_mem s σ c hmc)
    rwa [sub_add_cancel] at this

private theorem polyLe_sub {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : WeightLe ℓ c B) :
    PolyLe ℓ 2 (squareFree J * squareFree J' - multilinear c) (Real.exp (2 * ℓ * r) + B) := by
  have hprod : squareFree J * squareFree J' = monomial (squareFreeExp J + squareFreeExp J') 1 := by
    simp [squareFree]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, hprod, coeff_monomial] at hμ
    by_cases h : squareFreeExp J + squareFreeExp J' = μ
    · subst h
      simp only [Finsupp.add_apply, squareFreeExp_apply]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, squareFreeExp K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [squareFreeExp_apply]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (coeff_multilinear_of_ne c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (squareFreeExp J + squareFreeExp J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, degree_squareFreeExp, degree_squareFreeExp]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, hprod, Int.cast_sub]
    calc _ ≤ (|(((monomial (squareFreeExp J + squareFreeExp J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((multilinear c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (coeff_multilinear_le hc hB μ)

private theorem weightLe_sum {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, WeightLe ℓ (L i) B) (hA : 0 ≤ A) :
    WeightLe ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp

private theorem house_prod_le [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem logRootDisc_nonneg' [NumberField F] : 0 ≤ logRootDisc F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem final_le {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (hX0 : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hdS : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have hE6 : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have hE1 : 1 ≤ E := by linarith
  have h25 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have h45 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ hE1 (by norm_num)
  have h58 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith

theorem kernelGeneratorsOf : KernelGeneratorsOf := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := existsGoodBasis F
  choose L hLv hLw using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (multilinear (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (multilinear (L i)) = ω i := fun i => by
      rw [aeval_multilinear, ← value_eq, hLv]
    calc aeval s (multilinear (σ x)) = ((aeval s).toLinearMap ∘ₗ multilinear)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ multilinear) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨generator s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact span_generator s σ hσ
  obtain ⟨hℓ, hℓr, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := basisLoss F
  set R := Real.exp (logRootDisc F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp logRootDisc_nonneg'
  have hE2 : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE8 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (differentSize F) = 6 * d ^ 2 * R ^ 2 := by
      rw [differentSize, Real.exp_add, Real.exp_log (by unfold coverRadius; positivity),
        coverRadius]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change PolyLe ℓ 2 (generator s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have hcard' : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((house_prod_le s hP.house_le J).trans (Real.exp_le_exp.2 (hcard' J)))
          ((house_prod_le s hP.house_le J').trans (Real.exp_le_exp.2 (hcard' J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have hσx : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : WeightLe ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [hσx]
    refine weightLe_sum _ _ (fun i => hω.repr_le x i) (fun i K => (hLw i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [hE2]
    gcongr
    exact hω.house_le i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have hpoly := polyLe_sub hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change PolyLe ℓ 2 (squareFree J * squareFree J' - multilinear (σ x)) _
  refine ⟨hpoly.1, fun μ => (hpoly.2 μ).trans ?_⟩
  rw [hE8]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← hE2, Real.exp_le_exp]
    linarith
  have := final_le hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this

theorem kernelGeneratorsOf_holds : KernelGeneratorsOf := kernelGeneratorsOf

end AbcNumberFields.DegreeFree
