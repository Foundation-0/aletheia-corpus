import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetCalculus

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial Finset JetCalculus

section Pieces

private lemma normalJet_first {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    normalJet i₁ a h i₁ = X i₁ := by
  simp [normalJet, ha, hh]

private lemma constantCoeff_taylorAt {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (taylorAt s P) = aeval s P := by
  unfold taylorAt
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

private lemma prod_X_pow_eq {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma shift_pow_eq {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

private lemma split_exponent {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
    let b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i)
    b i₁ = 0 ∧ (∀ j, j ≠ i₁ → b j = μ j) ∧ μ = Finsupp.single i₁ (μ i₁) + b := by
  classical
  intro b
  have hb : ∀ j, b j = if j = i₁ then 0 else μ j := by
    intro j
    simp only [b, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [sum_ite_eq']
    by_cases hj : j = i₁ <;> simp [hj]
  refine ⟨by rw [hb, ite_eq_left rfl], fun j hj => by rw [hb, ite_eq_right hj], ?_⟩
  ext j
  rw [Finsupp.add_apply, hb, Finsupp.single_apply]
  by_cases hj : j = i₁
  · subst hj; simp
  · simp [hj, Ne.symm hj]

private lemma coeff_shift_prod {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (hne : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ Earlier i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := split_exponent i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with hbdef
  set a := μ i₁ with hadef
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [prod_X_pow_eq, ← hbdef, shift_pow_eq, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have hform : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
  refine ⟨fun hνμ => ?_, fun hνμ hE => ?_⟩
  · rw [hcoeff, hνμ, ite_eq_left (by rw [hμ]; exact le_add_self)]
    have hsub : μ - b = Finsupp.single i₁ a := by
      conv_lhs => rw [hμ]
      rw [add_tsub_cancel_right]
    rw [hsub, sum_eq_single a]
    · simp
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Finsupp.single_injective i₁ h), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self a)) h
  · rw [hcoeff]
    split_ifs with hbν
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le hbν]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [hne]
        have e3 : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have e4 : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, e3, e4]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl

end Pieces

section Bounds

private lemma mem_exps_iff {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ exps r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [exps, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩

private lemma not_earlier_self {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ Earlier i₁ i₂ μ μ := by
  unfold Earlier Deeper; omega

private lemma not_deeper_zero {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ Deeper i₁ i₂ 0 μ := by
  unfold Deeper; simp

private lemma degree_eq_of_earlier_zero {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : Earlier i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold Earlier Deeper at h; simp at h; omega

private lemma error_bound {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hmr : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hmr (Real.exp_pos _).le
  have ha1 : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
    have h1 : 1 ≤ Real.exp (r * m + β) := Real.one_le_exp (by positivity)
    rw [Real.exp_add (r * m + β) 1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (Real.exp_pos (r * m + β)).le]
  have hY : 4 * Real.exp (ℓ + A) ≤ Real.exp (ℓ + A + 2) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le]
    calc 4 * Real.exp (ℓ + A) ≤ Real.exp 2 * Real.exp (ℓ + A) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (ℓ + A + 2) := by rw [← Real.exp_add]; ring_nf
  have hYm : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul ha1 hYm (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hKm : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have hall : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha hKm (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine hall.trans (Real.exp_le_exp.2 ?_)
  have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have hAm := mul_le_mul_of_nonneg_left hA hm2
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e3 : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have e4 : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have e5 : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have e6 : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith

private lemma jetNorm_prod_pow_le {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (hne : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : jetNorm ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : jetNorm ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → jetNorm ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    jetNorm ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, jetNorm ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases hi2 : i = i₂
      · subst hi2; simpa [hw, hi1] using h2
      · simpa [hw, hi1, hi2] using h3 i hi2
  have hpt : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, hne]; ring
    · by_cases hi2 : i = i₂
      · subst hi2; simp [hw, hi1]; ring
      · simp [hw, hi1, hi2]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => hpt i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc jetNorm ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, jetNorm ℓ (Γ i ^ μ i) := jetNorm_prod_le _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => jetNorm_nonneg _ _) fun i _ =>
          (jetNorm_pow_le _ _ _).trans (pow_le_pow_left₀ (jetNorm_nonneg _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]

private lemma jetNorm_jet_le {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : NormalForm s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (hβA : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    jetNorm ℓ (N.jet i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have hjet : N.jet i = y i + aeval y (map ι (N.h i)) := by
    simp only [NormalForm.jet, normalJet, map_aeval_eq, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with hYdef
  have hY1 : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [hYdef]; linarith
  have hX : ∀ j, jetNorm ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := jetNorm_monomial_le (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := house_one_le (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact house_le_of_place _ fun w => (N.a_two w).2
    · have := N.a_le j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 hβA
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have hyj : ∀ j, jetNorm ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (jetNorm_sub_le _ _ _).trans ?_
    have h1 := (jetNorm_mul_le ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((jetNorm_C_le _ _).trans (ha j)) (hX i₁) (jetNorm_nonneg _ _) (by positivity))
    have h2 := hX j
    have hexp : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [hYdef, hexp]
    nlinarith [Real.exp_pos ℓ]
  have hh : jetNorm ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine jetNorm_aeval_le ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) hyj hY1
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.h_low i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [hjet]
  refine (jetNorm_add_le _ _ _).trans ?_
  have hYm : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ hY1 hm
  have := hyj i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]

end Bounds

private lemma constantCoeff_aeval_eq {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp

theorem shiftJetOf : ShiftJetOf := by
  intro hSR hMC F _ _ r m s i₁ i₂ ℓ β A N Φ γ hne hℓ hβ hA hinv hγ0 hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := normalJet i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with hΦ'
  have hinvF : IsInverse m Φ' G' := isInverse_map ι hinv
  have hΦ0 : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (hinvF.1 i).1
  have hG0 : ∀ i, constantCoeff (G' i) = 0 := fun i => (hinvF.1 i).2
  have hιinj : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (mem_exps_iff μ).1 hμ
  have hm2 : 2 ≤ m := by omega
  have hA0 : 0 ≤ A := by nlinarith
  have hβA : β ≤ A := by nlinarith
  obtain ⟨Γ, hRep, hΓ1, hΓ2, hΓ3⟩ := hSR F r m s i₁ i₂ ℓ β A N hne hℓ hβ hA
  have hMon : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ Deeper i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => hMC F r m i₁ i₂ Φ' G' Γ hne hinvF hRep μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → JetEq m (taylorAt s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose Pr hPr using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, normalJet_first i₁ N.a N.h N.first.1 N.first.2, map_X]
  have hΦX : ∀ i, JetEq m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (hinvF.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, Pr i ^ μ i with hQ
  set cQ := aeval Φ' (map ι (taylorAt s Q)) with hcQ
  have hcQpure : pure → cQ = 0 := by
    intro h; simp [cQ, Q, h, taylorAt]
  have hcQ1 : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → cQ.coeff ν = 1) ∧ (ν ≠ μ → ¬ Earlier i₁ i₂ ν μ → cQ.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have hΨQ : cQ = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (Pr i) ^ μ i := by
      rw [hcQ, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, Pr i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have hΨ1 : JetEq m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact jetEq_add (jetEq_refl m _) (hΦX i₁)
    have hΨ2 : ∀ i ∈ univ.erase i₁, JetEq m (Ψ (Pr i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine jetEq_pow (jetEq_trans ?_ (hΦX i)) _
      exact jetEq_aeval hΦ0 (jetEq_map ι (hPr i hi'))
    have hJ : JetEq m cQ ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [hΨQ]; exact jetEq_mul (jetEq_pow hΨ1 _) (jetEq_prod _ hΨ2)
    obtain ⟨h1, h2⟩ := coeff_shift_prod i₁ i₂ hne (ι (s i₁)) μ ν
    exact ⟨fun e => (hJ ν hν).trans (h1 e), fun e hE => (hJ ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set cW := aeval Φ' W with hcW
  have hcWc : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ Deeper i₁ i₂ ν μ →
      cW.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [hcW, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, hMon ν hν hD]
    split_ifs <;> simp
  choose zr hzr using fun ν : Fin r →₀ ℕ =>
    exists_near_multiple γ hγ0 (cW.coeff ν - (M : F) * cQ.coeff ν)
  set S := (exps r m).filter fun ν => Earlier i₁ i₂ ν μ with hS
  have hμS : μ ∉ S := fun h => not_earlier_self i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (zr ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have hzS : ∀ ν ∈ S, z.coeff ν = zr ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => hμS (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have hzμ : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hμS]
  have hzo : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (taylorAt s P) with hT
  have hTsplit : T = C (M : F) * map ι (taylorAt s Q) + map ι (taylorAt s P') := by
    simp [T, P, taylorAt]
  have hcoord : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * cQ.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : JetEq m (map ι (taylorAt s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := jetEq_map ι hP'
      rwa [map_mul, map_C, map_aeval_eq] at this
    have h2 : JetEq m (aeval Φ' (map ι (taylorAt s P'))) (C (ι γ) * map ι z) := by
      refine jetEq_trans (jetEq_aeval hΦ0 h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact jetEq_mul (jetEq_refl m _) (hinvF.2 _).1
    intro ν hν
    rw [hTsplit, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (zr ν) + (M : F) * cQ.coeff ν - cW.coeff ν := ⟨_, rfl⟩
  have he_le : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((cW.coeff ν - (M : F) * cQ.coeff ν) - (γ : F) * (zr ν : F)) := by
      rw [he]; ring
    rw [h, house_neg']; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have hEc : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have hdeeper : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ Deeper i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact not_deeper_zero i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(mem_exps_iff κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have hnotE : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ Earlier i₁ i₂ κ μ := by
    intro κ hκ hS' hp hE'
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hE'; exact hp (degree_eq_of_earlier_zero hE')
    · exact hS' (mem_filter.2 ⟨(mem_exps_iff κ).2 ⟨by omega, hκ⟩, hE'⟩)
  have hcQo : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → cQ.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [hcQpure hp, coeff_zero']
    · exact (hcQ1 hp κ hκ).2 hne' (hnotE κ hκ hS' hp)
  have hJ2 : JetEq m (aeval Φ' T) (cW + E) := by
    intro κ hκ
    rw [hcoord κ hκ, coeff_add', hEc]
    by_cases hκS : κ ∈ S
    · rw [ite_eq_left hκS, hzS κ hκS, he]; ring
    · rw [ite_eq_right hκS, add_zero, hcWc κ hκ (hdeeper κ hκ hκS)]
      by_cases hκμ : κ = μ
      · rw [ite_eq_left hκμ, hκμ, hzμ]
        by_cases hp : pure
        · rw [hcQpure hp, coeff_zero']; simp [lead, hp]; ring
        · rw [(hcQ1 hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right hκμ, hcQo κ hκ hκS hκμ, hzo κ hκS hκμ]; simp
  have hTW : JetEq m T (W + aeval G' E) := by
    have h1 : JetEq m T (aeval G' (aeval Φ' T)) := jetEq_symm (hinvF.2 T).2
    have h2 : JetEq m (aeval G' (aeval Φ' T)) (aeval G' (cW + E)) := jetEq_aeval hG0 hJ2
    have h3 : JetEq m (aeval G' (cW + E)) (W + aeval G' E) := by
      rw [map_add]; exact jetEq_add (hinvF.2 W).2 (jetEq_refl m _)
    exact jetEq_trans h1 (jetEq_trans h2 h3)
  have hcoordι : ∀ ν, ι ((aeval Φ (taylorAt s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, map_aeval_eq]
  have h0deg : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have h0S : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (mem_exps_iff _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have h0μ : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [relations, RingHom.mem_ker]
    apply hιinj
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← constantCoeff_taylorAt, ← constantCoeff_map, ← hT, ← constantCoeff_aeval_eq hΦ0,
        constantCoeff_eq]
    rw [h, hcoord 0 h0deg, hcQo 0 h0deg h0S h0μ, hzo 0 h0S h0μ]
    simp
  ·
    apply hιinj
    rw [hcoordι, hcoord μ hμm, hzμ]
    by_cases hp : pure
    · rw [hcQpure hp, coeff_zero', ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(hcQ1 hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' hE'
    have hνS : ν ∉ S := fun h => hE' (mem_filter.1 h).2
    have hνm := ((mem_exps_iff ν).1 hν).2
    apply hιinj
    rw [hcoordι, hcoord ν hνm, hcQo ν hνm hνS hne', hzo ν hνS hne']
    simp
  ·
    intro κ hκ
    have hc : (((taylorAt s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← hTW κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have hErr : jetNorm ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (jetNorm_aeval_le ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => jetNorm_jet_le N ℓ hℓ hA0 hβA (by omega) i) hK1).trans
        (error_bound hm2 hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [hEc] at hν'
        split_ifs at hν' with hνS
        · exact ((mem_exps_iff ν).1 (mem_filter.1 hνS).1).2
        · exact absurd rfl hν'
      · rw [hEc]; split_ifs
        · exact he_le ν
        · rw [house_zero']; exact (Real.exp_pos β).le
    have hLead : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (house_intCast_le M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact house_one_le
    have hPartsDef24 := jetNorm_prod_pow_le ℓ A hne μ Γ hΓ1 hΓ2 hΓ3
    have h8 : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have hMain : jetNorm ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (jetNorm_mul_le _ _ _).trans ?_
      have hL0 : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc jetNorm ℓ (C (ι ((M : 𝓞 F) * lead))) * jetNorm ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((jetNorm_C_le _ _).trans hLead) (hPartsDef24.trans ?_)
              (jetNorm_nonneg _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ jetNorm ℓ W + jetNorm ℓ (aeval G' E) :=
          add_le_add (coeff_le_jetNorm _ _ _) (coeff_le_jetNorm _ _ _)
      _ ≤ _ := add_le_add hMain hErr

theorem shiftJetOf_holds : ShiftJetOf := shiftJetOf

end AbcNumberFields.DegreeFree
