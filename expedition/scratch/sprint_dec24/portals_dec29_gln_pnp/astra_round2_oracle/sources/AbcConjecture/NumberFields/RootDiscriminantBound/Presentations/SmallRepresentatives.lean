import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag
import AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetNormBounds

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module MvPolynomial SmallRepresentativesFacts

theorem smallRepresentativesOf : SmallRepresentativesOf := by
  intro hcurve F _ _ r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  obtain ⟨x, hx, hx12, hxh⟩ := hcurve F r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hL0 : low F r 0 = ⊤ := by simp [low]
    refine ⟨0, ⟨by simp [hL0], by simp [hL0], fun i _ => by simp [hL0]⟩, ?_, ?_, fun i _ => ?_⟩ <;>
      simp only [Pi.zero_apply, jetNorm_zero] <;> positivity
  have hr : 1 ≤ r := by have := i₁.isLt; omega
  obtain ⟨a, hai⟩ : ∃ a : Fin r → F, ∀ j, a j = ((N.a j : 𝓞 F) : F) := ⟨_, fun j => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin r → MvPolynomial (Fin r) F,
      ∀ i, H i = map (algebraMap (𝓞 F) F) (N.h i) := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin r) F), I = Ideal.span (N.jet '' {i₁}ᶜ) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Ideal (MvPolynomial (Fin r) F), L = low F r m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → MvPolynomial (Fin r) F,
      ∀ j, δ j = X j - C (a j) * X i₁ - x j := ⟨_, fun j => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → Fin r → MvPolynomial (Fin r) F,
      ∀ i j, e i j = aeval x (pderiv j (H i)) := ⟨_, fun i j => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin r → MvPolynomial (Fin r) F,
      ∀ j, k j = X j - x j - C (a j) * x i₁ := ⟨_, fun j => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : MvPolynomial (Fin r) F, w = X i₁ - x i₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin r → MvPolynomial (Fin r) F,
      ∀ i, T i = δ i + ∑ j, e i j * δ j := ⟨_, fun i => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin r → MvPolynomial (Fin r) F,
      ∀ i, S i = C (a i) + ∑ j, e i j * C (a j) := ⟨_, fun i => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : MvPolynomial (Fin r) F, ε = ∑ j, e i₂ j * C (a j * (a i₂)⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin r) F,
      u = C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin r → MvPolynomial (Fin r) F, ∀ i, q i = S i * u := ⟨_, fun i => rfl⟩
  have hjet : ∀ i, N.jet i = (X i - C (a i) * X i₁) +
      aeval (fun j => X j - C (a j) * X i₁) (H i) := by
    intro i; rw [jet_eq N i, hH i]; simp only [hai]
  have hδmem : ∀ j, δ j ∈ I ⊔ L := by
    intro j; rw [hδ j, hI, hL, hai]; exact (hx j).2.2
  have hk2 : k i₂ = 0 := by
    rw [hk i₂, hai]; linear_combination (-1 : MvPolynomial (Fin r) F) * hx12
  have hδk : ∀ j, δ j = k j - C (a j) * w := by
    intro j; rw [hδ j, hk j, hw]; ring
  have hH1 : H i₁ = 0 := by rw [hH i₁, N.first.2, map_zero]
  have hpt : (fun j => X j - C (a j) * X i₁) = x + δ := by
    funext j; rw [Pi.add_apply, hδ j]; ring
  have hGT : ∀ i, i ≠ i₁ → N.jet i - T i ∈ I ^ 2 ⊔ L := by
    intro i hi
    have h1 : x i + aeval x (H i) ∈ L := by rw [hL, hH i]; exact hxh i hi
    have h2 : aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j ∈
        Ideal.span (Set.range δ) ^ 2 := by
      simp only [he]; exact taylor_mem (H i) x δ
    have h3 : Ideal.span (Set.range δ) ^ 2 ≤ I ^ 2 ⊔ L :=
      (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hδmem)) 2).trans
        (sup_sq_le I L)
    have h4 : N.jet i - T i = (x i + aeval x (H i)) +
        (aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j) := by
      rw [hjet i, hpt, hT i, hδ i]; ring
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) (h3 h2)
  have hxX : ∀ j, x j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => mem_span_X_of_constantCoeff _ (hx j).2.1
  have hH2 : ∀ i (μ : Fin r →₀ ℕ), μ.degree < 2 → (H i).coeff μ = 0 := by
    intro i μ hμ; rw [hH i, coeff_map, (N.h_low i).1 μ hμ]; simp
  have hHm : ∀ i (μ : Fin r →₀ ℕ), m ≤ μ.degree → (H i).coeff μ = 0 := by
    intro i μ hμ
    rw [hH i, coeff_map]
    by_contra hne
    have hmem : μ ∈ (N.h i).support := mem_support_iff.mpr (fun h0 => hne (by rw [h0, map_zero]))
    have h5 := le_totalDegree hmem
    have h6 := (N.h_low i).2
    have h7 : μ.degree = μ.sum fun _ e => e := rfl
    omega
  have hHc : ∀ i μ, house ((H i).coeff μ) ≤ Real.exp β := by
    intro i μ; rw [hH i, coeff_map]; exact N.h_le i μ
  have heX : ∀ i j, e i j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    intro i j; rw [he i j]; exact aeval_mem_span_X x hxX _ (pderiv_mem_span_X _ (hH2 i) j)
  have hεX : ε ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    rw [hε]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (heX i₂ j)
  have hεL : (-ε) ^ m ∈ L := by
    rw [hL]; exact Ideal.pow_mem_pow (neg_mem hεX) m
  have ha2 : a i₂ ≠ 0 := by
    rw [hai]; exact ne_zero_of_places _ (Real.exp A) (Real.exp_pos A) fun w => (N.a_two w).1
  have hS2 : S i₂ = C (a i₂) * (1 + ε) := by
    rw [hS i₂, hε, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← C_mul]
    congr 2
    rw [mul_left_comm, mul_inv_cancel₀ ha2, mul_one]
  have hSu : S i₂ * u = 1 - (-ε) ^ m := by
    rw [hS2, hu]
    have hC : C (a i₂) * C (a i₂)⁻¹ = (1 : MvPolynomial (Fin r) F) := by
      rw [← C_mul, mul_inv_cancel₀ ha2, C_1]
    have hg := geom_sum_mul (-ε) m
    linear_combination ((1 + ε) * ∑ n ∈ Finset.range m, (-ε) ^ n) * hC - hg
  have hTk : ∀ i, T i = k i + ∑ j, e i j * k j - S i * w := by
    intro i
    have hsum : ∑ j, e i j * δ j = ∑ j, e i j * k j - (∑ j, e i j * C (a j)) * w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hδk j]; ring
    rw [hT i, hsum, hS i, hδk i]; ring
  have hsum2 : ∀ i, ∑ j, (e i j - q i * e i₂ j) * k j =
      ∑ j, e i j * k j - q i * ∑ j, e i₂ j * k j := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨Γ, hΓ1, hΓ2, hΓ⟩ : ∃ Γ : Fin r → MvPolynomial (Fin r) F, Γ i₁ = x i₁ ∧ Γ i₂ = T i₂ ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → Γ i = k i + ∑ j, (e i j - q i * e i₂ j) * k j :=
    ⟨fun i => if i = i₁ then x i₁ else if i = i₂ then T i₂ else
      k i + ∑ j, (e i j - q i * e i₂ j) * k j, by simp, by simp [h12.symm],
      fun i h1 h2 => by simp [h1, h2]⟩
  have hJ : I ^ 2 ⊔ L ≤ I ^ 2 ⊔ Ideal.span {N.jet i₂} ⊔ L :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) ^ (r + 1) * Real.exp β * t := ⟨_, rfl⟩
  obtain ⟨ht1, htE, hβt, hrρ, hβA, hA4, hβA'⟩ := numeric_facts m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at ht1 htE hβt hrρ
  rw [← hρ] at hrρ
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hE0 : 0 ≤ Real.exp ℓ := (Real.exp_pos ℓ).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hAA : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hAt : Real.exp A * t = 2 * Real.exp ℓ := by
    rw [ht, mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hxn : ∀ j, jetNorm ℓ (x j) ≤ t := fun j => by rw [ht]; exact (hx j).1
  have hha : ∀ j, house (a j) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · rw [hj, hai]; exact house_le_of_places _ _ fun w => (N.a_two w).2
    · rw [hai]; exact (N.a_le j hj).trans (by linarith [Real.exp_pos A])
  have hha' : ∀ j, j ≠ i₂ → house (a j) ≤ Real.exp β := fun j hj => by
    rw [hai]; exact N.a_le j hj
  have hinv : house (a i₂)⁻¹ ≤ Real.exp (-A) := by
    rw [hai, Real.exp_neg]
    exact house_inv_le_of_places _ _ (Real.exp_pos A) fun w => (N.a_two w).1
  have hen : ∀ i j, jetNorm ℓ (e i j) ≤ ρ := by
    intro i j; rw [he i j, hρ]
    exact jetNorm_aeval_pderiv_le ℓ β t m x (H i) j ht0 ht1 hxn (hH2 i) (hHm i) (hHc i)
  have hδn : ∀ j, jetNorm ℓ (δ j) ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by
    intro j; rw [hδ j]
    have h1 := jetNorm_sub_le ℓ (X j - C (a j) * X i₁) (x j)
    have h2 := jetNorm_sub_le ℓ (X j) (C (a j) * X i₁)
    have h3 := jetNorm_mul_le ℓ (C (a j)) (X i₁)
    rw [jetNorm_X] at h2; rw [jetNorm_C, jetNorm_X] at h3
    have h4 := mul_le_mul_of_nonneg_right (hha j) hE0
    linarith [hxn j]
  have hkn : ∀ j, jetNorm ℓ (k j) ≤ Real.exp ℓ + t + house (a j) * t := by
    intro j; rw [hk j]
    have h1 := jetNorm_sub_le ℓ (X j - x j) (C (a j) * x i₁)
    have h2 := jetNorm_sub_le ℓ (X j) (x j)
    have h3 := jetNorm_mul_le ℓ (C (a j)) (x i₁)
    rw [jetNorm_X] at h2; rw [jetNorm_C] at h3
    have h4 := mul_le_mul_of_nonneg_left (hxn i₁) (house_nonneg (a j))
    linarith [hxn j]
  have hkn' : ∀ j, jetNorm ℓ (k j) ≤ 8 * Real.exp ℓ := by
    intro j
    have h1 := mul_le_mul_of_nonneg_right (hha j) ht0
    have h2 : 3 * Real.exp A * t = 6 * Real.exp ℓ := by rw [mul_assoc, hAt]; ring
    linarith [hkn j]
  have hεn : jetNorm ℓ ε ≤ 3 * r * ρ := by
    rw [hε]
    have h : ∀ j, jetNorm ℓ (e i₂ j * C (a j * (a i₂)⁻¹)) ≤ ρ * 3 := by
      intro j
      refine (jetNorm_mul_le ℓ _ _).trans ?_
      rw [jetNorm_C]
      have h1 : house (a j * (a i₂)⁻¹) ≤ 3 := by
        refine (house_mul_le _ _).trans ?_
        calc house (a j) * house (a i₂)⁻¹ ≤ (3 * Real.exp A) * Real.exp (-A) :=
              mul_le_mul (hha j) hinv (house_nonneg _) (by positivity)
          _ = 3 := by rw [mul_assoc, hAA, mul_one]
      exact mul_le_mul (hen i₂ j) h1 (house_nonneg _) hρ0
    calc _ ≤ ∑ j : Fin r, ρ * 3 := (jetNorm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => h j)
      _ = 3 * r * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hun : jetNorm ℓ u ≤ 2 * Real.exp (-A) := by
    rw [hu]
    have hz0 : 0 ≤ jetNorm ℓ ε := jetNorm_nonneg ℓ ε
    have hz1 : jetNorm ℓ ε ≤ 1 / 2 := by linarith
    have hg : ∑ n ∈ Finset.range m, jetNorm ℓ ε ^ n ≤ 2 := by
      have h := geom_sum_mul (jetNorm ℓ ε) m
      have hs : 0 ≤ ∑ n ∈ Finset.range m, jetNorm ℓ ε ^ n :=
        Finset.sum_nonneg fun n _ => pow_nonneg hz0 n
      have hp : 0 ≤ jetNorm ℓ ε ^ m := pow_nonneg hz0 m
      nlinarith
    calc jetNorm ℓ (C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n)
        ≤ jetNorm ℓ (C (a i₂)⁻¹) * jetNorm ℓ (∑ n ∈ Finset.range m, (-ε) ^ n) :=
          jetNorm_mul_le ℓ _ _
      _ ≤ Real.exp (-A) * 2 := by
          rw [jetNorm_C]
          refine mul_le_mul hinv ?_ (jetNorm_nonneg ℓ _) (by positivity)
          refine (jetNorm_sum_le ℓ _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hg)
          rw [← jetNorm_neg ℓ ε]
          exact jetNorm_pow_le ℓ _ n
      _ = 2 * Real.exp (-A) := by ring
  have hSn : ∀ i, i ≠ i₂ → jetNorm ℓ (S i) ≤ Real.exp β + r * ρ * (3 * Real.exp A) := by
    intro i hi; rw [hS i]
    have h1 := jetNorm_add_le ℓ (C (a i)) (∑ j, e i j * C (a j))
    rw [jetNorm_C] at h1
    have h2 : jetNorm ℓ (∑ j, e i j * C (a j)) ≤ ∑ j : Fin r, ρ * (3 * Real.exp A) :=
      (jetNorm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => (jetNorm_mul_le ℓ _ _).trans
        (by rw [jetNorm_C]; exact mul_le_mul (hen i j) (hha j) (house_nonneg _) hρ0))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := hha' i hi
    linarith
  have hqn : ∀ i, i ≠ i₂ → jetNorm ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := jetNorm_mul_le ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) hun (jetNorm_nonneg ℓ _) (by positivity)
    have h3 : (Real.exp β + r * ρ * (3 * Real.exp A)) * (2 * Real.exp (-A)) =
        2 * (Real.exp β * Real.exp (-A)) + 6 * (r * ρ) * (Real.exp A * Real.exp (-A)) := by ring
    rw [h3, hAA] at h2
    linarith
  have hTn : jetNorm ℓ (T i₂) ≤ 8 * Real.exp (ℓ + A) := by
    rw [hT i₂]
    have h1 := jetNorm_add_le ℓ (δ i₂) (∑ j, e i₂ j * δ j)
    have h2 : jetNorm ℓ (∑ j, e i₂ j * δ j) ≤
        ∑ j : Fin r, ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) :=
      (jetNorm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => (jetNorm_mul_le ℓ _ _).trans
        (mul_le_mul (hen i₂ j) (hδn j) (jetNorm_nonneg ℓ _) hρ0))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hD : Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t ≤ 4 * (Real.exp A * Real.exp ℓ) := by
      nlinarith [mul_le_mul_of_nonneg_right hA4 hE0]
    have hD0 : 0 ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by positivity
    have h3 : (r : ℝ) * (ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t)) ≤
        (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) := by
      have := mul_le_mul_of_nonneg_right hrρ hD0
      nlinarith
    rw [Real.exp_add]
    linarith [hδn i₂]
  have hΓn : ∀ i, i ≠ i₁ → i ≠ i₂ → jetNorm ℓ (Γ i) ≤ 8 * Real.exp ℓ := by
    intro i hi1 hi2
    rw [hΓ i hi1 hi2]
    have h1 := jetNorm_add_le ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, jetNorm ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := jetNorm_sub_le ℓ (e i j) (q i * e i₂ j)
      have h5 := jetNorm_mul_le ℓ (q i) (e i₂ j)
      have h6 := mul_le_mul (hqn i hi2) (hen i₂ j) (jetNorm_nonneg ℓ _) zero_le_one
      linarith [hen i j]
    have h2 : jetNorm ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (jetNorm_sum_le ℓ _ _).trans (Finset.sum_le_sum fun j _ => (jetNorm_mul_le ℓ _ _).trans
        (mul_le_mul (hc j) (hkn' j) (jetNorm_nonneg ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := hkn i
    have h4 := mul_le_mul_of_nonneg_right (hha' i hi2) ht0
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right hrρ hE0
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.jet i₁ = -δ i₁ := by
        rw [hΓ1, hjet i₁, hH1, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (hδmem i₁)
    · rw [hΓ2, ← neg_sub]; exact neg_mem (hGT i₂ h12.symm)
    · by_cases hi2 : i = i₂
      · rw [hi2, hΓ2, ← neg_sub]; exact hJ (neg_mem (hGT i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, hSu]; ring
        have hid : Γ i - N.jet i = -(N.jet i - T i) + q i * (N.jet i₂ - T i₂) - q i * N.jet i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi hi2, hsum2 i]
          linear_combination (-1 : MvPolynomial (Fin r) F) * hTk i + q i * hTk i₂ + q i * hk2 +
            w * hq'
        rw [hid]
        refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (hJ (neg_mem (hGT i hi)))
          (hJ (Ideal.mul_mem_left _ _ (hGT i₂ h12.symm)))) (Ideal.mem_sup_left
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hεL)))
  · rw [hΓ1]; linarith [hxn i₁]
  · rw [hΓ2]; exact hTn
  · intro i hi
    by_cases hi1 : i = i₁
    · rw [hi1, hΓ1]; linarith [hxn i₁]
    · exact hΓn i hi1 hi


end AbcNumberFields.DegreeFree
