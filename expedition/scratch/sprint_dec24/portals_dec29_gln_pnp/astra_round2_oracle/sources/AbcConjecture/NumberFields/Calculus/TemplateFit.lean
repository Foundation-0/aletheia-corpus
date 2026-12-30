import AbcConjecture.NumberFields.Calculus.StepStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC


theorem nat_lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem hundred_mul_cube_le_sizeBound (k : ℕ) : 100 * k ^ 3 ≤ szC k := by
  have h1 : k ^ 3 ≤ 2 ^ (k * 3) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (nat_lt_two_pow_self k).le 3
  have h16 : 2 ^ (k + 4) = 2 ^ k * 16 := by rw [pow_add]; norm_num
  have h2 : k * 3 + 7 ≤ 2 ^ (k + 4) := by
    have := nat_lt_two_pow_self k
    rw [h16]; omega
  have h3 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := (nat_lt_two_pow_self _).le
  have h5 : 2 ^ (k * 3 + 7) ≤ szC k := by
    unfold szC; exact Nat.pow_le_pow_right (by norm_num) (h2.trans h3)
  calc 100 * k ^ 3 ≤ 2 ^ 7 * 2 ^ (k * 3) := Nat.mul_le_mul (by norm_num) h1
    _ = 2 ^ (k * 3 + 7) := by rw [← pow_add, add_comm]
    _ ≤ szC k := h5

theorem stageConst_theta_bounds (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < cC k s j ∧ 0 ≤ cC k s (j - 1) ∧ cC k s (j - 1) ≤ cC k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ thC k s ∧ thC k s ≤ cC k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * qC k) := by
    unfold qC; apply one_div_pos.mpr; nlinarith
  have hr : eC k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eC; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : cC k s j = 1 / (4 * qC k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold cC; rw [if_neg (by omega), hr]
  have hc1 : cC k s 1 = 1 / (4 * qC k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold cC; rw [if_neg (by omega), hr]
  have hcpos : 0 < cC k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hc1pos : 0 < cC k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev : 0 ≤ cC k s (j - 1) ∧ cC k s (j - 1) ≤ cC k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : cC k s (j - 1) = 1 / (4 * qC k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold cC; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : cC k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold cC; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have hth : thC k s = cC k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold thC; rw [← hr]; ring
  have hc1le : cC k s 1 ≤ cC k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [hth]; exact div_nonneg (mul_nonneg hc1pos.le hr0.le) (by norm_num)
  · rw [hth]
    have := mul_le_mul_of_nonneg_right hc1le hr0.le
    linarith

theorem key_template_inequality (K R w c e c1 th mu ga ga' S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hc10 : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hth0 : 0 ≤ th) (hth : th ≤ w / 20) (hmu : mu ≤ (1 + 2 * K) * th) (hga0 : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hga' : ga' ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * th) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * th ≤ S) :
    c * ga' + mu + th + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hR0 : 0 < R := by linarith
  have hv0 : 0 ≤ 1 / R := one_div_nonneg.mpr hR0.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hv0
    have hRv : R * (1 / R) = 1 := mul_one_div_cancel hR0.ne'
    linarith
  have hKw : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hK3w : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have F1 := mul_le_mul_of_nonneg_left hF hKw
  have F2 := mul_le_mul_of_nonneg_left hF hK3w
  have E1 : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have P1 : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hc10 hu1
  have P2 : th * (1 / K) ≤ th := mul_le_of_le_one_right hth0 hu1
  have P3 : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hc10 (mul_nonneg (by positivity) hv0)
  have P4 : 0 ≤ th * (K ^ 2 * (1 / R)) := mul_nonneg hth0 (mul_nonneg (by positivity) hv0)
  have P5 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hga0 hw
  have P6 : th * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul hth hga hga0 (by linarith)
  have P7 : K * th ≤ K * (w / 20) := mul_le_mul_of_nonneg_left hth hK0.le
  have P8 : th ≤ K * th := le_mul_of_one_le_left hth0 hK
  have P9 : 12 * K ^ 4 * w * ga' ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hga' (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have M1 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right M1 hw
  have M3 : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans M1) hw
  have M4 : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw hK3
  linarith

theorem sum_mul_max_le {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have hterm : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hG0 : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hG0
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hKKc := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => hterm f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

theorem le_sum_mul_max {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hR0 : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hKR : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hR0.le)
  have hdA : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have hterm : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hKR
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum hterm
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hKR)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hKR
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have hin : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hlow : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexp : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left hin ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hdA (by linarith)
  linarith

theorem c8f : C8f := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ dpt hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hK3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (szC k : ℝ) := by exact_mod_cast hundred_mul_cube_le_sizeBound k
  have hR0 : (0 : ℝ) < szC k := by linarith
  have hφR : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : eC k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ eC k := by rw [heC]; positivity
  have he12 : eC k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hek : eC k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) he12
  have hek0 : 0 ≤ eC k / k := div_nonneg he0 hK0.le
  have hsum_le : ∀ j, j < s → ∑ f, (g j f : ℝ) * dpt j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * dpt j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hφR (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hγle : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hsum_le j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have htq : ∀ l, ⌈(τ l + eC k / k) * (szC k : ℝ)⌉₊ < szC k := by
    intro l
    have hy0 : 0 ≤ (τ l + eC k / k) * (szC k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + eC k / k) * (szC k : ℝ) ≤ (1 / 4 + 1 / 12) * (szC k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR0.le
    have h3 : (⌈(τ l + eC k / k) * (szC k : ℝ)⌉₊ : ℝ) < szC k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * eC k) * (szC k : ℝ)⌉₊ ≤ k * k * szC k := by
    intro i
    have hγi := hγle i i.isLt
    have hγ0 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * eC k) * (szC k : ℝ) := mul_nonneg (by linarith) hR0.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * eC k) * (szC k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (szC k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hR0.le
    have h4 : (szC k : ℝ) ≤ (k : ℝ) ^ 2 * (szC k : ℝ) := le_mul_of_one_le_left hR0.le hK2
    have h3 : (⌈(γ i + 2 * eC k) * (szC k : ℝ)⌉₊ : ℝ) ≤ ((k * k * szC k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + eC k / k) * (szC k : ℝ)⌉₊, htq l⟩,
      fun i => ⟨⌈(γ i + 2 * eC k) * (szC k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (szC k : ℝ) ≤ dpt i f)), ?_, ?_, ?_⟩

  · unfold IndexFitsDatum
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + eC k / k) * (szC k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + eC k / k) * (szC k : ℝ))
      have h3 : (τ l + eC k / k + 3 / (szC k : ℝ)) * (szC k : ℝ) = (τ l + eC k / k) * (szC k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hR0.ne']
      unfold mainTowerWeight
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR0]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR0, h3]
        apply max_le <;> linarith
    · intro i
      unfold stageCutParameter
      dsimp only
      rw [le_div_iff₀ hR0]
      exact Nat.le_ceil _
  · unfold Gap
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold cutLetterExponent placeExponent gC stageCutParameter
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hc'0, hc'w, hθ0, hθw⟩ := stageConst_theta_bounds k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ cC k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : cC k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ cC k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hmu : muC k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * thC k s := by
        unfold muC
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hθ0
      have hga' : (⌈(γ ↑i + 2 * eC k) * (szC k : ℝ)⌉₊ : ℝ) / (szC k : ℝ) ≤
          γ ↑i + 2 * eC k + 1 / (szC k : ℝ) := by
        have h5 : (γ ↑i + 2 * eC k + 1 / (szC k : ℝ)) * (szC k : ℝ) =
            (γ ↑i + 2 * eC k) * (szC k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hR0.ne'
        rw [div_le_iff₀ hR0, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR0.le)).le
      refine key_template_inequality (k : ℝ) (szC k : ℝ) (cC k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (cC k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-cC k s (↑i + 1)) * h12) heC hc'0 hc'w hθ0 hθw hmu hi.2.1
        (hγle i i.isLt) hga' ?_
      refine le_sum_mul_max _ (k : ℝ) (szC k : ℝ) _ (thC k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => dpt ↑i f) hK0.le hR0 (by linarith) hθ0 hφR (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold placeExponent gC
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hc'0, -, hθ0, -⟩ := stageConst_theta_bounds k s (↑i + 1) hk (by omega) (by omega)
      have hb : cC k s (↑i + 1) - 2 * cC k s (↑i + 1 - 1) - 4 * thC k s ≤ cC k s (↑i + 1) := by linarith
      exact sum_mul_max_le _ (k : ℝ) (cC k s (↑i + 1)) _ (thC k s) (fun f => g ↑i f)
        (fun f => dpt ↑i f) hK0.le hcpos.le hb hθ0 hφR
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end AbcNumberFields.BlockC
