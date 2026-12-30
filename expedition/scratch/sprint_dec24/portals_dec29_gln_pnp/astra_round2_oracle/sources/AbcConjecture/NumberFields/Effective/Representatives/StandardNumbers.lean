import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep.RepresentativeProofs.StandardNumbers
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep

theorem sum_exp_le {n : ℕ} {σ : Type} [Fintype σ] (J t lP : ℝ) (z : σ → ℝ)
    (hJ : 20 ≤ J) (hlog : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hlP : lP = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * lP - z α) ≤ J⁻¹ := by
  have hJ0 : 0 < J := by linarith
  have hlogJ : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0 : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have hterm : ∀ α, 2 * Real.exp (n * lP - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * lP - z α ≤ -(3 * Real.log J) := by
      rw [hlP]
      have := hz α
      nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * lP - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => hterm α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one hJ0]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 hJ0.le)
    _ = J⁻¹ := one_mul _

theorem numFam (hR : RepresentativeLaws) : NumFam := by
  obtain ⟨hFC, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := hFC S Z z π hC
  have hs := sum_exp_le (n := n) J t S.lP z hB.J_ge hB.log_le hB.t_ge.2.1 hN.lP hz hcard
  unfold Fam Lev.Most at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP hPB => ?_⟩
  obtain ⟨E, hE1, hE2⟩ := hq P hP hPB
  exact ⟨E, hE1, hE2.trans (by linarith)⟩

theorem numFam_of : NumFam_of := fun _ _ hR => numFam hR

theorem tolerance_bounds (J : ℝ) (hJ : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have hJ0 : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg hJ0.le _
  have hpow : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
  have h6 : s ^ 6 = J⁻¹ := by
    rw [hpow, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [hpow, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [hpow, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hJ
  have hhalf : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [h6] at this
    norm_num at this
    linarith
  have h24 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← h6, ← pow_mul, ← pow_add]
  have h22 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans hhalf
  rw [← h2, ← h3, h24]
  have hs2 : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h22 hs2, mul_le_mul_of_nonneg_left hhalf hs2]
  · nlinarith [mul_le_mul_of_nonneg_left hhalf hs0]

theorem htK_split {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    htK S z a = (1 + S.hL) * ∑ α, mass n S.κ (fun j => a (α, j)) * z α + S.aL * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.Rm : ℝ) ^ 2) := by
  unfold htK
  congr 1
  simp only [Heights.mass, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem mass_sum {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, mass n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [Heights.mass, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1600000 in
theorem numExistsK (hW : SetupLemmas) (hR : RepresentativeLaws) : NumExistsK := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNS⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, hEK, -, hTM, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, htr, hfano⟩ := hNS S b C J t hN hB
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht11 := hB.t_ge.2.1
  have ht20 : 20 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.b_ge
  have hResidue_embedding_map_pow : t ^ (10 * (b + 30)) ≤ J := hB.pow_b
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ ht1 (by omega)).trans hResidue_embedding_map_pow
  have hJlarge : 400 ≤ J := by nlinarith
  have hJ0 : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have htb0 : (0 : ℝ) ≤ t ^ b := by positivity
  have hL1 : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one htb0).le
  have hL0 : (0 : ℝ) ≤ S.lam := S.lam.2
  have htb1 : 1 ≤ t ^ b := one_le_pow₀ ht1
  obtain ⟨htol1, htol2⟩ := tolerance_bounds J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hh0 : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hJ0.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ hh0
  have hz' : ∀ α, z α ∈ S.sizes ∧ Sized (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have hq0 : 0 ≤ S.πL + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.πL.1; have := le_max_right π 0; linarith
  have hq1 : S.πL + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.πL.2; linarith
  have hqh : S.πL + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.ρL
  have hr : ∀ x, ⌈(a x : ℝ) * S.ρL⌉₊ + 1 ≤ ⌈t ^ 3 * (S.ρL : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.ρL : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg ht0 3) (Nat.cast_nonneg S.ρL))
    have h2 : t ^ 3 * (S.ρL : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.ρL : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.ρL : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.ρL : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ ht1 (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1 (by omega)
      _ ≤ J := hResidue_embedding_map_pow
  have htb : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have hRm : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.ρL : ℝ)⌉₊ + 1) ≤ S.Rm := by
    rw [hN.Rm]; exact Nat.le_floor (hKr.trans htb)
  have hRmJ : (S.Rm : ℝ) ^ 2 ≤ J := by
    have h1 : (S.Rm : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.Rm]; exact Nat.floor_le (Real.rpow_nonneg hJ0.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.Rm := by exact_mod_cast S.one_le
    calc (S.Rm : ℝ) ^ 2 ≤ (S.Rm : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, hFin, hLab, hD, hRep⟩ := hEK S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr hRm hqh
  have hhL : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq0 : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one hsq0).2 hsq
  have h3s0 : 0 ≤ 3 / √t := by positivity
  have hκ0 := S.κ_nonneg
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.kap.2.1.trans hN.kap.2.2.2
  set L : ℝ := (S.lam : ℝ) with hLdef
  set M : ℝ := ∑ α, mass n S.κ (fun j => a (α, j)) * z α with hMdef
  have hsplit := htK_split S z a
  rw [← hMdef, hhL] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht1 hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ htb0 hL1 2
  have haL : S.aL * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.aL * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.aL.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.Rm : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.Rm : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have hR0 : (0 : ℝ) ≤ (S.Rm : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ hR0
      have := mul_le_mul_of_nonneg_left hRmJ (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.Rm : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have hsmall : S.aL * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.Rm : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h9 : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ ht1 (by norm_num)
    have hX0 : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have hJm := mul_le_mul_of_nonneg_right this hJ0.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have e3 : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have hhtK : htK S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [hMdef, mass_sum]
    have hterm : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤
        (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have hz0 : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 hz0 (by positivity)
      exact mul_le_mul hj hκ hκ0 ht0
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := Finset.sum_le_sum fun x _ => hterm x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have hL22 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ hL0 (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ ht1 (by omega)).trans hResidue_embedding_map_pow
  have hhtK2 : htK S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ ht1)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have ht3 : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) ht20 3
        norm_num at this; linarith
      have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J = (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have hL2' : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left hL22 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have q1 := mul_le_mul_of_nonneg_left ht4 (sq_nonneg (t ^ b))
        have q2 := mul_le_mul_of_nonneg_right ht3 hA
        linarith
      have := mul_le_mul_of_nonneg_right (hL2'.trans this) hJ0.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 hJ0.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hJlarge (mul_self_nonneg J)
      nlinarith [mul_self_nonneg J]
    linarith
  refine ⟨y, hFin, hLab.mono (Nat.le_floor hKr), ⟨hFin, hLab.mono hRm, ?_⟩, hD.trans hhtK, ?_⟩
  · rw [hN.Dm]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine hTM S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ hRep ?_ le_rfl ?_
    ·
      have hf := hfano _ hq0 hq1
      have heL := hN.eL
      have htr3 : S.tr ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        linarith
      have hK5 : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.tr) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.tr) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) ht20
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ ht1 (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right ht20 this
        linarith
      set Sa : ℝ := ∑ x, (a x : ℝ) with hSa
      calc Sa * (S.eL + S.fano (S.πL + max π 0 + J ^ (-1 / 3 : ℝ))) + (Fintype.card (σ × Fin n) : ℝ) * (2 + S.tr)
          ≤ Sa * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add heL hf) ha0) hK5
        _ = 4 * Sa * L / t ^ 3 + Sa * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * Sa * L / t ^ 3 + Sa * L * (1 / t ^ 4) + L / t ^ 4 :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hL0))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + Sa) / t ^ 4) := by
            rw [← Finset.sum_div, ← hSa]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hhtK2 this
      linarith

theorem numExistsK_of : NumExistsK_of := fun _ hW hR => numExistsK hW hR

end AbcNumberFields.E.Rep.RepresentativeProofs.StandardNumbers
