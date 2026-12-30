import AbcConjecture.NumberFields.Effective.Correspondence.MainStatement

noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
namespace PNum2

def nE (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def natUpperBoundA (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * nE b k + 2 * b)
def nH (b n k : ℕ) : ℕ := (3 ^ (25 + b) * nE b k ^ (b + 2)) ^ (8 * n ^ 2)
def nY (b n k : ℕ) : ℕ := 7 * n * nH b n k * b * nE b k ^ 3 * natUpperBoundA b n k ^ 2

theorem dictionaryNatBound_eq (b n k : ℕ) :
    dictionaryNatBound b n k = 100 * b * n * nE b k ^ 3 * natUpperBoundA b n k * nY b n k ^ (2 * b) + 100 := rfl

theorem nE_cast (b k : ℕ) : (nE b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold nE; push_cast; ring

theorem nAb_cast (b n k : ℕ) : (natUpperBoundA b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (nE b k : ℝ) + 2 * b) := by
  unfold natUpperBoundA; push_cast; ring

theorem cast_natConstH (b n k : ℕ) : (nH b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (nE b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold nH; push_cast; ring

theorem cast_natConstY (b n k : ℕ) : (nY b n k : ℝ) =
    7 * n * (nH b n k : ℝ) * b * (nE b k : ℝ) ^ 3 * (natUpperBoundA b n k : ℝ) ^ 2 := by
  unfold nY; push_cast; ring

theorem dictionaryNatBound_cast (b n k : ℕ) : (dictionaryNatBound b n k : ℝ) =
    100 * b * n * (nE b k : ℝ) ^ 3 * (natUpperBoundA b n k : ℝ) * (nY b n k : ℝ) ^ (2 * b) + 100 := by
  rw [dictionaryNatBound_eq]; push_cast; ring

theorem pow_rearr (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring

theorem mul_mul_mul_pow (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]

theorem eps_bound (hC : DictionaryConstantBound) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (nE b k : ℝ) * epsOf b k := by
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := nE_cast b k
  have hE0 : 0 < (nE b k : ℝ) := by rw [hE]; positivity
  generalize hCg : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have hC0 : 0 ≤ C := hc0.trans hc1
  have hk0 : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg hC0 hk0) hk0]
  have h1 : 100 * ((b:ℝ) + 1) ≤ nE b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (dictionaryConst b * k + 1) ≤ nE b k := by
    rw [hE]
    calc (k:ℝ) * (dictionaryConst b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (dictionaryConst b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 hk0])
  have heq : epsOf b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (dictionaryConst b * k + 1))) := rfl
  have hmin : 1 / (nE b k : ℝ) ≤ epsOf b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ hE0]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ hE0] at hmin; linarith

theorem a_bounds {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (hEe : 1 ≤ E * e) :
    20 ≤ aPar b n e ∧ aPar b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (aPar b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hE1e : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have hie : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have hlog : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have hlog0 : 0 ≤ Real.log (1 / e) := Real.log_nonneg hie
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have hlog30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : aPar b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have hexpL : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  generalize hLg : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA hexpL
  have hL0 : 0 ≤ L := by
    rw [← hLg]; exact add_nonneg (mul_nonneg (by positivity) hlog0) (mul_nonneg (by positivity) hlog30)
  have hLle : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left hlog3 (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← hLg]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have hm5 : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have hm2 : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt hL0]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : aPar b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hm2 (by positivity)
    calc Real.exp (aPar b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hexpL _

theorem v_bound {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hEe : 1 ≤ E * e)
    (hA20 : 20 ≤ aPar b n e) (hAAb : aPar b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(aPar b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * vPar b n e := by
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [vPar, cLow, nuPar]
  generalize hAg : aPar b n e = A at hA20 hAAb hHZ ⊢
  generalize hZg : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hA0 : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hEe)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ hA0]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := mul_mul_mul_pow _ _ _ _ b

theorem x_bound {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hEe : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (hA20 : 20 ≤ aPar b n e) (hAAb : aPar b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(aPar b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (cLow b n e * (e * nuPar b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [cLow, nuPar]
  generalize hAg : aPar b n e = A at hA20 hAAb hHZ ⊢
  generalize hZg : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hZ0 : 0 < Z := by rw [← hZg]; exact Real.exp_pos _
  have hA0 : 0 < A := by linarith
  have hAb1 : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0 : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    pow_rearr _ _ _ _ _ b
  have key2 : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, key2]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ hEe) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hEe)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ hA0]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ hbR)) (one_le_pow₀ hE)) (one_le_pow₀ hAb1)
  rw [div_le_iff₀ hD]
  have hbn : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 hbn
  linarith

end PNum2

set_option maxHeartbeats 1000000 in
open PNum2 in
theorem dictionaryNatBoundOfConstant_holds : DictionaryNatBoundOfConstant := by
  intro hC b n k hb hn hk
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have hEe := eps_bound hC hb hk
  generalize hEg : (nE b k : ℝ) = E at hEe
  have hE0 : (0:ℝ) ≤ E := by rw [← hEg]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg hE0 (sub_nonneg.2 he1)]
  obtain ⟨hA20, hAAb, hXH⟩ := a_bounds hb hn he0 he1 hEe
  have hAbc := nAb_cast b n k
  have hHc := cast_natConstH b n k
  have hYc := cast_natConstY b n k
  have hF := dictionaryNatBound_cast b n k
  rw [hEg] at hAbc hHc hYc hF
  rw [← hAbc] at hAAb
  rw [← hHc] at hXH
  generalize (natUpperBoundA b n k : ℝ) = Ab at hAAb hAbc hYc hF
  generalize (nH b n k : ℝ) = H at hXH hHc hYc
  generalize (nY b n k : ℝ) = Y at hYc hF
  generalize (dictionaryNatBound b n k : ℝ) = F at hF ⊢
  generalize he : epsOf b k = e at *
  have hA0 : 0 < aPar b n e := by linarith
  have hAb1 : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (aPar b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans hXH
  have hHZ : 1 ≤ H * Real.exp (-(aPar b n e) ^ 2 / 2) := by
    have h0 : Real.exp (aPar b n e ^ 2 / 2) * Real.exp (-(aPar b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show aPar b n e ^ 2 / 2 + -(aPar b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right hXH (Real.exp_pos _).le
  have hv := v_bound hb hn he0 hEe hA20 hAAb hHZ
  have hx := x_bound hb hn he0 hEe hE hH hA20 hAAb hHZ
  rw [← hYc] at hv hx
  have hY : 1 ≤ Y := by
    rw [hYc]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) hbR)
      (one_le_pow₀ hE)) (one_le_pow₀ hAb1)
  have hYb : 1 ≤ Y ^ b := one_le_pow₀ hY
  have hY2b : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have hbn : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le hbR hnR
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hE3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have hM0 : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbn hE3) hY2b)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbn hE2) hY2b)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hbn hE3) hAb1) hYb)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hbn hY2b)
  have hM4 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE hAb1)
  have hAbA : 1 ≤ Ab / aPar b n e := by rw [le_div_iff₀ hA0]; linarith
  have hν1 : e / aPar b n e ≤ 1 := by rw [div_le_iff₀ hA0]; linarith
  have hν0 : 0 ≤ e / aPar b n e := by positivity
  have heν1 : e * (e / aPar b n e) ≤ 1 := (mul_le_of_le_one_left hν0 he1).trans hν1
  have heν0 : 0 ≤ e * (e / aPar b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / aPar b n e) * (E * e) := one_le_mul_of_one_le_of_one_le hAbA hEe
      _ = Ab * E * (e / aPar b n e) := by ring
      _ ≤ F * (e / aPar b n e) := mul_le_mul_of_nonneg_right (by linarith) hν0
  · have hv0 : 0 ≤ vPar b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * vPar b n e := hv
      _ = (2 * Y ^ b) * (vPar b n e / 2) := by ring
      _ ≤ F * (vPar b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : sigPar b n e = max 3 (8 / (e * (e * (e / aPar b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h8 := one_le_mul_of_one_le_of_one_le hAbA (one_le_pow₀ (n := 3) hEe)
      calc (8:ℝ) ≤ 8 * ((Ab / aPar b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / aPar b n e))) := by ring
        _ ≤ F * (e * (e * (e / aPar b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : sigLarge b n e = max 2 (|rhoPar b n e + e * (e / aPar b n e)| + 2) := rfl
      have hr : rhoPar b n e = max (5 * nuPar b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (cLow b n e * (e * nuPar b n e) ^ b)))) := rfl
      have hMx0 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (cLow b n e * (e * nuPar b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [hMx0]))
          _ = _ := Real.sqrt_sq (by linarith)
      have hnu : nuPar b n e ≤ 1 := by unfold nuPar; exact hν1
      have hρ0 : 0 ≤ rhoPar b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : rhoPar b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg hρ0 heν0)]
      linarith

end AbcNumberFields.E.EffectiveCorrespondence
