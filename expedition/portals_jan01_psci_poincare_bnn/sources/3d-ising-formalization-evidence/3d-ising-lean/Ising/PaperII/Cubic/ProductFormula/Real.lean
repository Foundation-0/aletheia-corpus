import Ising.PaperII.Cubic.ProductFormula.Definitions
import Ising.PaperII.Cubic.BoundaryRecursion.Limit

/-!
# The uniform real error of `f̂_L` and the real product identity (stage AE)

`manuscript/cubic_ising_ams.tex`, the real part of Theorem 5.2 (`bulk:accelerated`,
eq. `bulk:accelerated-error`, tex 919-924, 951-996) and of Theorem 5.3 (`bulk:product`,
tex 1035-1046, 1074-1080). Throughout `t ∈ [0, 1]³`, where `P^□_L(t) ≥ 1` (stage AD).

* `cubAE_fhatR_eq`: `f̂_L = -f_L/21 + 14 f_{2L}/21 - 56 f_{4L}/21 + 64 f_{8L}/21` (tex 928-934).
* `cubAE_abs_phi3_sub_fhatR`: `|φ₃(t) - f̂_L(t)| ≤ 47 A(t) / (168 L)` for `L ≥ 1`. The proof is
  the paper's: with `δ_k = f_{2^{k+1}L} - f_{2^k L}`,
  `φ₃ - f̂_L = -δ₀/21 + 13δ₁/21 - 43δ₂/21 + (φ₃ - f_{8L})`, and stage AD gives
  `0 ≤ δ_k ≤ A/(2^{k+1} L)` and `0 ≤ φ₃ - f_{8L} ≤ A/(8L)` (the tail `Σ_{k ≥ 3} δ_k`).
* `cubAE_B0R_eq`, `cubAE_TR_eq`: `B₀(t) = exp f̂_1(t)`, `T_m(t) = exp (f̂_{2L}(t) - f̂_L(t))`;
  `cubAE_G3MR_eq`: `𝒢_{3,M}(t) = exp f̂_{2^M}(t)`.
* `cubAE_abs_log_G3R_sub`: `|log 𝒢₃^r - log 𝒢_{3,M}| ≤ 47 A / (168 · 2^M)`.
* `cubAE_tendstoUniformlyOn_G3MR`: the real partial products converge to `𝒢₃^r = exp φ₃`
  uniformly on `[0, 1]³`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

variable {t : Fin 3 → ℝ}

/-! ### Values of the cube polynomials -/

/-- `P^□_L(t) ≥ 1` on `[0, 1]³`. -/
theorem cubAE_one_le_Pval (L : ℕ) (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) : 1 ≤ cubAE_Pval L t := by
  rw [cubAE_Pval]
  exact cubAD_one_le_P L ht

/-- `P^□_L(t) > 0` on `[0, 1]³`. -/
theorem cubAE_Pval_pos (L : ℕ) (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) : 0 < cubAE_Pval L t :=
  zero_lt_one.trans_le (cubAE_one_le_Pval L ht)

/-- `log P^□_N(t) = N³ f_N(t)` for `N ≠ 0`. -/
theorem cubAE_log_Pval (N : ℕ) (hN : N ≠ 0) (t : Fin 3 → ℝ) :
    Real.log (cubAE_Pval N t) = (N : ℝ) ^ 3 * cubAD_f N t := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [cubAD_f, cubAE_Pval]
  field_simp

/-- `0 ≤ φ₃(t) ≤ 3 log 2` on `[0, 1]³` (tex 1077). -/
theorem cubAE_phi3_mem (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    0 ≤ cubAD_phi3 t ∧ cubAD_phi3 t ≤ 3 * Real.log 2 := by
  obtain ⟨h1, h2, -⟩ := cubAD_phi3_error 1 le_rfl ht
  have hf : cubAD_f 1 t = 0 := by simp [cubAD_f, cubAD_re_P_one]
  rw [hf, sub_zero] at h1 h2
  rw [Nat.cast_one, div_one] at h2
  exact ⟨h1, h2.trans (cubAD_A_le ht)⟩

/-! ### Theorem 5.2, real part -/

/-- `f̂_L` in terms of `f_L = L⁻³ log P^□_L` (tex 928-934):
`f̂_L = -f_L/21 + 14 f_{2L}/21 - 56 f_{4L}/21 + 64 f_{8L}/21` for `L ≠ 0`. -/
theorem cubAE_fhatR_eq {L : ℕ} (hL : L ≠ 0) (t : Fin 3 → ℝ) :
    cubAE_fhatR L t = -(1 / 21) * cubAD_f L t + 14 / 21 * cubAD_f (2 * L) t -
      56 / 21 * cubAD_f (4 * L) t + 64 / 21 * cubAD_f (8 * L) t := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  rw [cubAE_fhatR, cubAE_log_Pval L hL, cubAE_log_Pval (2 * L) (by omega),
    cubAE_log_Pval (4 * L) (by omega), cubAE_log_Pval (8 * L) (by omega)]
  push_cast
  field_simp
  ring

/-- **Theorem 5.2, real part** (eq. `bulk:accelerated-error`, tex 919-924): for every `L ≥ 1`
and `t ∈ [0, 1]³`, `|φ₃(t) - f̂_L(t)| ≤ 47 A(t) / (168 L)`. -/
theorem cubAE_abs_phi3_sub_fhatR (L : ℕ) (hL : 1 ≤ L) (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    |cubAD_phi3 t - cubAE_fhatR L t| ≤ 47 * cubAD_A t / (168 * L) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  obtain ⟨h0a, h0b⟩ := cubAD_increment L hL ht
  obtain ⟨h1a, h1b⟩ := cubAD_increment (2 * L) (by omega) ht
  obtain ⟨h2a, h2b⟩ := cubAD_increment (4 * L) (by omega) ht
  obtain ⟨h3a, h3b, -⟩ := cubAD_phi3_error (8 * L) (by omega) ht
  rw [show 2 * (2 * L) = 4 * L by ring] at h1a h1b
  rw [show 2 * (4 * L) = 8 * L by ring] at h2a h2b
  push_cast at h1b h2b h3b
  have e0 : cubAD_A t / (2 * L) = cubAD_A t / L / 2 := by field_simp
  have e1 : cubAD_A t / (2 * (2 * L)) = cubAD_A t / L / 4 := by field_simp; ring
  have e2 : cubAD_A t / (2 * (4 * L)) = cubAD_A t / L / 8 := by field_simp; ring
  have e3 : cubAD_A t / (8 * L) = cubAD_A t / L / 8 := by field_simp
  have e : 47 * cubAD_A t / (168 * L) = 47 / 168 * (cubAD_A t / L) := by field_simp
  rw [e0] at h0b
  rw [e1] at h1b
  rw [e2] at h2b
  rw [e3] at h3b
  rw [cubAE_fhatR_eq (by omega), e, abs_le]
  constructor <;> linarith

/-! ### The real factors -/

/-- A quotient `a^i b^j c / (d^l e^n)` of positive reals is positive. -/
theorem cubAE_quot_pos {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (i j l n : ℕ) : 0 < a ^ i * b ^ j * c / (d ^ l * e ^ n) := by
  positivity

/-- Real powers of the quotient `a^i b^j c / (d^l e^n)` of positive reals:
`(a^i b^j c / (d^l e^n))^y = exp ((i log a + j log b + log c - (l log d + n log e)) y)`. -/
theorem cubAE_rpow_quot {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (i j l n : ℕ) (y : ℝ) :
    (a ^ i * b ^ j * c / (d ^ l * e ^ n)) ^ y = Real.exp ((i * Real.log a +
      j * Real.log b + Real.log c - (l * Real.log d + n * Real.log e)) * y) := by
  rw [Real.rpow_def_of_pos (cubAE_quot_pos ha hb hc hd he i j l n),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hc.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

/-- Real powers of the quotient `c b^j / (d^l e^n)` of positive reals:
`(c b^j / (d^l e^n))^y = exp ((log c + j log b - (l log d + n log e)) y)`. -/
theorem cubAE_rpow_quot_one {b c d e : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (j l n : ℕ) (y : ℝ) :
    (c * b ^ j / (d ^ l * e ^ n)) ^ y = Real.exp ((Real.log c + j * Real.log b -
      (l * Real.log d + n * Real.log e)) * y) := by
  have h := cubAE_rpow_quot hc hb hc hd he 0 j l n y
  rw [pow_zero, one_mul, mul_comm (b ^ j) c] at h
  rw [h, Nat.cast_zero, zero_mul, zero_add, add_comm (j * Real.log b)]

/-- The base of the real power `B₀(t)` is positive on `[0, 1]³` (tex 1016-1017). -/
theorem cubAE_B0R_base_pos (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    0 < cubAE_Pval 8 t * cubAE_Pval 2 t ^ 14 / (cubAE_Pval 4 t ^ 7 * cubAE_Pval 1 t ^ 8) := by
  have h := cubAE_quot_pos (cubAE_Pval_pos 8 ht) (cubAE_Pval_pos 2 ht) (cubAE_Pval_pos 8 ht)
    (cubAE_Pval_pos 4 ht) (cubAE_Pval_pos 1 ht) 0 14 7 8
  rwa [pow_zero, one_mul, mul_comm] at h

/-- The base of the real power `T_m(t)` is positive on `[0, 1]³` (tex 1016-1017). -/
theorem cubAE_TR_base_pos (m : ℕ) (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    0 < cubAE_Pval (2 ^ m) t ^ 64 * cubAE_Pval (4 * 2 ^ m) t ^ 70 * cubAE_Pval (16 * 2 ^ m) t /
      (cubAE_Pval (2 * 2 ^ m) t ^ 120 * cubAE_Pval (8 * 2 ^ m) t ^ 15) := by
  have h1 := cubAE_Pval_pos (2 ^ m) ht
  have h4 := cubAE_Pval_pos (4 * 2 ^ m) ht
  have h16 := cubAE_Pval_pos (16 * 2 ^ m) ht
  have h2 := cubAE_Pval_pos (2 * 2 ^ m) ht
  have h8 := cubAE_Pval_pos (8 * 2 ^ m) ht
  positivity

/-- The real factor `B₀(t) = exp f̂_1(t)` on `[0, 1]³` (tex 1050, 1074). -/
theorem cubAE_B0R_eq (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    cubAE_B0R t = Real.exp (cubAE_fhatR 1 t) := by
  rw [cubAE_B0R, cubAE_rpow_quot_one (cubAE_Pval_pos 2 ht) (cubAE_Pval_pos 8 ht)
    (cubAE_Pval_pos 4 ht) (cubAE_Pval_pos 1 ht), cubAE_fhatR]
  simp only [Nat.cast_one, one_pow, mul_one]
  congr 1
  push_cast
  ring

/-- The real factor `T_m(t) = exp (f̂_{2L}(t) - f̂_L(t))`, `L = 2^m`, on `[0, 1]³`
(tex 1051-1060, 1074). -/
theorem cubAE_TR_eq (m : ℕ) (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    cubAE_TR m t = Real.exp (cubAE_fhatR (2 ^ (m + 1)) t - cubAE_fhatR (2 ^ m) t) := by
  have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [cubAE_TR, cubAE_rpow_quot (cubAE_Pval_pos _ ht) (cubAE_Pval_pos _ ht)
      (cubAE_Pval_pos _ ht) (cubAE_Pval_pos _ ht) (cubAE_Pval_pos _ ht),
    cubAE_fhatR, cubAE_fhatR, show 2 ^ (m + 1) = 2 * 2 ^ m by ring,
    show 2 * (2 * 2 ^ m) = 4 * 2 ^ m by ring, show 4 * (2 * 2 ^ m) = 8 * 2 ^ m by ring,
    show 8 * (2 * 2 ^ m) = 16 * 2 ^ m by ring]
  congr 1
  push_cast
  field_simp
  ring

/-- The real partial products telescope: `𝒢_{3,M}(t) = exp f̂_{2^M}(t)` on `[0, 1]³`
(eq. `bulk:product-error`, first part, for real powers; tex 1074). -/
theorem cubAE_G3MR_eq (M : ℕ) (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    cubAE_G3MR M t = Real.exp (cubAE_fhatR (2 ^ M) t) := by
  induction M with
  | zero =>
    rw [cubAE_G3MR, Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, cubAE_B0R_eq ht]
  | succ M ih =>
    rw [cubAE_G3MR, Finset.prod_range_succ, ← mul_assoc, ← cubAE_G3MR, ih, cubAE_TR_eq M ht,
      ← Real.exp_add, add_sub_cancel]

/-- **Eq. `bulk:product-error`, real part** (tex 1041-1046):
`|log 𝒢₃^r(t) - log 𝒢_{3,M}(t)| ≤ 47 A(t) / (168 · 2^M)` on `[0, 1]³`. -/
theorem cubAE_abs_log_G3R_sub (M : ℕ) (ht : t ∈ Set.Icc (0 : Fin 3 → ℝ) 1) :
    |Real.log (cubAE_G3R t) - Real.log (cubAE_G3MR M t)| ≤
      47 * cubAD_A t / (168 * (2 : ℝ) ^ M) := by
  rw [cubAE_G3R, cubAE_G3MR_eq M ht, Real.log_exp, Real.log_exp]
  have h := cubAE_abs_phi3_sub_fhatR (2 ^ M) Nat.one_le_two_pow ht
  push_cast at h
  exact h

/-- **Uniform convergence of the real product** (Theorem 5.3, tex 1035-1036, 1076-1080): the
real partial products `B₀(t) ∏_{m<M} T_m(t)` converge to `𝒢₃^r(t) = exp φ₃(t)` uniformly on
`[0, 1]³`. -/
theorem cubAE_tendstoUniformlyOn_G3MR :
    TendstoUniformlyOn cubAE_G3MR cubAE_G3R atTop (Set.Icc (0 : Fin 3 → ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlog : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    linarith
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℝ := 2 * Real.exp (3 * Real.log 2) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (K / ε) (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop N] with M hM t ht
  have h2M : (2 : ℝ) ^ N ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hM
  have h2M0 : (0 : ℝ) < 2 ^ M := by positivity
  have hA := cubAD_A_le ht
  have hA0 := cubAD_A_nonneg ht
  obtain ⟨hφ0, hφ1⟩ := cubAE_phi3_mem ht
  have hb := cubAE_abs_phi3_sub_fhatR (2 ^ M) Nat.one_le_two_pow ht
  push_cast at hb
  -- the error `x = f̂ - φ₃` satisfies `|x| ≤ 1 / 2^M ≤ 1`
  set x := cubAE_fhatR (2 ^ M) t - cubAD_phi3 t with hx
  have hx1 : |x| ≤ 1 / 2 ^ M := by
    rw [hx, abs_sub_comm]
    refine hb.trans ?_
    rw [div_le_div_iff₀ (by positivity) h2M0]
    nlinarith
  have hx2 : |x| ≤ 1 := hx1.trans (by
    rw [div_le_one h2M0]
    exact one_le_pow₀ (by norm_num))
  rw [cubAE_G3MR_eq M ht, cubAE_G3R, Real.dist_eq,
    show cubAE_fhatR (2 ^ M) t = cubAD_phi3 t + x by rw [hx]; ring, Real.exp_add,
    ← mul_one (Real.exp (cubAD_phi3 t)), mul_assoc, one_mul, ← mul_sub, abs_mul,
    Real.abs_exp, abs_sub_comm]
  calc Real.exp (cubAD_phi3 t) * |Real.exp x - 1|
      ≤ Real.exp (3 * Real.log 2) * (2 * (1 / 2 ^ M)) := by
        refine mul_le_mul (Real.exp_le_exp.2 hφ1) ?_ (abs_nonneg _) (Real.exp_pos _).le
        exact (Real.abs_exp_sub_one_le hx2).trans (by linarith)
    _ = K / 2 ^ M := by rw [hK]; field_simp
    _ < ε := by
        rw [div_lt_iff₀ h2M0]
        rw [div_lt_iff₀ hε] at hN
        nlinarith

end

end Ising3D
