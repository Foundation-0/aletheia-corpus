module

public import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.PrimesInInterval

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.Lifts
open AbcFoundations AbcFoundations.JetTheory

class LiftLevel where
  m : ℕ
  al : ℕ
  be : ℕ
  add_four_le_alpha : m + 4 ≤ al
  beta_lower_bound : 530 ≤ be
def LiftLevel.T [K : LiftLevel] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def LiftLevel.IsScaleAtLevel [K : LiftLevel] (s : Sc) : Prop := LiftLevel.T ≤ s.t ∧ s.t ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J
def adm [LiftLevel] : Filter Sc := 𝓟 {s | LiftLevel.IsScaleAtLevel s}
class Bd [K : LiftLevel] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : LiftLevel]

theorem eventually_adm {p : Sc → Prop} : (∀ᶠ s in adm, p s) ↔ ∀ s : Sc, LiftLevel.IsScaleAtLevel s → p s := eventually_principal
theorem one_le_M : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem T_lin {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ LiftLevel.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ one_le_M (by norm_num)) (by norm_num))
theorem T_num {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ LiftLevel.T := T_lin (by linarith [one_le_M (K := K)])

theorem lv {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.add_four_le_alpha K.beta_lower_bound

section Sites
variable (x : ℝ) [hx : Bd x]
theorem T_self : x ≤ LiftLevel.T := T_lin (by linarith [hx.le, one_le_M (K := K)])
theorem T_2 : 2 * x ≤ LiftLevel.T := T_lin (by linarith [hx.le, one_le_M (K := K)])
theorem T_4 : 4 * x ≤ LiftLevel.T := T_lin (by linarith [hx.le, one_le_M (K := K)])
theorem T_8 : 8 * x ≤ LiftLevel.T := T_lin (by linarith [hx.le, one_le_M (K := K)])
theorem T_66 : 6 + 6 * x ≤ LiftLevel.T := T_lin (by linarith [hx.le, one_le_M (K := K)])
theorem T_31 : 3 * x + 1 ≤ LiftLevel.T := T_lin (by linarith [hx.le, one_le_M (K := K)])
theorem T_22 : 2 * x + 2 ≤ LiftLevel.T := T_lin (by linarith [hx.le, one_le_M (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : Bd (n : ℝ)]
theorem T_n1 : (n : ℝ) + 1 ≤ LiftLevel.T := T_lin (by linarith [hn.le, one_le_M (K := K)])
theorem T_1600 : 1600 * ((n : ℝ) + 1) ≤ LiftLevel.T := T_lin (by linarith [hn.le, one_le_M (K := K)])
theorem T_928 : (928 * √(n : ℝ)) ^ 2 ≤ LiftLevel.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact T_lin (by linarith [hn.le, one_le_M (K := K)])
theorem two_mul_sqrt_add_one_le_T : 2 * √((n : ℝ) + 1) ≤ LiftLevel.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact T_lin (by linarith [hn.le, one_le_M (K := K)])
theorem T_768 : 768 * √(n : ℝ) ≤ LiftLevel.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact T_lin (by linarith [hn.le, one_le_M (K := K)])
theorem T_4n (x : ℝ) [hx : Bd x] : 4 * n * x ≤ LiftLevel.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold LiftLevel.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : Bd (C₀ : ℝ)]
theorem T_big {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ LiftLevel.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ LiftLevel.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem linear_succ_logSize_le_T {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ LiftLevel.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact T_big n C₀ (by linarith) (by positivity) (by linarith)
theorem linear_logSize_le_T {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ LiftLevel.T := by
  refine le_trans ?_ (linear_succ_logSize_le_T n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
theorem mul_add_one_le_T : (n : ℝ) * (C₀ + 1) ≤ LiftLevel.T :=
  T_big n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem T_N : ((n : ℝ) + 4) * C₀ + 21 ≤ LiftLevel.T :=
  (one_mul _).symm.trans_le (T_big n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem T_52N : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ LiftLevel.T :=
  T_big n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem T_nN : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ LiftLevel.T :=
  T_big n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem LiftLevel.IsScaleAtLevel.pow_t {s : Sc} (h : LiftLevel.IsScaleAtLevel s) {a : ℕ} (ha : a ≤ K.al) : s.t ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((T_num (by norm_num)).trans h.1) ha).trans h.2.1
theorem LiftLevel.IsScaleAtLevel.pow_lam {s : Sc} (h : LiftLevel.IsScaleAtLevel s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.pow_t (Nat.zero_le _)) ha).trans h.2.2
theorem ev_ok₀ : ∀ᶠ s : Sc in adm, LiftLevel.IsScaleAtLevel s := eventually_adm.2 fun _ h => h
theorem ev_t (c : ℝ) (hc : c ≤ LiftLevel.T) : ∀ᶠ s : Sc in adm, c ≤ s.t := ev_ok₀.mono fun _ h => hc.trans h.1
theorem ev_lam (c : ℝ) (a : ℕ) (hT : c ≤ LiftLevel.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in adm, c * s.t ^ a ≤ s.lam := by
  filter_upwards [ev_t c hT, ev_t 0 (AbcNumberFields.Lifts.T_num (by norm_num)), ev_ok₀] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.pow_t ha
theorem ev_lam_ge (c : ℝ) (hT : c ≤ LiftLevel.T) : ∀ᶠ s : Sc in adm, c ≤ s.lam := by simpa using ev_lam c 0 hT (AbcNumberFields.Lifts.lv (by intro _ _; omega))
theorem ev_J (c : ℝ) (a : ℕ) (hT : c ≤ LiftLevel.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in adm, c * s.lam ^ a ≤ s.J := by
  filter_upwards [ev_lam_ge c hT, ev_lam_ge 0 (AbcNumberFields.Lifts.T_num (by norm_num)), ev_ok₀] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.pow_lam ha
theorem ev_J_ge (c : ℝ) (hT : c ≤ LiftLevel.T) : ∀ᶠ s : Sc in adm, c ≤ s.J := by simpa using ev_J c 0 hT (AbcNumberFields.Lifts.lv (by intro _ _; omega))
theorem ev_pos : ∀ᶠ s : Sc in adm, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [ev_t 2 (AbcNumberFields.Lifts.T_num (by norm_num)), ev_ok₀] with s h2 h
  exact ⟨h2, by simpa using h.pow_t (a := 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega)), by simpa using h.pow_lam (a := 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega))⟩
theorem ev_two_pow (n : ℕ) [hn : Bd (n : ℝ)] : ∀ᶠ s : Sc in adm, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [ev_pos, ev_ok₀] with s ⟨h2, _, hJ⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.pow_t (AbcNumberFields.Lifts.lv (by intro _ _; omega))).trans hJ)
omit K in
private theorem mul_pow_mul_inv_pow_le {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem eventually_mul_pow_mul_er_le (c : ℝ) (b a : ℕ) (hT : c ≤ LiftLevel.T) : ∀ᶠ s : Sc in adm, c * s.t ^ b * s.er (a + b + 1) ≤ s.er a := by
  filter_upwards [ev_t c hT, ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hc h1
  exact mul_pow_mul_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_mul_pow_mul_ti_le (c : ℝ) (b a : ℕ) (hT : c ≤ LiftLevel.T) : ∀ᶠ s : Sc in adm, c * s.lam ^ b * s.ti (a + b + 1) ≤ s.ti a := by
  filter_upwards [ev_lam_ge c hT, ev_lam_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hc h1
  exact mul_pow_mul_inv_pow_le (one_pos.trans_le h1) hc b a
theorem eventually_mul_ti_one_le_er (c : ℝ) (a : ℕ) (hT : c ≤ LiftLevel.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in adm, c * s.ti 1 ≤ s.er a := by
  filter_upwards [ev_lam c a hT ha, ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num)), ev_lam_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hc ht hl
  have hta : 0 < s.t ^ a := by positivity
  rw [Sc.ti, Sc.er, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hta, one_mul]
  exact hc
theorem ev_one_le (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in adm, 1 ≤ s.er a * s.lam := by
  filter_upwards [ev_lam 1 a (AbcNumberFields.Lifts.T_num (by norm_num)) ha, ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hc ht
  rw [Sc.er, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem eventually_er_ti_pos_antitone : ∀ᶠ s : Sc in adm, (∀ a, 0 < s.er a) ∧ Antitone s.er ∧ (∀ a, 0 < s.ti a) ∧ Antitone s.ti := by
  filter_upwards [ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num)), ev_lam_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold Sc.er; positivity, fun a b hab => ?_, fun a => by unfold Sc.ti; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem ev_Del (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [Bd (n : ℝ)] : ∀ᶠ s : Sc in adm, 20 * s.t ≤ s.Del n C₀ ∧
    s.Del n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.base n C₀ := by
  filter_upwards [ev_J_ge 2 (AbcNumberFields.Lifts.T_num (by norm_num)), ev_two_pow n, ev_t 0 (AbcNumberFields.Lifts.T_num (by norm_num))] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have hJ : 0 < s.J := by linarith
  have hJN : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hlow : s.J ^ N ≤ s.base n C₀ := Nat.le_ceil _
  have hup : (s.base n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.base n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hlow⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.Del n C₀ := Real.log_le_log (by positivity) hlow
  · calc s.Del n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hup
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem eventually_pow_nine_le_primeCount₂ {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, s.J ^ 9 ≤ nP C₀ s.J := by
  filter_upwards [ev_J_ge (361 ^ 2) (AbcNumberFields.Lifts.T_num (by norm_num))] with s hJ
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hJ
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : Scale.bertrandPrimes m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2
    linarith
  have hten : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (Scale.pow_nine_le_card hJ hten).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem eventually_primeCount_pos₂ {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, 0 < nP C₀ s.J := by
  filter_upwards [eventually_pow_nine_le_primeCount₂ h, ev_J_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end AbcNumberFields.Lifts
