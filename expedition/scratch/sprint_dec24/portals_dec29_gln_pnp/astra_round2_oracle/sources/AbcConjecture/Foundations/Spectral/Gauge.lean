module

public import AbcConjecture.Foundations.Spectral.Preorder
public import AbcConjecture.Foundations.Spectral.Extension
import AbcConjecture.Foundations.Spectral.Gauge.WireCoding
import AbcConjecture.Foundations.Spectral.Gauge.BlockProductOrdering

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open Gauge ModOne

set_option linter.unusedSectionVars false

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

noncomputable def gauge (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) :
    (Λ → Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) → ℚ :=
  tensorDirectSum (X := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => unitOn {e.1.1, e.1.2}

variable {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ} {ρ : ℝ}

private theorem nonempty_letters (x : ℝ) : Nonempty (Fin ⌈Real.exp x⌉₊) :=
  ⟨⟨0, Nat.ceil_pos.2 (Real.exp_pos x)⟩⟩

private theorem le_log_ceil_exp (x : ℝ) : x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (Nat.le_ceil _)

private theorem ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have h2 := Real.one_le_exp hx
  have h3 := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith

private theorem log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ x + 1 :=
  (Real.log_le_iff_le_exp ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (ceil_exp_le hx)

private theorem gauge_const [Nonempty Λ] (e : E) (t : Fin ⌈Real.exp (ρ / len e)⌉₊) :
    gauge E len ρ (fun _ => ⟨e, t⟩) = 1 :=
  (directSum_apply_mk (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) _ e fun _ => t).trans (by simp [unitOn])

theorem integral_gauge : Integral (gauge E len ρ) := Integral.integral_directSum fun _ => integral_unitOn _

theorem gauge_ne_zero (hE : E.Nonempty) : gauge E len ρ ≠ 0 := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := nonempty_letters (ρ / len e)
  have : Nonempty Λ := ⟨e.1⟩
  exact Function.ne_iff.2 ⟨_, (gauge_const ⟨e, he⟩ t).trans_ne one_ne_zero⟩

theorem abs_gauge_le (z) : |(gauge E len ρ z : ℝ)| ≤ 1 := by
  by_cases hz : gauge E len ρ z = 0
  · simp [hz]
  obtain ⟨e, x, rfl⟩ := exists_eq_mk_of_directSum_ne_zero hz
  have : Nonempty Λ := ⟨e.1.1⟩
  rw [gauge, directSum_apply_mk, unitOn]
  split_ifs <;> simp

theorem log_card_gauge (hρ : 0 ≤ ρ) {l : ℝ} (hl : 0 < l) (h : ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊)) ≤ Real.log #E + ρ / l + 1 := by
  have hx : 0 ≤ ρ / l := div_nonneg hρ hl.le
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Fintype.card_eq_zero, card_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have hE' : (0 : ℝ) < #E := Nat.cast_pos.2 hE.card_pos
  have hcard : (Fintype.card (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) : ℝ) ≤ #E * Real.exp (ρ / l + 1) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (Real.exp (ρ / l + 1)) fun e _ => ?_).trans_eq (by simp)
    have hle := h e e.2
    refine (ceil_exp_le (div_nonneg hρ (hl.le.trans hle))).trans ?_
    gcongr
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := nonempty_letters (ρ / len e)
  have : Nonempty (Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊) := ⟨⟨⟨e, he⟩, t⟩⟩
  refine (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard).trans_eq ?_
  rw [Real.log_mul hE'.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]

theorem PFun.exists_scale (F : PFun Λ) (hlen : ∀ e ∈ E, 0 < len e) : ∃ s : ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s * len e) ∧ ∀ ρ, 0 ≤ ρ → ρ * s ≤ F.val (at' (gauge E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.nonneg _⟩
  obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun e => F.d e.1 e.2 / len e) hE
  refine ⟨F.d e.1 e.2 / len e, div_nonneg (F.d_nonneg _ _) (hlen e he).le,
    fun e' he' => (div_le_iff₀ (hlen e' he')).1 (hmax e' he'), fun ρ _ => le_trans ?_ (F.val_le_val_directSum _ id ⟨e, he⟩)⟩
  rw [F.unitOn_pair, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left (le_log_ceil_exp _) (F.d_nonneg _ _)

theorem PFun.gauge_le (F : PFun Λ) (hρ : 0 ≤ ρ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (at' (gauge E len ρ) id) ≤ ρ + L + F.g (id : Λ → Λ) * Real.log #E := by
  rw [← Fintype.card_coe E]
  refine F.val_tensorDirectSum_le _ id (add_nonneg hρ hL) fun e => ?_
  obtain ⟨h0, hL, hd⟩ := h e e.2
  rw [F.unitOn_pair, Fintype.card_fin]
  calc _ ≤ len e * (ρ / len e + 1) :=
        mul_le_mul hd (log_ceil_exp_le (div_nonneg hρ h0.le)) (Real.log_natCast_nonneg _) h0.le
    _ = ρ + len e := by field_simp
    _ ≤ ρ + L := by linarith

theorem wireSystem_intRestriction_pow_gauge {W : Type} [Fintype W] [DecidableEq W] (en : W → Bool → Λ) (A : W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l : W → ℝ) (hE : E.Nonempty) (hρ : 0 < ρ)
    (hlen : ∀ e ∈ E, 0 < len e) (hl : ∀ w, 0 ≤ l w)
    (h : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m : ℕ}
    (hm : ∑ w, l w * Real.log (Fintype.card (A w)) + ρ * #E ≤ ρ * m) :
    IsIntegerRestriction (wireSystem en A) (pw m (gauge E len ρ)) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨t₀⟩ := nonempty_letters (ρ / len e₀)
  have : Nonempty Λ := ⟨e₀.1⟩
  let N : E → ℝ := fun e => ∑ w ∈ nonLoopWires en e, Real.log (Fintype.card (A w))
  have hN : ∀ e, 0 ≤ N e := fun e => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  let k : E → ℕ := fun e => ⌈len e * N e / ρ⌉₊
  have hcode := wireSystem_intRestriction_kroneckerPi A en E k (fun e => ⌈Real.exp (ρ / len e)⌉₊) (fun w => (h w).imp_right And.left)
    fun e => prod_card_le A _ (by
      have h1 : len e * N e / ρ ≤ k e := Nat.le_ceil _
      rw [div_le_iff₀ hρ] at h1
      rw [← mul_div_assoc, le_div_iff₀' (hlen e e.2)]
      exact h1)
  have hsum : ∑ e : E, len e * N e ≤ ∑ w, l w * Real.log (Fintype.card (A w)) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (sum_nonLoopWires_le en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    obtain ⟨-, hne, hwe⟩ := mem_filter.1 hw
    exact hwe ▸ ((h w).resolve_left hne).2
  have hk : (∑ e, k e : ℝ) ≤ m := by
    have h1 : (∑ e, k e : ℝ) ≤ ∑ e : E, (len e * N e / ρ + 1) := sum_le_sum fun e _ =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_coe, nsmul_one] at h1
    refine h1.trans (le_of_mul_le_mul_left ?_ hρ)
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
    linarith
  have hterm : ∀ e : E, IsIntegerRestriction (unitOn {e.1.1, e.1.2}) (gauge E len ρ) :=
    IsIntegerRestriction.intRestriction_directSum (W := fun (e : E) (_ : Λ) => Fin ⌈Real.exp (ρ / len e)⌉₊) fun e => unitOn {e.1.1, e.1.2}
  refine (hcode.trans (IsIntegerRestriction.intRestriction_kroneckerPi fun i => hterm i.1)).trans (kroneckerPi_intRestriction_tensorPow _ (gauge_const ⟨e₀, he₀⟩ t₀) ?_)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact_mod_cast hk

theorem blocks_sum [Nonempty Λ] {ι : Type} [Fintype ι] {W Y₁ Y₂ : Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B : ι → (∀ v, W v) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (a c : ι → ℕ)
    (h : ∀ i (F : PFun Λ), F.val (at' (B i) id) ≤ a i * F.val (at' T₁ id) + c i * F.val (at' T₂ id))
    {η : ℝ} (hη : 0 < η) : ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ (ω : Fin j → ι) (α β : ℕ), ∑ i, a (ω i) ≤ α →
      ∑ i, c (ω i) ≤ β → ∃ (J : ℕ) (R : Fin J → (∀ v, Fin j → W v) → ℚ), (J : ℝ) ≤ Real.exp (η * j) ∧
        tensorProdFamily (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          IsBoundedDenomRestriction (Real.exp (r * (j + α + β))) (R t) (kr (pw α T₁) (pw β T₂)) ∧
          ∀ x, |(R t x : ℝ)| ≤ Real.exp (r * (j + α + β)) := by
  classical
  have hη' : 0 < η / 2 := half_pos hη
  have h0 : ∀ i, kr (pw (a i) T₁) (pw (c i) T₂) ≠ 0 := fun i => kronecker_ne_zero₂ (tensorPow_ne_zero h₁.2 _) (tensorPow_ne_zero h₂.2 _)
  have hpow : ∀ i, ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, SumRes (K * Real.exp (η / 2 * n)) (H ^ n) (pw n (B i))
      (pw n (kr (pw (a i) T₁) (pw (c i) T₂))) := fun i => by
    have hdual := Res.of_points (S := B i) (h0 i) (fun F => by
      rw [F.mul _ _ _ (tensorPow_ne_zero h₁.2 _) (tensorPow_ne_zero h₂.2 _), F.pow, F.pow]
      exact h i F) hη'
    obtain ⟨m, hm, J, hJ, hres⟩ := ((eventually_gt_atTop 0).and hdual).exists
    exact SumRes.powers (h0 i) hη'.le hm hJ hres
  choose K H hK hH hpow using hpow
  have hH0 : ∀ i, 0 ≤ H i := fun i => zero_le_one.trans (hH i)
  have hH' : 0 ≤ ∑ i, H i := sum_nonneg fun i _ => hH0 i
  have hl₁ := l1_nonneg T₁
  have hl₂ := l1_nonneg T₂
  refine ⟨∑ i, H i + l1 T₁ + l1 T₂, ?_⟩
  have hlarge : Tendsto (fun j : ℕ => Real.exp (η / 2 * j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη')
  filter_upwards [hlarge.eventually_ge_atTop (∏ i, K i)] with j hj ω α β hα hβ
  refine (SumRes.lanes h₁ h₂ (H := ∑ i, H i) (fun i n => (hpow i n).mono le_rfl
    (pow_le_pow_left₀ (hH0 i) (single_le_sum (fun i _ => hH0 i) (mem_univ i)) n)) ω hα hβ).mono ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine (mul_le_mul_of_nonneg_right (pow_le_exp hH' j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hα0 : (0 : ℝ) ≤ α := α.cast_nonneg
    have hβ0 : (0 : ℝ) ≤ β := β.cast_nonneg
    nlinarith [mul_nonneg hH' hα0, mul_nonneg hH' hβ0, mul_nonneg hl₁ hj0, mul_nonneg hl₁ hβ0, mul_nonneg hl₂ hj0,
      mul_nonneg hl₂ hα0]

end AbcFoundations
