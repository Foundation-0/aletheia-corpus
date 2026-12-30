module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.HarderNarasimhan.IntegerSteps
open HCone Fil
variable {L : Type*} [RkLat L] {z z' : Fil L}

def IntStep (z : Fil L) : Prop := ∀ a, z.step a = z.step (⌈a⌉ : ℤ)

theorem IntStep.within (h : IntStep z) {R : ℕ} (low : z.step (-R) = ⊤) (high : z.step (R + 1) = ⊥) :
    Within z R where
  low a ha := top_unique (low.ge.trans (z.anti ha))
  high a ha := by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [h a]
    exact bot_unique ((z.anti (by exact_mod_cast this)).trans high.le)

theorem IntStep.iSup_real (h : IntStep z) (h' : IntStep z') (c : ℝ) :
    ⨆ a, z.step a ⊓ z'.step (c - a) = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  refine le_antisymm (iSup_le fun a => le_iSup_of_le ⌈a⌉ (inf_le_inf (h a).le ?_))
    (iSup_le fun a => le_iSup_of_le (a : ℝ) (inf_le_inf_left _ ?_))
  · have : ⌈c⌉ - ⌈a⌉ ≤ ⌈c - a⌉ := by
      have := Int.ceil_add_le (c - a) a
      rw [sub_add_cancel] at this
      linarith
    rw [h' (c - a)]
    exact z'.anti (Int.cast_le.2 this)
  · rw [h' (c - a), Int.ceil_sub_intCast]

theorem IntStep.box_step (h : IntStep z) (h' : IntStep z') (c : ℝ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (⌈c⌉ - a : ℤ) := by
  rw [Fil.box_step]
  simp only [h.iSup_real h']
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a => inf_le_inf_left _ (z'.anti ?_))
  · obtain ⟨c', low, high⟩ := exists_between (show (⌈c⌉ : ℝ) - 1 < c by linarith [Int.ceil_lt_add_one c])
    have same : ⌈c'⌉ = ⌈c⌉ := Int.ceil_eq_iff.2 ⟨low, high.le.trans (Int.le_ceil c)⟩
    exact iInf₂_le_of_le c' high (by rw [same])
  · exact Int.cast_le.2 (sub_le_sub_right (Int.ceil_mono (le_of_lt hc')) a)

theorem IntStep.box (h : IntStep z) (h' : IntStep z') : IntStep (z ⊞₂ z') := fun c => by
  rw [h.box_step h', h.box_step h', Int.ceil_intCast]

theorem within_box {R R' : ℝ} (h : Within z R) (h' : Within z' R') : Within (z ⊞₂ z') (R + R') where
  low c hc := by
    have := inf_le_box_step z z' (-R) (c + R)
    rwa [h.low _ le_rfl, h'.low _ (by linarith), inf_idem, top_le_iff, show -R + (c + R) = c by ring] at this
  high c hc := by
    obtain ⟨c', low, high⟩ := exists_between hc
    rw [Fil.box_step]
    refine bot_unique (iInf₂_le_of_le c' high (iSup_le fun a => ?_))
    rcases le_or_gt a R with ha | ha
    · rw [h'.high _ (by linarith), inf_bot_eq]
    · rw [h.high _ ha, bot_inf_eq]

private theorem ceil_ceil_div (a : ℝ) {n : ℕ} (hn : 0 < n) : ⌈(⌈a⌉ : ℝ) / n⌉ = ⌈a / n⌉ := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ pos, div_le_iff₀ pos]
  exact_mod_cast Int.ceil_le (z := k * n)

theorem IntStep.zero : IntStep (0 : Fil L) := fun a => by
  simp only [zero_step, Int.cast_nonpos, Int.ceil_nonpos]

theorem IntStep.smul (h : IntStep z) (n : ℕ) : IntStep ((n : ℝ≥0) • z) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, HCone.zero_smul]
    exact IntStep.zero
  · intro a
    have ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [smul_step ne, smul_step ne, h, h (_ / _), NNReal.coe_natCast, ceil_ceil_div a hn]

theorem IntStep.addConst (h : IntStep z) (q : ℤ) : IntStep (z.addConst q) := fun a => by
  rw [addConst_step, addConst_step, h, Int.ceil_sub_intCast, Int.cast_sub]

private theorem integral_of_ceil {g : ℝ → ℝ} (hg : ∀ a, g a = g (⌈a⌉ : ℤ))
    (int : ∀ a b, IntervalIntegrable g volume a b) (m : ℤ) (n : ℕ) :
    ∫ a in (m - n : ℝ)..m, g a = ∑ i ∈ Finset.range n, g (m - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le : (m - (n + 1 : ℕ) : ℝ) ≤ m - n := by push_cast; linarith
    have cell : EqOn g (fun _ => g (m - n)) (Ioc (m - (n + 1 : ℕ) : ℝ) (m - n)) := fun a ha => by
      have : ⌈a⌉ = m - n := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      rw [hg a, this, Int.cast_sub, Int.cast_natCast]
    rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals (int _ (m - n)) (int _ _),
      add_comm, intervalIntegral.integral_of_le le, setIntegral_congr_fun measurableSet_Ioc cell,
      ← intervalIntegral.integral_of_le le]
    simp

theorem IntStep.inner_eq_sum_steps (h : IntStep z) {R : ℕ} (hR : Within z R) (y : Fil L) :
    ip z y = -R * y.mean + ∑ i ∈ Finset.range (2 * R), ip (ind (z.step (R - i))) y := by
  have := integral_of_ceil (g := fun a => ip (ind (z.step a)) y) (fun a => by rw [← h a])
    (intervalIntegrable_inner_ind_step z y) R (2 * R)
  rw [inner_eq_layerCake_integral R.cast_nonneg (hR.low _ le_rfl) hR.high, ← Int.cast_natCast R, ← this]
  congr 2
  push_cast
  ring

theorem IntStep.inner_indicator_add_eq_sum_val (h : IntStep z) {R : ℕ} (hR : Within z R) (S : L) :
    ip (ind S) z + R * val S = ∑ i ∈ Finset.range (2 * R), val (S ⊓ z.step (R - i)) := by
  simp only [coneInner_comm (ind S), h.inner_eq_sum_steps hR, mean_ind, inner_indicator_indicator₂, inf_comm S]
  ring

theorem IntStep.mean_eq (h : IntStep z) {R : ℕ} (hR : Within z R) :
    z.mean + R * mass L = ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
  simpa only [inner_ind_top₂, top_inf_eq, mass] using h.inner_indicator_add_eq_sum_val hR ⊤

private theorem sum_sum_min (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n, f (min i k) =
    ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have col : ∑ i ∈ Finset.range n, f (min i n) = ∑ i ∈ Finset.range n, f i :=
      Finset.sum_congr rfl fun i hi => by rw [min_eq_left (Finset.mem_range.1 hi).le]
    have row : ∑ i ∈ Finset.range n, f (min n i) = ∑ i ∈ Finset.range n, f i := by simpa only [min_comm] using col
    have shift : ∑ i ∈ Finset.range n, (2 * ((n + 1 : ℕ) - i : ℝ) - 1) * f i =
        ∑ i ∈ Finset.range n, (2 * (n - i : ℝ) - 1) * f i + 2 * ∑ i ∈ Finset.range n, f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, col, row, shift, min_self]
    push_cast
    ring

theorem IntStep.nrm_sq (h : IntStep z) {R : ℕ} (hR : Within z R) :
    nrm z ^ 2 = R ^ 2 * mass L + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) := by
  have meet : ∀ i k : ℕ, z.step (R - i) ⊓ z.step (R - k) = z.step (R - (min i k : ℕ)) := fun i k => by
    rcases le_total i k with hik | hik
    · rw [min_eq_left hik, inf_eq_left.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
    · rw [min_eq_right hik, inf_eq_right.2 (z.anti (sub_le_sub_left (Nat.cast_le.2 hik) _))]
  have layer : ∀ i : ℕ, ip (ind (z.step (R - i))) z =
      ∑ k ∈ Finset.range (2 * R), val (z.step (R - (min i k : ℕ))) - R * val (z.step (R - i)) := fun i => by
    simp only [← meet, ← h.inner_indicator_add_eq_sum_val hR, add_sub_cancel_right]
  have split : ∑ i ∈ Finset.range (2 * R), (2 * ((2 * R : ℕ) - i : ℝ) - 1) * val (z.step (R - i)) =
      ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * val (z.step (R - i)) +
        2 * R * ∑ i ∈ Finset.range (2 * R), val (z.step (R - i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [← coneInner_self, h.inner_eq_sum_steps hR]
  simp only [layer, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sum_min fun i => val (z.step (R - i)), split, ← h.mean_eq hR]
  ring

end AbcFoundations.HarderNarasimhan.IntegerSteps
