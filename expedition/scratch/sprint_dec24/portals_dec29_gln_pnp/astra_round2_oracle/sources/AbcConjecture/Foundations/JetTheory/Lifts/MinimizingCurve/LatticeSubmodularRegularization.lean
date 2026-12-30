module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizingCurve.BoundedRange

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Fil ValLat

variable {L : Type*} [RkLat L]

structure IsLscSubmodular (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  lsc : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => d1 (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c

structure LipSub (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  lip : ∀ x y, f x - f y ≤ N * d1 x y

namespace LipSub
variable {N : ℝ} {f : L → ℝ} {x y : Fil L} {R : ℝ}

private theorem antitone_add (hf : LipSub N f) (x : Fil L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.lip (x.step b) (x.step a)
  rw [d1_of_le (x.anti hab)] at h
  dsimp only
  linarith

private theorem antitone_val (x : Fil L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  ValLat.val_mono (x.anti h)

theorem measurable_step (hf : LipSub N f) (x : Fil L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.antitone_add x).measurable.fun_sub ((antitone_val x).measurable.const_mul N)

theorem intervalIntegrable_step (hf : LipSub N f) (x : Fil L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.antitone_add x).intervalIntegrable.sub ((intervalIntegrable_val_step x a b).const_mul N)

theorem support_step (hf : LipSub N f) (hx : InRange x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.step_of_le h, hf.top]
  · simp only [hx.2 a h, hf.bot]

theorem integrable_step (hf : LipSub N f) (hx : InRange x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.support_step hx)).1 (hf.intervalIntegrable_step x (-R) R).1

private theorem choquet_neg (hf : LipSub N f) (hx : InRange x R) :
    choquet (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [choquet, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.integrable_step hx).integrableOn
    (hf.integrable_step hx).integrableOn]

private theorem abs_integral_sub_le (hf : LipSub N f) (hN : 0 ≤ N) (hm : mass L = 1) (hx : InRange x R)
    (hy : InRange y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR : -R ≤ R := by linarith [hx.nonneg hm]
  have hi := (intervalIntegrable_val_step y (-R) R).sub (intervalIntegrable_val_step x (-R) R)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_step hx),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hf.support_step hy),
    ← intervalIntegral.integral_sub (hf.intervalIntegrable_step x _ _) (hf.intervalIntegrable_step y _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_val_sub_le hm (hx.nonneg hm) hx hy) hN)
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun a _ => ?_) (hi.const_mul N)
  have h₁ := hf.lip (x.step a) (y.step a)
  have h₂ := hf.lip (y.step a) (x.step a)
  rw [d1_comm] at h₂
  rw [d1_of_le (h a)] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem integral_box_le (hf : LipSub N f) (hN : 0 ≤ N) (hm : mass L = 1) (hx : InRange x R) (hy : InRange y R) :
    ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.nonneg hm
  have key : ∀ δ > 0, ∫ a, f ((x ⊞₂ y).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.round hδ
    have hy' := hy.round hδ
    have fin := choquet_box (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.finite_round hδ) (hy.finite_round hδ)
    rw [hf.choquet_neg hx', hf.choquet_neg hy', hf.choquet_neg (hx'.box_same hy')] at fin
    have dx : dist x (x.round δ 0 hδ) ≤ δ := by simpa [hm] using dist_round (θ := 0) hδ x
    have dy : dist y (y.round δ 0 hδ) ≤ δ := by simpa [hm] using dist_round (θ := 0) hδ y
    have db := (dist_box x y _ _).trans (add_le_add dx dy)
    have ex := hf.abs_integral_sub_le hN hm hx' (hx.widen (by linarith)) (round_step_le hδ x)
    have ey := hf.abs_integral_sub_le hN hm hy' (hy.widen (by linarith)) (round_step_le hδ y)
    have eb := hf.abs_integral_sub_le hN hm (hx'.box_same hy') ((hx.box_same hy).widen (by linarith))
      (box_step_mono (round_step_le hδ x) (round_step_le hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 ey).2, (abs_le.1 eb).1, mul_le_mul_of_nonneg_left dx hN,
      mul_le_mul_of_nonneg_left dy hN, mul_le_mul_of_nonneg_left db hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end LipSub

def lipReg (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * d1 x y)

theorem lipReg_le (D : L → ℝ≥0∞) (N : ℕ) (x : L) : lipReg D N x ≤ D x :=
  iInf_le_of_le x (by simp [d1_self])

theorem lipReg_mono (D : L → ℝ≥0∞) (x : L) : Monotone fun N => lipReg D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact zero_le_d1 x y

private theorem ofReal_add_d1 (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * d1 x y + N * d1 x' y') =
    ENNReal.ofReal (N * d1 x y) + ENNReal.ofReal (N * d1 x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (zero_le_d1 _ _)) (mul_nonneg N.cast_nonneg (zero_le_d1 _ _))

theorem lipReg_le_add (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    lipReg D N x ≤ lipReg D N x' + ENNReal.ofReal (N * d1 x x') := by
  rw [lipReg, lipReg, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← ofReal_add_d1, ← mul_add, add_comm (d1 x' y)]
  gcongr
  exact d1_triangle x x' y

namespace IsLscSubmodular
variable {D : L → ℝ≥0∞}

theorem lipReg_ne_top (hD : IsLscSubmodular D) (N : ℕ) (x : L) : lipReg D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * d1 x y)) ⊥)

private theorem lipReg_sub (hD : IsLscSubmodular D) (N : ℕ) (x x' : L) :
    lipReg D N (x ⊔ x') + lipReg D N (x ⊓ x') ≤ lipReg D N x + lipReg D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← ofReal_add_d1, ← ofReal_add_d1, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (d1_sup_sup_add_d1_inf_inf_le x y x' y') N.cast_nonneg))

theorem lipSub (hD : IsLscSubmodular D) (N : ℕ) : LipSub N fun x => (lipReg D N x).toReal where
  bot := by rw [le_zero_iff.1 ((lipReg_le D N ⊥).trans hD.bot.le), ENNReal.toReal_zero]
  top := by rw [le_zero_iff.1 ((lipReg_le D N ⊤).trans hD.top.le), ENNReal.toReal_zero]
  sub x y := by
    rw [← ENNReal.toReal_add (hD.lipReg_ne_top N _) (hD.lipReg_ne_top N _),
      ← ENNReal.toReal_add (hD.lipReg_ne_top N _) (hD.lipReg_ne_top N _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.lipReg_ne_top N _, hD.lipReg_ne_top N _⟩) (hD.lipReg_sub N x y)
  lip x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.lipReg_ne_top N _, ENNReal.ofReal_ne_top⟩)
      (lipReg_le_add D N x y)
    rw [ENNReal.toReal_add (hD.lipReg_ne_top N _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (zero_le_d1 _ _))] at h
    linarith

theorem iSup_lipReg (hD : IsLscSubmodular D) (x : L) : ⨆ N, lipReg D N x = D x := by
  refine le_antisymm (iSup_le fun N => lipReg_le D N x) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  choose y hy using fun N => iInf_lt_iff.1 ((le_iSup (fun N => lipReg D N x) N).trans_lt hc)
  refine hD.lsc y x c ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => zero_le_d1 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat c.toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN), mul_comm, d1_comm]
  exact (ENNReal.ofReal_le_iff_le_toReal hc').1 (le_add_self.trans (hy N).le)

private theorem measurable_lipReg_step (hD : IsLscSubmodular D) (N : ℕ) (x : Fil L) :
    Measurable fun a => lipReg D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.lipReg_ne_top N _)] using ((hD.lipSub N).measurable_step x).ennreal_ofReal

theorem measurable_step (hD : IsLscSubmodular D) (x : Fil L) : Measurable fun a => D (x.step a) := by
  simpa [hD.iSup_lipReg] using Measurable.iSup fun N => hD.measurable_lipReg_step N x

private theorem lintegral_lipReg (hD : IsLscSubmodular D) (N : ℕ) {x : Fil L} {R : ℝ} (hx : InRange x R) :
    ∫⁻ a, lipReg D N (x.step a) = ENNReal.ofReal (∫ a, (lipReg D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.lipSub N).integrable_step hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.lipReg_ne_top N _)]

theorem lintegral_box_le (hD : IsLscSubmodular D) (hm : mass L = 1) {x y : Fil L} {R : ℝ} (hx : InRange x R)
    (hy : InRange y R) : ∫⁻ a, D ((x ⊞₂ y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D ((x ⊞₂ y).step a) = ⨆ N, ∫⁻ a, lipReg D N ((x ⊞₂ y).step a) := by
    rw [← lintegral_iSup (fun N => hD.measurable_lipReg_step N _) fun _ _ h a => lipReg_mono D _ h]
    simp only [hD.iSup_lipReg]
  rw [sup]
  refine iSup_le fun N => le_trans ?_
    (add_le_add (lintegral_mono fun a => lipReg_le D N _) (lintegral_mono fun a => lipReg_le D N _))
  rw [hD.lintegral_lipReg N hx, hD.lintegral_lipReg N hy, hD.lintegral_lipReg N (hx.box_same hy)]
  exact (ENNReal.ofReal_le_ofReal ((hD.lipSub N).integral_box_le N.cast_nonneg hm hx hy)).trans
    ENNReal.ofReal_add_le

end IsLscSubmodular

end AbcFoundations.JetTheory
