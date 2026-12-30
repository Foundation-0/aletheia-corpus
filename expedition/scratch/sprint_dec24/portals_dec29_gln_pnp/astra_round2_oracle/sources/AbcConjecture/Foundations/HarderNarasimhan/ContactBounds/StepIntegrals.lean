module

public import AbcConjecture.Foundations.HarderNarasimhan.Curve
public import AbcConjecture.Foundations.Preliminaries.Filtrations.FiniteSteps

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

namespace Subbundle₂
theorem le_const_top (𝔟 : Subbundle₂ M) : 𝔟 ≤ const ⊤ := fun e => le_top.trans (const_top e).ge
theorem const_bot_le (𝔟 : Subbundle₂ M) : const ⊥ ≤ 𝔟 := fun e => (const_bot e).le.trans bot_le
theorem inf_le_left' (𝔟 𝔟' : Subbundle₂ M) : 𝔟.inf 𝔟' ≤ 𝔟 := fun _ => inf_le_left
theorem inf_le_right' (𝔟 𝔟' : Subbundle₂ M) : 𝔟.inf 𝔟' ≤ 𝔟' := fun _ => inf_le_right
theorem inf_of_le_left {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟 ≤ 𝔟') : 𝔟.inf 𝔟' = 𝔟 := Subbundle₂.ext (funext fun e => inf_eq_left.2 (h e))
theorem inf_of_le_right {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟' ≤ 𝔟) : 𝔟.inf 𝔟' = 𝔟' :=
  Subbundle₂.ext (funext fun e => inf_eq_right.2 (h e))
theorem rk_const_bot : (const (⊥ : M.Sub Unit)).rk = 0 := by rw [const_rk, FiniteLengthSystem.length_bot₂]
end Subbundle₂

namespace Curve
variable (c c' : Curve M)

def lin (χ : Subbundle₂ M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (Subbundle₂.const ⊤) else 0)

theorem integrable_lin {χ : Subbundle₂ M → ℝ} (h₀ : χ (Subbundle₂.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (Subbundle₂.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_comp_chain c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => (Subbundle₂.le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (Subbundle₂.const_bot_le _)) χ h₀

theorem lin_congr {χ χ' : Subbundle₂ M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.lin χ = c.lin χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [lin, ← hlo, h]

theorem lin_zero {χ : Subbundle₂ M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.lin χ = 0 := by simp [lin, h]

theorem lin_mono {χ χ' : Subbundle₂ M → ℝ} (h₀ : χ (Subbundle₂.const ⊥) = 0) (h₀' : χ' (Subbundle₂.const ⊥) = 0)
    (top : χ (Subbundle₂.const ⊤) = χ' (Subbundle₂.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) : c.lin χ ≤ c.lin χ' :=
  integral_mono (c.integrable_lin h₀) (c.integrable_lin h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _

theorem mul_lin (r : ℝ) (χ : Subbundle₂ M → ℝ) : r * c.lin χ = c.lin fun 𝔟 => r * χ 𝔟 := by
  simp only [lin, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

open Classical in
theorem lin_eq_sum {χ : Subbundle₂ M → ℝ} (h₀ : χ (Subbundle₂.const ⊥) = 0) :
    c.lin χ = ∑ S ∈ c.fin.toFinset, χ S * c.lin fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split : ∀ a, ∑ S ∈ c.fin.toFinset, χ S * (if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [mul_lin]
  simp only [lin]
  rw [← integral_finsetSum _ fun S _ => c.integrable_lin (χ := fun 𝔟 => χ S * if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]

theorem tendsto_lin {ι : Type*} {l : Filter ι} {χ : ι → Subbundle₂ M → ℝ} {χ₀ : Subbundle₂ M → ℝ}
    (h₀ : ∀ i, χ i (Subbundle₂.const ⊥) = 0) (h₀' : χ₀ (Subbundle₂.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.lin (χ i)) l (𝓝 (c.lin χ₀)) := by
  simp only [fun i => c.lin_eq_sum (h₀ i), c.lin_eq_sum h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a

theorem con_eq_lin {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (Subbundle₂.const ⊤).con g z = z.mean) :
    c.con g z = c.lin (·.con g z) := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

def rkProd : ℝ := c.lin fun 𝔟 => c'.lin fun 𝔟' => (𝔟.inf 𝔟').rk
end Curve

structure RankScalingReading {L : Type*} [RkLat L] (f : Subbundle₂ M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (Subbundle₂.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.rk

theorem reading_fiber {p : K × K} (hp : p ≠ 0) : RankScalingReading (fun 𝔟 : Subbundle₂ M => 𝔟.fib p) 1 :=
  ⟨fun _ _ h => Subbundle₂.fib_mono h p, Subbundle₂.const_fib _ p, fun 𝔟 => (𝔟.length_fiber_eq_rank hp).trans (one_mul _).symm⟩

theorem reading_subbundle_jet {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    RankScalingReading (fun 𝔟 : Subbundle₂ M => 𝔟.jet g q) q :=
  ⟨fun _ _ h => Subbundle₂.jet_mono h g q, (Subbundle₂.const_jet _ hg q).trans directSumSub_top, fun 𝔟 => 𝔟.length_jet hg q⟩

namespace RankScalingReading
variable {L : Type*} [RkLat L] {f : Subbundle₂ M → L} {q : ℝ} (h : RankScalingReading f q) {c c' : Curve M} {x y : Fil L}
include h

theorem rk_inf_le (𝔟 𝔟' : Subbundle₂ M) : q * (𝔟.inf 𝔟').rk ≤ val (f 𝔟 ⊓ f 𝔟') :=
  h.val_eq _ ▸ Fil.val_mono (le_inf (h.mono (𝔟.inf_le_left' 𝔟')) (h.mono (𝔟.inf_le_right' 𝔟')))

theorem rk_inf_of_le_left {𝔟 𝔟' : Subbundle₂ M} (le : 𝔟 ≤ 𝔟') : q * (𝔟.inf 𝔟').rk = val (f 𝔟 ⊓ f 𝔟') := by
  rw [Subbundle₂.inf_of_le_left le, inf_eq_left.2 (h.mono le), h.val_eq]

theorem rk_inf_of_le_right {𝔟 𝔟' : Subbundle₂ M} (le : 𝔟' ≤ 𝔟) : q * (𝔟.inf 𝔟').rk = val (f 𝔟 ⊓ f 𝔟') := by
  rw [Subbundle₂.inf_of_le_right le, inf_eq_right.2 (h.mono le), h.val_eq]

theorem bot : f (Subbundle₂.const ⊥) = ⊥ := RkLat.eq_bot_of_val (by rw [h.val_eq, Subbundle₂.rk_const_bot, mul_zero])

theorem val_bot_inf (S : L) : val (f (Subbundle₂.const ⊥) ⊓ S) = 0 := by rw [h.bot, bot_inf_eq, RkLat.val_bot]
theorem val_inf_bot (S : L) : val (S ⊓ f (Subbundle₂.const ⊥)) = 0 := by rw [inf_comm, h.val_bot_inf]

theorem inner_eq_layerCake (hx : ∀ a, x.step a = f (c.step a)) (y : Fil L) :
    ip x y = c.lin fun 𝔟 => ip (Fil.ind (f 𝔟)) y := by
  simp only [Fil.inner_eq_integral_steps₂ x, Curve.lin, hx, h.top, Fil.inner_ind_top₂]

theorem inner_eq_double_layerCake (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    ip x y = c.lin fun 𝔟 => c'.lin fun 𝔟' => val (f 𝔟 ⊓ f 𝔟') := by
  rw [h.inner_eq_layerCake hx]
  refine congrArg _ (funext fun 𝔟 => ?_)
  simp only [coneInner_comm _ y, h.inner_eq_layerCake hy, Fil.inner_indicator_indicator₂, inf_comm (f 𝔟)]

theorem rkProd_le (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.rkProd c' ≤ ip x y := by
  have bot := fun 𝔟 => (h.rk_inf_of_le_right (Subbundle₂.const_bot_le 𝔟)).trans (h.val_inf_bot _)
  have bot' := fun 𝔟 => (h.rk_inf_of_le_left (Subbundle₂.const_bot_le 𝔟)).trans (h.val_bot_inf _)
  simp only [h.inner_eq_double_layerCake hx hy, Curve.rkProd, Curve.mul_lin]
  exact c.lin_mono (c'.lin_zero bot') (c'.lin_zero fun _ => h.val_bot_inf _)
    (c'.lin_congr fun _ => h.rk_inf_of_le_right (Subbundle₂.le_const_top _)) fun a =>
      c'.lin_mono (bot _) (h.val_inf_bot _) (h.rk_inf_of_le_left (Subbundle₂.le_const_top _)) fun _ => h.rk_inf_le _ _

theorem rkProd_self (hx : ∀ a, x.step a = f (c.step a)) : q * c.rkProd c = nrm x ^ 2 := by
  simp only [← coneInner_self, h.inner_eq_double_layerCake hx hx, Curve.rkProd, Curve.mul_lin]
  refine c.lin_congr fun a => c.lin_congr fun b => ?_
  rcases le_total a b with le | le
  exacts [h.rk_inf_of_le_right (c.anti le), h.rk_inf_of_le_left (c.anti le)]
end RankScalingReading

theorem Curve.tendsto_rkProd [Infinite K] (c c' : Curve M) :
    Tendsto (fun s : OnePoint K => ip (c.fib (pt s)) (c'.fib (pt s))) cofinite (𝓝 (c.rkProd c')) := by
  have read := fun s => reading_fiber (M := M) (pt_ne_zero s)
  simp only [fun s => (read s).inner_eq_double_layerCake (c := c) (c' := c') (x := c.fib (pt s)) (y := c'.fib (pt s))
    (fun _ => rfl) fun _ => rfl]
  refine c.tendsto_lin (fun s => c'.lin_zero fun _ => (read s).val_bot_inf _) (c'.lin_zero fun 𝔟 => ?_) fun a =>
    c'.tendsto_lin (fun s => (read s).val_inf_bot _) ?_ fun b => Subbundle₂.tendsto_inf (c.deg a) (c'.deg b)
  · rw [Subbundle₂.inf_of_le_left (Subbundle₂.const_bot_le _), Subbundle₂.rk_const_bot]
  · rw [Subbundle₂.inf_of_le_right (Subbundle₂.const_bot_le _), Subbundle₂.rk_const_bot]

theorem tendsto_affine {F : K × K → ℝ} {r : ℝ} (h : Tendsto (fun s : OnePoint K => F (pt s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem Curve.eq_rkProd [Infinite K] (c c' : Curve M) : c.genericProduct c' = c.rkProd c' :=
  (tendsto_affine (F := fun p => ip (c.fib p) (c'.fib p)) (c.tendsto_rkProd c')).limUnder_eq

end HarderNarasimhan
end AbcFoundations
