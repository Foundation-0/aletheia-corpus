module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactInequalities
import AbcConjecture.Foundations.Preliminaries.Filtrations.FiniteSteps

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
namespace LevelIncrements
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem inner_ind_of_le {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    ip (Fil.ind S) z + (n - R) * FiniteLengthSystem.lg S = ∑ i ∈ Finset.range n, FiniteLengthSystem.lg (M := M) (S ⊓ z.step (R - i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.inner_indicator_add_eq_sum_length]
    push_cast
    ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : z.step (R - n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

theorem sum_sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem le_const_top (𝔟 : Subbundle₂ M) : 𝔟 ≤ Subbundle₂.const ⊤ := Subbundle₂.le_def.2 fun e => le_top.trans (Subbundle₂.const_top e).ge
theorem const_bot_le (𝔟 : Subbundle₂ M) : Subbundle₂.const ⊥ ≤ 𝔟 := Subbundle₂.le_def.2 fun e => (Subbundle₂.const_bot e).le.trans bot_le

private theorem ite_ae (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]

theorem integrable_step (c : Curve M) (χ : Subbundle₂ M → ℝ) (h₀ : χ (Subbundle₂.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (Subbundle₂.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := integrable_comp_chain c.anti c.fin (fun a ha => (le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (const_bot_le _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ ite_ae _))

theorem inner_eq_integral_layerCake {L : Type*} [RkLat L] (x y : Fil L) :
    Integrable (fun a => ip (Fil.ind (x.step a)) y - if a < 0 then y.mean else 0) ∧
      ip x y = ∫ a, (ip (Fil.ind (x.step a)) y - if a < 0 then y.mean else 0) :=
  ⟨(x.integrable_layer y).congr (EventuallyEq.rfl.sub (ite_ae _)),
    (x.inner_eq_integral_steps₂ y).trans (integral_congr_ae (EventuallyEq.rfl.sub (ite_ae _)))⟩

theorem conInt_const {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerLabel z R)
    (S : M.Sub Unit) : (Subbundle₂.const S).conInt g z R = ip (Fil.ind S) z := by
  rw [← Subbundle₂.con_eq_conInt hg _ hz, Subbundle₂.con_const hg]

theorem genericProduct_comm (c c' : Curve M) : c.genericProduct c' = c'.genericProduct c := by simp only [Curve.genericProduct, coneInner_comm]

theorem sqrt_le_of_le_mul {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! lt
  have pos : 0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]

end LevelIncrements
end HarderNarasimhan
end AbcFoundations
