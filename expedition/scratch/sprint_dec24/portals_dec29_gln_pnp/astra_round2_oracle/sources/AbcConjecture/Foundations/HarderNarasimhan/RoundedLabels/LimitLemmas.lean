module

public import AbcConjecture.Foundations.HarderNarasimhan.RoundedLabels.Level

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.RoundedLabels
open HCone HarderNarasimhan

section Cone
variable {X : Type*} [MetricSpace X] [HCone X] {α : Type*} {l : Filter α}

theorem smul_cancel {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

theorem tendsto_smul {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (HCone.continuous_smul.tendsto (c', x')).comp (hc.prodMk_nhds hx)

theorem tendsto_box [Hadamard X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) :=
  (continuous_box.tendsto (x', y')).comp (f := fun i => (x i, y i)) (hx.prodMk_nhds hy)
end Cone

theorem tendsto_floor (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (tendsto_pow p)

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem intLab_degen {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') {z : M.F} {R : ℕ} (h : IsIntegerLabel z R) :
    IsIntegerLabel (d.fil z) R :=
  ⟨fun a => congrArg (d.gr Unit) (h.1 a), (congrArg (d.gr Unit) h.2.1).trans (d.gr_top Unit),
    (congrArg (d.gr Unit) h.2.2).trans (Fil.map_bot_of_val _ (d.lengthGr Unit))⟩

end AbcFoundations.JetTheory.RoundedLabels
