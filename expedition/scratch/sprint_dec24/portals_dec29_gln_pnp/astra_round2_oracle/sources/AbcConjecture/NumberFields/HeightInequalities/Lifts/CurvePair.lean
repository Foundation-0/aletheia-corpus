import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings
import AbcConjecture.Foundations.JetTheory.LiftLabels
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.IntegerNodes
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut AbcFoundations.JetTheory.WindowTowerLifts AbcFoundations.JetTheory.WindowStep HCone

theorem curvePair : CurvePair := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have upG : ((L.G j).up (j + 1)).up n = (L.G j).up n := up_up j.le_succ hj' _
  have shift : PShift (UniformVariablePoint.mul (loNNReal η l) ((L.G (j + 1)).up n)) (UniformVariablePoint.mul (loNNReal η l) ((L.G j).up n)) := by
    refine PShift.smul (fun L₁ L₂ hL => ?_) _
    rw [← upG]
    exact shift_up hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, lab (UniformVariablePoint.mul (loNNReal η l) ((L.G (j + 1)).up n)) (UniformVariablePoint.mul (loNNReal η l) ((L.G j).up n)) E₁ E₂
      (node p t) = x t := fun t => (shift.label_node hE t).trans (hx t).symm
  have lev : lab (UniformVariablePoint.mul (loNNReal η l) ((L.G (j + 1)).up n)) (UniformVariablePoint.mul (loNNReal η l) ((L.G j).up n)) E₁ E₂ =
      lab (UniformVariablePoint.mul (loNNReal η l) (L.G (j + 1))) (UniformVariablePoint.mul (loNNReal η l) ((L.G j).up (j + 1)))
        (red p (j + 1) ∘ E₁) (red p (j + 1) ∘ E₂) := by
    rw [← label_up hj', ← upG]
  have u := unif_red_pair hj' hj' hE
  have low : FunOf (pair (red p (j + 1) ∘ E₁) (red p (j + 1) ∘ E₂)) (pair E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (red p (j + 1) a.1, red p (j + 1) a.2)) e
  have ext := (node_injective hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (loNNReal η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [integerNodeFiber_eq_rationalNodeFiber (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      integerNodeFiber_eq_rationalNodeFiber fun v => label (c v), integerNodeFiber_eq_rationalNodeFiber ext, lev]
    refine hq.curve_box_indep h hG u _ (hi.mono low fun _ _ e => e) _ (fun v hv => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, node p (c i) = v := by simpa [nodes] using hv
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (wd η) ≤ ((nodes p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.wd_le.2.2
      have e4 := h.η4
      have k3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [card_nodes hc, NNReal.coe_one, mul_one]
      linarith
    have mix := (hG'.curve_nrm_mix h hG u (nodes p c) le_rfl hk' (node p s)).2.1
    have same : (fun v => (lo η l).toNNReal • lab (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (red p (j + 1) ∘ E₁) (red p (j + 1) ∘ E₂) v) =
        lab (UniformVariablePoint.mul (loNNReal η l) (L.G (j + 1))) (UniformVariablePoint.mul (loNNReal η l) ((L.G j).up (j + 1)))
          (red p (j + 1) ∘ E₁) (red p (j + 1) ∘ E₂) := funext fun v => by
      simp only [lab, tsub_self, HCone.zero_smul, zero_box, one_smul, smul_box, loNNReal]
    rw [integerNodeFiber_eq_rationalNodeFiber fun v => label (c v), ← label s, lev, ← same]
    rw [card_nodes hc] at mix
    exact mix

end AbcNumberFields.E.LiftsP
