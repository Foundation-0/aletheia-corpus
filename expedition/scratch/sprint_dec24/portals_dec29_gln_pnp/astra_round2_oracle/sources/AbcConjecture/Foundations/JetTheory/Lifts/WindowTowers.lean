module

public import AbcConjecture.Foundations.JetTheory.Lifts.Tower
import AbcConjecture.Foundations.JetTheory.AlgebraicClosureModels
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.WindowProperties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

private def tower {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {D : Digits W} {n : ℕ} {η l : ℝ}
    (T : Window D n η l) (h : Par p η l) : Tower W n l η where
  G := T.G
  q := T.q
  f := T.f
  G_zero E _ := T.G_zero E
  GIsNormalPoint := T.GWindowIsNormalPoint
  G_flat j hj := T.G_le j j le_rfl hj
  G_neg j hj E hE := by simpa using T.G_unit j hj (-1) E hE
  G_mod j hj E E' _ _ := T.G_mod j hj E E'
  G_le := T.G_le_F
  G_nrm j hj E hE := ⟨(T.G_mass j hj E hE).2, WindowTowerLifts.subGaussian_jet T (by linarith [h.p7]) hj hE⟩
  mix_normalPoint j hj α hα := by
    simpa only [WindowTowerLifts.realMix_eq_mix_toNNReal _ _ hα.1] using (T.mix_normalPoint j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  mix_le j hj α hα := by
    simpa only [WindowTowerLifts.realMix_eq_mix_toNNReal _ _ hα.1] using (T.mix_normalPoint j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  mix_nrm _ hj _ hα _ hE := WindowTowerLifts.mix_nrm T hj h hα hE
  q_normalPoint := T.q_normalPoint
  q_le := T.q_le
  q_nrm := T.q_nrm
  f_normalPoint := T.f_normalPoint
  f_le := T.f_le_F
  f_nrm := T.f_nrm
  Phi_subG j hj E₁ E₂ hE := (T.subG j hj 1 le_rfl E₁ E₂ hE).2.2.2
  Phi_mod j hj _ _ _ _ hE hs := WindowTowerLifts.PShift.label_linearForm_congr (y := UniformVariablePoint.mul (WindowUpperEndNNReal η l) (T.G j)) (T.q_shift j hj) hE hs
  cut_nodes _ hj _ hr _ _ hE := WindowTowerLifts.cut_nodes T hj hE h.p7 hr
  meet_near j hj ρ hρ E hE := ⟨(T.meet_near_jet j hj ρ hρ).1.inN E hE, (T.meet_near_jet j hj ρ hρ).2 E hE⟩
  prZ_line j hj ϱ hϱ E E' hE := by
    have line : ln E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [ln, Int.cast_natCast]
    exact line ▸ T.proj_shift_eq j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hϱ) E E' hE
  nodes_mix _ hj _ _ s _ _ _ hk hc hα hα₁ hE := WindowTowerLifts.nodes_mix T hj hE hk hc h hα hα₁ s
  nodes_Phi _ hj _ _ s _ _ hk hc hE := WindowTowerLifts.nodes_Phi T hj hE hk hc s

end AbcFoundations.JetTheory
