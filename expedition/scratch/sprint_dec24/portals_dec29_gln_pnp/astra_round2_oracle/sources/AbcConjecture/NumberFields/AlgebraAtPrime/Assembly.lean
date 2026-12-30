import AbcConjecture.NumberFields.AlgebraAtPrime.Statement

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

theorem dLe_mono_bound {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω γ) (h : γ ≤ γ') : Q ∈ weightedDegreeLE p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem algStage_of (hKB : SizeBounds) (hR : BarRelMem) (hRen : CopyMapFacts) (hFl : FlatDiv) (hKo : KoszulMem)
    (hS1 : FirstStage) (hL0 : LevelZeroForms) (hSt : StageStep) (hDeg : StageFormDeg) (hCh : StageChain) (hMo : StageFormLast) : AlgStage := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨h1, h2, -⟩ := hKB s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, hcert⟩ := hC p (AbcFoundations.JetTheory.Kb p) (r ^ 2) (by omega) (by omega)
  refine ⟨monoExpC d κ δ, monoExpM d κ, ?_⟩
  rw [← hMo (AbcFoundations.JetTheory.Kb p) d r κ δ h]
  exact hCh p d r m k (kA d r s l m κ / 2) τ (gam d r s l m κ τ) (gg d s l m κ)
    (fun j => bar p (depEmb d r m) _ (stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ j)) hd (by omega)
    (hS1 hKB hR hRen hFl hKo s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ hcert τ hτ)
    (fun j hj => hSt hR hRen hL0 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    (fun j hj1 hj2 => ⟨dLe_mono_bound (hDeg s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).1 (by exact_mod_cast hk),
      (hDeg s l m κ d r hd hr p h δ hh hδ τ hτ j hj1 hj2).2⟩)

end AbcNumberFields.A
