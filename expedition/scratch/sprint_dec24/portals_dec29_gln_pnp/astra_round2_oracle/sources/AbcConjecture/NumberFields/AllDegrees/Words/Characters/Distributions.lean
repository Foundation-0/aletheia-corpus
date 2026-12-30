import AbcConjecture.NumberFields.AllDegrees.Words.Characters.DistributionStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.WittDistributions AbcNumberFields.DegreeFree MvPolynomial

theorem fatAtPoints (h1 : LevelAtPoints) (h2 : CharacterAtInt) (h3 : CharacterConst) : DistributionsWithCharacters := by
  intro p _ ι _ _ dep c hc
  choose π₀ hmap htr using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (AbcFoundations.JetTheory.Kb p) c hc N hN
  have hge : ∀ N hN τ γ, (blockDegreeGE p dep (AbcFoundations.JetTheory.Kb p) τ γ).map (π₀ N hN) =
      ann p dep (AbcFoundations.JetTheory.Kb p) N (weightedDegreeLT p dep (AbcFoundations.JetTheory.Kb p) τ γ) := fun N hN τ γ => by
    simpa only [blockDegreeGE, weightedDegreeLT, blockDeg_eq_wdeg_btw, deg_eq_wdeg_tw, not_le] using hmap N hN fun w => γ ≤ weightedTowerDegree p dep τ w
  have hle : ∀ N hN τ γ, (blockDegreeLE p dep (AbcFoundations.JetTheory.Kb p) τ γ).map (π₀ N hN) =
      ann p dep (AbcFoundations.JetTheory.Kb p) N (weightedDegreeGT p dep (AbcFoundations.JetTheory.Kb p) τ γ) := fun N hN τ γ => by
    simpa only [blockDegreeLE, weightedDegreeGT, blockDeg_eq_wdeg_btw, deg_eq_wdeg_tw, not_le] using hmap N hN fun w => weightedTowerDegree p dep τ w ≤ γ
  have hlt : ∀ N hN, (blockDegreeLT p dep (AbcFoundations.JetTheory.Kb p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← ann_dGe]
    simpa only [blockDegreeLT, weightedDegreeGE, blockDeg_eq_wdeg_btw, deg_eq_wdeg_tw, not_lt] using hmap N hN fun w => weightedTowerDegree p dep 1 w < N
  have hfat : ∀ (y : Pt p ι (AbcFoundations.JetTheory.Kb p)) N hN (T : Finset ι) (θ : ℝ),
      ((blockDegreeLE p dep (AbcFoundations.JetTheory.Kb p) (towerIndicator T) θ).map
          (LinearMap.mulLeft (AbcFoundations.JetTheory.Kb p) (character dep c (AbcFoundations.JetTheory.Kb p) y))).map (π₀ N hN) =
        ann p dep (AbcFoundations.JetTheory.Kb p) N (indGt dep (AbcFoundations.JetTheory.Kb p) y (towerIndicator T) θ) :=
    fun y N hN T θ => htr N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact ker_eq_bGe _ (hlt N hN) ((hge N hN 1 N).trans ann_dLt)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact hfat _ N hN T θ
  · simp only [dite_eq_left hN]
    exact hge N hN τ γ
  · simp only [dite_eq_left hN]
    exact hfat y N hN T θ

end AbcNumberFields.DegreeFree.Words.Chars
