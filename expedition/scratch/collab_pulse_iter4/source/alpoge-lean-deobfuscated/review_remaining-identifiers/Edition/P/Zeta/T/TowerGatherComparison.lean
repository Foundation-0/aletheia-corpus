/- Reading edition
Bounds the distance between the box sum of Galois-indexed tower families and the gathered
element by error terms involving e1, entropy at 2τ1 and sc.e·T².
-/

module

public import P.Zeta.G.GatheredPointApproximantComparison
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.OutputSplit.GatherComparison
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem dist_tower_sum_gather_le {m q n : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) (hn : n ≤ m) {firstScale3 secondScale3 e₁ τ₁ ε₁ : ℝ}
    (J : ∀ τ : L ≃ₐ[ℚ] L, w.RationalApproximantFamily sc.ω τ q n (a τ) firstScale3 secondScale3 e₁ τ₁ ε₁)
    (hst : ∀ τ, IsDecreasingProfile n (a τ)) (he₁ : e₁ ≤ 1) {G' : ℝ} (hG : sc.G ≤ G') (hΛ : (G' / sc.e) ^ 20 ≤ sc.ω.Λ)
    (hR : firstScale3 ≤ G') (hSecondScaleLeG : secondScale3 ≤ G') (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : SampleDomain → ResidueVector w.D q}
    (hX : Uniform2 X)
    (hExistsApprox2 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n), w.nearResidues P n τ₁ E (w.galoisIntegerLift τ X)) :
    dist (coneSum Finset.univ fun τ => (J τ).Y X) (R.evalOrZero a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * entropyScale (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  have hmono : ∀ {x : w.W.M.F} {e : ℝ}, w.PathApproximation x sc.G sc.G e → w.PathApproximation x G' G' e := fun h =>
    ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono (h := h) (hR := hG) (hB := hG) (he := le_rfl)
  let sc' : InfiniteDepthScaling := { sc with G := G', threshold_le_half := sc.threshold_le_half.trans hG, lambdaLe := hΛ }
  let R' : RealizationSystem w sc' c B :=
    { evalOrZero := R.evalOrZero
      eqv := fun ha hq => R.eqv ha hq
      outputNode := fun X ha hq hX => R.outputNode X ha hq hX
      fix := fun X ha hq hX => R.fix X ha hq hX
      approx := fun X ha hq hX => hmono (R.approx X ha hq hX)
      zero := R.zero
      hApproximation8 := fun m a q _ X κ hν ha hq hX hκ => by
        have h := R.hApproximation8 m a q X κ hν ha hq hX hκ
        unfold ZeroEstimates.Field.Quantitative2.Setup2.IsGoodCombinedPoint at h ⊢
        exact ⟨h.1, hmono h.2.1, h.2.2⟩ }
  exact R'.dist_rational_box_sum_gather_le hc ha hq hn J hst he₁ hR hSecondScaleLeG hε hX hExistsApprox2

end ZetaTheory.OutputSplit.GatherComparison

end
