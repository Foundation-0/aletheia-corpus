/- Reading edition
Deduces quantitative polynomial-decay approximation in Z⁻ᵏ for admissible level profiles
from a band-approximant hypothesis whenever the cover parameters satisfy sufficiently
large threshold bounds and degree limits.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.C.CatZeroSplittingDistanceBound
public import P.Zeta.S.SharedResiduesForTwoRenamings
public import P.Zeta.C.ChainEndpointAndActionDistanceBounds
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.B.BandUnionDisjointnessAndProfiles
public import P.Zeta.L.LocalStageChainWitnessConstruction
public import P.Zeta.R.RadixCombinedLiftNondegeneracy
public import P.Zeta.G.GatheredChainTailDistanceBound
public import P.Zeta.G.GatheredChainGramLowerBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.BandProfile
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem profile_approx_of_band_approximant (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (f : ZeroDensityData2.DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.ImportedChain m r f →
      E.highDigitStable m r (E.Z ^ k)⁻¹ (E.weightLevelSet f) := by
  intro k
  obtain ⟨k', c₁, hKSpec⟩ := ZeroDensityData2.descent_of_two_gram_lower_bounds (L := L) 3 k
  obtain ⟨c₂, cF, hIp⟩ := GluedChainBounds.gatheredChain_gram_lower_bound hH k'
  obtain ⟨c₃, hCThreeSpec⟩ := GluedChainBounds.dist_gatheredChain_tail_le (L := L) k'
  obtain ⟨c₄, hB⟩ := GluedChainBounds.exists_witness_of_stage_chain (L := L) cF
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r f h1 hM hmn hr hch => ?_⟩
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hBoundsThird : E.withinBounds c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hWithinFinalBound : E.withinBounds c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hδ : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (lt_of_lt_of_le one_pos hOneLeZ) _)
  obtain ⟨F, hF, rfl⟩ := hch
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · intro _ X H _
    have h0 : E.weightLevelSet (F 0) = 0 := by
      rw [hF.1]
      funext τ j μ
      simp [ZeroDensityData2.weightLevelSet]
    simp only [h0, ZeroDensityData2.restrictedGather, E.ℛ.zero, dist_self]
    exact hδ.le
  · obtain ⟨K⟩ := hB E hWithinFinalBound m r F h1 hM hmn hr1 hr hF
    have hn : K.G.n = r := K.n_eq
    have hrLeCeilZFifth : r ≤ ⌈E.Z ^ 5⌉₊ := by
      have hZCubeLeFifth : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hOneLeZ (by norm_num)
      exact_mod_cast (hr.trans hZCubeLeFifth).trans (Nat.le_ceil _)
    set A : Fin 2 → SampleDomain → ResidueVector E.w.D E.top := fun j ω =>
      coordReduce (E.w.galoisConjugateBasis 1) E.top (E.w.galoisIntegerLift 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 (K.H j) ω) with hA
    have hPairNondeg : ∀ j : Fin 2, Uniform2 fun ω => (K.Ê ω, K.H j ω) := by
      intro j
      have hU := K.exists_uniform_multiplier_of_lifts
      fin_cases j
      · exact Locality.nondegenerate_fst_of_pair (E' := fun ω => (K.H 1 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (Locality.nondegenerate_comp_equiv hU
            { toFun := fun x => ((x.1, x.2.1), x.2.2), invFun := fun y => (y.1.1, y.1.2, y.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
      · exact Locality.nondegenerate_fst_of_pair (E' := fun ω => (K.H 0 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (Locality.nondegenerate_comp_equiv hU
            { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)),
              invFun := fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hD : ∀ j : Fin 2, Uniform2 (A j) ∧ ∀ ω, E.w.galoisIntegerLift 1 (A j) ω =
        E.w.galoisIntegerLift 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 (K.H j) ω :=
      fun j => GluedChainBounds.nondeg_and_lift_radix_combine E hrLeCeilZFifth K.Ê (K.H j) (hPairNondeg j)
    have hMismatchMeasure : ∀ j : Fin 2, prob (fun ω => E.w.galoisIntegerLift 1 (A j) ω ≠
        E.w.galoisIntegerLift 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 (K.H j) ω) ≤ E.sc.τ / 4 := by
      intro j
      have hMismatchEqFalse : (fun ω => E.w.galoisIntegerLift 1 (A j) ω ≠
          E.w.galoisIntegerLift 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 (K.H j) ω) = fun _ => False :=
        funext fun ω => by simp [(hD j).2 ω]
      have h0 : prob (fun _ : SampleDomain => False) = 0 := by simp [prob]
      rw [hMismatchEqFalse, h0]
      exact div_nonneg E.sc.tauPos.le (by norm_num)
    have hip : ∀ j : Fin 2, totalCrossEnergy m (E.weightLevelSet (F r)) (E.weightLevelSet (F r)) - (E.Z ^ k')⁻¹ ≤
        pairing2 (E.S.reduce2 (SmallDigitFold.gatheredChainSum E.ℛ K.G K.C.weight3)) (E.restrictedGather (E.weightLevelSet (F r)) E.top (A j)) := by
      intro j
      refine hIp E hBoundsSecond m r F h1 hM hmn hr1 hr hF cF le_rfl K j (A j) (hD j).1 ?_
      have e : (fun ω => E.w.galoisIntegerLift 1 (A j) ω ≠
          E.w.galoisIntegerLift 1 (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) ω) =
          fun ω => E.w.galoisIntegerLift 1 (rename2 (K.g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) ω ≠
            E.w.galoisIntegerLift 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 (K.H j) ω := by
        funext ω
        rw [(hD j).2 ω, ne_comm]
      rw [e]
      exact K.agree j
    have hpre : ∀ s ≤ r, E.IsBoundedIncrementSequence m s F := fun s hs =>
      ⟨hF.1, fun i hi => hF.2.1 i (lt_of_lt_of_le hi hs), fun i hi => hF.2.2 i (le_trans hi hs)⟩
    have hWeightLevelSetSpec : ∀ s ≤ r, GaloisWeightFamily.On2 E.g m (E.weightLevelSet (F s)) := fun s hs => boundedProfile_on_of_admissible E ⟨F, hpre s hs, rfl⟩
    have hIndexSpec : ∀ i : {k : Fin K.G.n // 1 ≤ k.1}, E.SizeParams m (K.C.weight3 (K.G.n - i.1.1)) (K.G.stepModulus i.1.1) := by
      intro i
      refine ⟨h1, hmn, hM, ?_, (K.adm i.1.1 i.1.2).1⟩
      rw [K.weightEq _ (Nat.sub_le _ _)]
      exact hWeightLevelSetSpec _ (le_trans (Nat.sub_le _ _) hn.le)
    have hcard : (Fintype.card {k : Fin K.G.n // 1 ≤ k.1} : ℝ) ≤ E.Z ^ 3 := by
      refine le_trans ?_ hr
      have hc := Fintype.card_subtype_le (fun k : Fin K.G.n => 1 ≤ k.1)
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc.trans hn.le
    exact hKSpec E hBoundsFirst m r (E.weightLevelSet (F r)) (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.weight3 (K.G.n - i.1.1))
      (fun i => K.G.stepModulus i.1.1) (fun i => K.G.X i.1.1) K.Ê (K.H 0) (K.H 1) (A 0) (A 1)
      (E.S.reduce2 (SmallDigitFold.gatheredChainSum E.ℛ K.G K.C.weight3)) hcard h1 hM hmn (hWeightLevelSetSpec r le_rfl) hr hIndexSpec K.exists_uniform_multiplier_of_lifts (hD 0).1 (hD 1).1
      (hMismatchMeasure 0) (hMismatchMeasure 1) (hCThreeSpec E hBoundsThird m r F h1 hM hmn hr1 hr hF cF K) (hip 0) (hip 1)

end ZetaTheory.BandProfile

end
