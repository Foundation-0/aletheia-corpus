/- Reading edition
Defines the GluedChainSetup structure bundling chain gluing data, step automorphisms,
shift chain conditions, nondegeneracy of auxiliary lifts, and agreement constraints for a
local sequence cover.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.C.ChainEndpointAndActionDistanceBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GluedChainBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure GluedChainSetup (E : ZeroDensityData2 L) (m r : ℕ) (F : ℕ → ZeroDensityData2.DepthProfile L) (c : ℕ) where
  component2 : ℕ → (L ≃ₐ[ℚ] L)
  G : ChainGluingData (E.w.galoisConjugateBasis 1) E.w.supportedSet
  C : RectangleRefinementChain E.g m G.n component2 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / E.sc.T))
  q_eq : (G.q₀ : ℕ) = E.P
  n_eq : G.n = r
  hNTwo : G.N = 2
  pi_eq2 : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)
  M_eq : G.M 0 = E.top
  weightEq : ∀ i ≤ G.n, C.weight3 i = E.weightLevelSet (F i)
  admissibleScale_weightTarget : GluingChainConditions E.w G c (InfiniteDepthScaling.depth E.sc m) E.g E.p component2
  pairModel_property : ∀ i ≤ G.n, ShiftChainCondition E.w E.sc E.depth6 E.B m (C.weight3 i)
  adm : ∀ k < G.n, IsAdmissibleExtension E.w E.sc m (G.stepModulus k) ∧ IsAdmissibleExtension E.w E.sc m (G.M k)
  g : Fin 2 → RenamingGroup
  mv : ∀ j : Fin 2, ∀ k < G.n,
    rename2 (g j) (G.X k) = E.w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * E.w.galoisIntegerLift 1 (G.modulus5 j.1) o
  Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r)
  H : Fin 2 → SampleDomain → ResidueVector E.w.D (E.complementModulus r)
  exists_uniform_multiplier_of_lifts : Uniform2 fun ω => (Ê ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)
  agree : ∀ j : Fin 2, prob (fun ω =>
    E.w.galoisIntegerLift 1 (rename2 (g j) fun ω => coordReduce (E.w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 ω)) ω ≠
      E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 (H j) ω) ≤ E.sc.τ / 4

end ZetaTheory.GluedChainBounds

end
