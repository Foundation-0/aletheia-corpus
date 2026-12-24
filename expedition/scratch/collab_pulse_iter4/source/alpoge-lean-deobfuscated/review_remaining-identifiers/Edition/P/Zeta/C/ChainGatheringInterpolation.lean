/- Reading edition
Defines intermediate box sums that replace reduced lifts by original chain entries one at
a time and bounds endpoint distance by the sum of step bounds.
-/

module

public import P.Zeta.R.RectangleRefinementChains
public import P.ZeroEstimates.A.ApproximantPrefixReplacement

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold.RenamingApprox
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {depth6 : ℕ} {B : ℝ}

def mixedGatherSum (ℛ : RealizationSystem w sc depth6 B) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (a : ℕ → GaloisWeightFamily L) (moduli2 : ℕ → ℕ) [∀ j, NeZero (moduli2 j)]
    (v : ℕ → SampleDomain → 𝓞 L) (h : ℕ) : w.W.M.F :=
  coneSum (Finset.range G.n) fun j =>
    if j < h then ℛ.evalOrZero (a (G.n - j)) (G.stepModulus j) (G.X j) else ℛ.evalOrZero (a (G.n - j)) (moduli2 j) fun o => coordReduce (w.galoisConjugateBasis 1) (moduli2 j) (v j o)

def intMulGaloisIntegerLift (w : Setup2 L) (c' : ℤ) {q : ℕ} (residueVector : SampleDomain → ResidueVector w.D q) : SampleDomain → 𝓞 L := fun o => (c' : 𝓞 L) * w.galoisIntegerLift 1 residueVector o

def splitWeightProfile (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) {g : ExtendedGridPoint} {n R : ℕ} {component2 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ}
    (C : RectangleRefinementChain g n R component2 ϑ) (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => C.weight3 (G.n - G.insertIndex k i.1) i.2

def scaledResidueLiftFamily (w : Setup2 L) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (c' : ℤ) {q : ℕ} (residueVector : SampleDomain → ResidueVector w.D q) :
    ℕ → SampleDomain → 𝓞 L :=
  fun j => if j = G.n then w.galoisIntegerLift 1 residueVector else G.small (intMulGaloisIntegerLift w c' residueVector) j

theorem mixed_gather_zero_eq_reduced_sum (ℛ : RealizationSystem w sc depth6 B) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (a : ℕ → GaloisWeightFamily L) (moduli2 : ℕ → ℕ)
    [∀ j, NeZero (moduli2 j)] (v : ℕ → SampleDomain → 𝓞 L) :
    mixedGatherSum ℛ G a moduli2 v 0 = coneSum (Finset.range G.n) fun j =>
      ℛ.evalOrZero (a (G.n - j)) (moduli2 j) fun o => coordReduce (w.galoisConjugateBasis 1) (moduli2 j) (v j o) := by
  simp only [mixedGatherSum, Nat.not_lt_zero, if_false]

theorem mixed_gather_zero_eq_lift_sum (ℛ : RealizationSystem w sc depth6 B) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (a : ℕ → GaloisWeightFamily L) :
    mixedGatherSum ℛ G a G.M G.largeRecursionAtLevel 0 = gatheredMinorSum ℛ G a := by
  rw [mixed_gather_zero_eq_reduced_sum]
  rfl

theorem mixed_gather_full_eq_chain_sum (ℛ : RealizationSystem w sc depth6 B) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (a : ℕ → GaloisWeightFamily L) (moduli2 : ℕ → ℕ)
    [∀ j, NeZero (moduli2 j)] (v : ℕ → SampleDomain → 𝓞 L) : mixedGatherSum ℛ G a moduli2 v G.n = gatheredChainSum ℛ G a := by
  unfold mixedGatherSum gatheredChainSum coneSum
  rw [List.map_congr_left fun j hj => if_pos (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem mixed_gather_dist_le_of_step_bound {cp : PermutingSymmetry w.toExt} {p₀ : Place2 L} (S : ImportedHeightTransferSite w.toLocalExpansionData cp p₀) (β : ℝ≥0) (ℛ : RealizationSystem w sc depth6 B)
    (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) (a : ℕ → GaloisWeightFamily L) (moduli2 : ℕ → ℕ) [∀ j, NeZero (moduli2 j)] (v : ℕ → SampleDomain → 𝓞 L) (ε : ℝ)
    (hStepDistLe : ∀ k < G.n, dist (S.nu2 (β • mixedGatherSum ℛ G a moduli2 v (k + 1))) (S.nu2 (β • mixedGatherSum ℛ G a moduli2 v k)) ≤ ε) :
    dist (S.nu2 (β • mixedGatherSum ℛ G a moduli2 v 0)) (S.nu2 (β • mixedGatherSum ℛ G a moduli2 v G.n)) ≤ G.n * ε := by
  calc dist (S.nu2 (β • mixedGatherSum ℛ G a moduli2 v 0)) (S.nu2 (β • mixedGatherSum ℛ G a moduli2 v G.n))
      ≤ ∑ k ∈ Finset.range G.n, dist (S.nu2 (β • mixedGatherSum ℛ G a moduli2 v k)) (S.nu2 (β • mixedGatherSum ℛ G a moduli2 v (k + 1))) :=
        dist_le_range_sum_dist (fun k => S.nu2 (β • mixedGatherSum ℛ G a moduli2 v k)) G.n
    _ ≤ ∑ _k ∈ Finset.range G.n, ε :=
        Finset.sum_le_sum fun k hk => by rw [dist_comm]; exact hStepDistLe k (Finset.mem_range.mp hk)
    _ = G.n * ε := by simp

end ZetaTheory.SmallDigitFold.RenamingApprox
