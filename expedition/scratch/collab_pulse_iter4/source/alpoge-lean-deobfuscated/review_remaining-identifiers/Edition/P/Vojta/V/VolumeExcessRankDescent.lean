/- Reading edition
Defines a rank descent scheme combining extensions of coordinate tuples, bounded first
integrals and volume excess estimates to obtain a rational row transformation bound.
-/

module
public import P.Vojta.L.LogDerivApproxAndTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

namespace Germ
variable (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ} (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K)

def RankDescentHypotheses : Prop := 𝒢.HeightBoundedValues a X L J f ∧ LinearIndependent ℚ (𝒢.derivationEvalMatrix 𝒢.D f).row ∧ 𝒢.CompleteDerivationFrame X L v u ∧
  IsLieClosed (Submodule.span 𝒢.K (Set.range v))

def HasVolumeExcess (G : ℝ) : Prop := DeterminantDecayBound (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) (𝒢.derivationEvalMatrix u f) G

def FirstIntegralCriterion : Prop := ∃ (I : Fin r → ι) (n : ℕ) (y : Fin n → 𝒢.K), logJacobianDet v (f ∘ I) ≠ 0 ∧ n ≤ a ∧
  (∀ k, 𝒢.weightedSimplex X L (y k) ∧ ∀ i, v i (y k) = 0) ∧ ∑ k, logHeight₁ (𝒢.z.val (y k)) ≤ a * J ∧ BoundedAlgebraicRelation a y (f ∘ I) f

def HasExtensionWitness (Λ : ℝ) : Prop := ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.HeightBoundedValues a X L J (Sum.elim f f') ∧
  HasShortTangentFunctional (𝒢.z.val ∘ Sum.elim f f') (𝒢.derivationEvalMatrix v (Sum.elim f f')) (Real.exp Λ)
end Germ

def up (r a : ℕ) : ℕ := (a + 3) ^ (40 * (r + 1) ^ 2)

def convolveMatrix : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r + 1, a => (endpointCutWeight (elimSizeBound r (up r (up r a)) ^ 4) 13 * convolveMatrix r (up r (up r a))) ^ (2 * r + 6)

def ExtensionOrFirstIntegrals : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] (f : ι → 𝒢.K)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a → up r a ≤ a' →
  𝒢.StronglyAdmissible a' X L (L + endpointCutWeight a' 7) J → 𝒢.RankDescentHypotheses a X L J f v u →
    𝒢.HasExtensionWitness a' X (L + endpointCutWeight a' 7) J f v (J / k) ∨ 𝒢.FirstIntegralCriterion a' X (L + endpointCutWeight a' 7) J f v

def FirstIntegralHeightBound : Prop := ∀ (𝒢 : Germ ℚ) (a a' k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  elimSizeBound r a ^ 4 ≤ a' → 𝒢.StronglyAdmissible a' X L (endpointCutWeight a' 11 * L) J → 𝒢.RankDescentHypotheses a X L J f v u →
  𝒢.FirstIntegralCriterion a X L J f v → ¬ 𝒢.HasVolumeExcess f v u (2 * J / k)

def VolumeExcessRankReduction2 : Prop := ∀ (𝒢 : Germ ℚ) (a a' k A X L r : ℕ) (J G Λ : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < k → k ≤ a →
  up r a ≤ a' → endpointCutWeight a' 10 ≤ A → 𝒢.StronglyAdmissible a' X L (A ^ (2 * r + 3) * L) J → 𝒢.RankDescentHypotheses a X L J f v u → 0 ≤ G →
  𝒢.HasVolumeExcess f v u G → -J ≤ Λ → HasShortTangentFunctional (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) (Real.exp (-Λ)) →
    ∃ (𝒢' : Germ ℚ) (X' L' n r' b : ℕ) (f' : Fin n → 𝒢'.K) (v' : Fin r' → Derivation ℚ 𝒢'.K 𝒢'.K)
      (u' : Fin b → Derivation ℚ 𝒢'.K 𝒢'.K), r' < r ∧ 𝒢'.StronglyAdmissible a' X' L' (A * L') J ∧ 𝒢'.RankDescentHypotheses a' X' L' J f' v' u' ∧
        𝒢'.HasVolumeExcess f' v' u' (G + min Λ (r * Λ) - 2 * J / k)

def VolumeExcessInductionBound : Prop := ∀ (n : ℕ) (𝒢 : Germ ℚ) (a k X L r : ℕ) (J : ℝ) (ι β : Type) [Fintype ι] [Fintype β]
  [DecidableEq β] (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), r < n → 0 < k →
  k ≤ a → 𝒢.StronglyAdmissible a X L (convolveMatrix n a * L) J → 𝒢.RankDescentHypotheses a X L J f v u → ¬ 𝒢.HasVolumeExcess f v u ((n + 2) ^ 2 * J / k)

def GermRowTransformBound : Prop := ∀ (𝒢 : Germ ℚ) (s a k X L : ℕ) (J : ℝ) (ι : Type) [Fintype ι] (f : ι → 𝒢.K), 𝒢.s ≤ s → 0 < k →
  k ≤ a → 𝒢.StronglyAdmissible a X L (convolveMatrix (s + 1) a * L) J → 𝒢.HeightBoundedValues a X L J f → LinearIndependent ℚ (𝒢.derivationEvalMatrix 𝒢.D f).row →
    HasShortTangentBasis (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix 𝒢.D f) (Real.exp ((s + 4) ^ 2 * J / k))

def RankDescentGrowthBounds : Prop := (∀ r r' a a', r ≤ r' → a ≤ a' → a ≤ up r a ∧ up r a ≤ up r' a' ∧ a ≤ elimSizeBound r a ∧
    elimSizeBound r a ≤ elimSizeBound r' a' ∧ 0 < convolveMatrix r a ∧ convolveMatrix r a ≤ convolveMatrix r' a') ∧
  ∀ r a, convolveMatrix r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3))

def FirstIntegralVolumeAssembly : Prop := stages2.ProductFormulaProperties → RationalLogTangentMatrixBounds → GermBasicProperties → PerturbationStabilityStatement → DualFrameNormalization → DualDerivationAlgIndepStatement →
  RankDescentGrowthBounds → GermLogDerivTransferStatement → TransferCertificate → FirstIntegralHeightBound
def VolumeExcessInductionAssembly : Prop := RelativeTangentHeightTransfer → GermBasicProperties → RankDescentGrowthBounds → ExtensionOrFirstIntegrals → FirstIntegralHeightBound → VolumeExcessRankReduction2 → VolumeExcessInductionBound
def GermRowTransformAssembly : Prop := RelativeTangentHeightTransfer → SmallCombinationOrRowTransform → GermBasicProperties → RankDescentGrowthBounds → VolumeExcessRankReduction2 → VolumeExcessInductionBound → GermRowTransformBound

end ArithmeticCore.V.AtlasAssembly
