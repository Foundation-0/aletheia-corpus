/- Reading edition
Defines the point space with its group action, rescaling, truncation and representatives.
It then states the axioms for a CAT(0) model with Busemann-type pairing and for
prime-weighted realizations by affine charts.
-/

module

public import P.Auxiliary.U.UltralimitConeRenamingAndTruncation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
def X : Type := S.ShiftChainCondition
instance : GramCone S.X := GramCone.ofClosedUnderOperations S.ShiftChainCondition S.zero_mem_cone S.smul_mem_cone S.box_mem_cone
instance : MulAction ProjectiveVarieties2 S.X where
  smul g x := ⟨S.renameCone g x.1, S.rename_mem_cone g x.1 x.2⟩
  one_smul x := Subtype.ext (S.renameCone_one x.1)
  mul_smul g h x := Subtype.ext (S.renameCone_mul g h x.1)
def D (x : S.X) : ℝ := S.infimalHeight x.1
def boundedStepPoints (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.boundedStepSet a}
def truncate2 (a : ℝ≥0) (x : S.X) : S.X := ⟨S.truncateCone a x.1, boundedStepSet.pairModel_property (S.truncate_mem_boundedStepSet a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem rep_spec2 (x : S.X) : S.DegreeCompatible (S.rep x) x.1 := x.2.1.choose_spec

def IntegralChangeOfBasis (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := RepresentsResidueFiltrations S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → IntegerProcess) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.PrimePowerApproximation Z E ∧ S.IntegralChangeOfBasis x fun p => S.ζ p (E p) a then
    h.2.choose
  else 0
def degree_blockSum_ge (x y z : S.A.M.F) : S.A.M.F := genericFiberOrZero S.A.mass (zeroOneInfinity ℚ) ![x, y, z] (0, 1)
def tripleNormLimit (x y z : S.X) : ℝ :=
  exists_ultrafilter_limit R.U fun i => MetricCone.norm2 (S.degree_blockSum_ge (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def normalizedPairLimit (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  exists_ultrafilter_limit R.U fun i => S.A.valuationPairingSum (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure CATZeroModel : Type 1 where
  B : Type
  [powerFourBound : MetricSpace B]
  [modelInst : CompleteCATZeroSpace B]
  [instMulAction2 : MulAction ProjectiveVarieties2 B]
  [instIsometric : IsIsometricSMul ProjectiveVarieties2 B]
  ν : S.X → B
  busemannSlope : S.X → B → ℝ
attribute [instance] CATZeroModel.powerFourBound CATZeroModel.modelInst CATZeroModel.instMulAction2 CATZeroModel.instIsometric
variable {S}
structure CATZeroModel.BoxEstimates (v : S.CATZeroModel) : Prop where
  actOn : ∀ (g : ProjectiveVarieties2) x, v.ν (g • x) = g • v.ν x
  dist_le3 : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  busemann : ∀ x, dist (v.ν x) (v.ν 0) = norm2 x
  busemann_regular : ∀ x, CompleteCATZeroSpace.isGeodesicConcave (v.busemannSlope x)
  slopeAtBase : ∀ x, v.busemannSlope x (v.ν 0) = 0
  busemann_smul_shift : ∀ (t : ℝ≥0) x p, v.busemannSlope (t • x) p = t * v.busemannSlope x p
  pairing3 : ∀ (g : ProjectiveVarieties2) x p, v.busemannSlope (g • x) (g • p) = v.busemannSlope x p
  abs_pairing_sub_le_of_volume_zero : ∀ x y p q, (v.busemannSlope x p - v.busemannSlope y p) - (v.busemannSlope x q - v.busemannSlope y q) ≤ dist x y * dist p q
  gramLe : ∀ x z, pairing2 x z ≤ v.busemannSlope x (v.ν z)
  dist_sq_le : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + norm2 x ^ 2 - 2 * v.busemannSlope x p
variable (S)
def supportFunction (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev LocalSequence := ℕ → ∀ ℓ, S.A.X ℓ
def weightedDistSq (u : ℕ → ℕ) (n n' : S.LocalSequence) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ supportFunction (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def IsBoundedVolumeZeroFamily (u : ℕ → ℕ) (n : S.LocalSequence) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).volume3 (n i ℓ) = 0) ∧
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.weightedDistSq u n (fun _ _ => ImportedChain.o) i ≤ C
variable {S}
structure PrimeWeightedRealization (u : ℕ → ℕ) (v : S.CATZeroModel) (pt : S.LocalSequence → v.B) : Prop where
  surj : ∀ p, ∃ n, S.IsBoundedVolumeZeroFamily u n ∧ pt n = p
  hDistTendsto : ∀ n n', S.IsBoundedVolumeZeroFamily u n → S.IsBoundedVolumeZeroFamily u n' →
    Tendsto (S.weightedDistSq u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  equivariant : ∀ (g : ProjectiveVarieties2) n, S.IsBoundedVolumeZeroFamily u n →
    S.IsBoundedVolumeZeroFamily u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  hBounded18 : ∀ (x : S.X) y, S.DegreeCompatible y x.1 →
    S.IsBoundedVolumeZeroFamily u (fun i ℓ => (S.A.pl ℓ).nu2 (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).nu2 (((u i).factorization ℓ : ℝ≥0) • y i)
  hTendsto15 : ∀ (x : S.X) y n, S.DegreeCompatible y x.1 → S.IsBoundedVolumeZeroFamily u n → Tendsto (fun i =>
    (∑ ℓ ∈ supportFunction (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) /
      (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.busemannSlope x (pt n)))
structure LaurentAndBoxEstimates (u : ℕ → ℕ) (v : S.CATZeroModel) : Prop where
  laurentVolumeCorrection : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0),
    S.DegreeCompatible y x.1 → S.DegreeCompatible y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (ρ i) ∧ LocalModels.IsIntegerStep (y' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i =>
        S.d.laurentVolumeCorrection (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.busemannSlope x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.DegreeCompatible y x.1 → S.DegreeCompatible y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (c * S.lam i) ∧ LocalModels.IsIntegerStep (y' i) (c * S.lam i) ∧
      S.d.boxDegreeDefect (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.busemannSlope x n + v.busemannSlope z n - e ≤ v.busemannSlope (x ⊞ z) n
end FinitePlace2

end AuxiliaryTheory.GrowthScaleModels
