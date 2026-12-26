/- Reading edition
Introduces a frame bundling auxiliary random copies with gap and size conditions, and
defines the gathered elements, averages and variance term built from them.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.B.BarycenterConcavityAndDistanceDrop
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_auxiliary_copies {D : Type} [Fintype D] [DecidableEq D] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    (X : SampleDomain → ResidueVector D q) (hX : Uniform2 X) (M : ℕ) :
    ∃ coords3 : Fin M → SampleDomain → ResidueVector D q₁, Uniform2 fun ω => (X ω, fun k => coords3 k ω) := by
  obtain ⟨E, hE, hind⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (Fin M → ResidueVector D q₁) hX.1
  exact ⟨fun k ω => E ω k, AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hX, hE, hind.symm⟩⟩

open Classical

variable (E : ZeroDensityData2 L)

instance instNonemptyX : Nonempty E.S.X := ⟨E.S.nu2 0⟩

def embedScaled (u : E.w.W.M.F) : E.S.X := E.S.nu2 (E.A • u)

structure CopyFrame where
  m : ℕ
  r : ℕ
  q : ℕ
  [hq : NeZero q]
  q₁ : ℕ
  [hq₁ : NeZero q₁]
  M : ℕ
  σ : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  f : ℕ
  X : SampleDomain → ResidueVector E.w.D q
  coords3 : Fin M → SampleDomain → ResidueVector E.w.D q₁
  q₁_eq : q₁ = q / E.Υ
  hOneLeM7 : 1 ≤ M
  hOneLeM6 : 1 ≤ m
  r_le : r ≤ m
  m_le_Z : (m : ℝ) ≤ E.Z
  m_le_n : m ≤ E.sc.n
  hAnti2 : Antitone σ
  sigma_le : ∀ j, σ j ≤ E.A
  shift_zero6 : ∀ j, r ≤ j → σ j = 0
  gap_cases : ∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)
  gap_le : ∀ j, σ j - σ (j + 1) ≤ E.bandScale (E.index7 - E.m₁)
  hIndexLt4 : i + E.m₁ < E.index7
  stage_identity : f ≤ r
  adm : IsAdmissibleExtension E.w E.sc m q
  side : E.IsAdmissibleModulus3 m (2 * r) q
  q_le_integrated_column_dimension : (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2)
  exists_uniform_multiplier_of_lifts : Uniform2 fun ω => (X ω, fun k => coords3 k ω)

namespace CopyFrame

attribute [instance] CopyFrame.hq CopyFrame.hq₁

variable {E} (F : E.CopyFrame)

def V : (L ≃ₐ[ℚ] L) × ℕ := E.frobeniusNormalize (F.τ, F.i)

def y : GaloisWeightFamily L := E.weightLevelSet (singleDepth F.τ F.i F.f)

def s : GaloisWeightFamily L := E.weightLevelSet (singleDepth F.τ F.i F.f + singleDepth F.V.1 F.V.2 F.r)

def exceptionRateNNReal : GaloisWeightFamily L := E.weight3 (E.singleSiteProfile F.σ F.r F.V)

def fixedSiteWeight : GaloisWeightFamily L := E.weight3 (E.fixedSiteProfile (fun _ => F.σ) F.r)

def c : GaloisWeightFamily L :=
  E.weight3 fun τ' j k => if (τ', j) = F.V then 0 else E.fixedSiteProfile (fun _ => F.σ) F.r τ' j k

def baseGather : E.w.W.M.F := E.ℛ.evalOrZero F.y F.q F.X

def cutAtSix : E.w.W.M.F := coneSum Finset.univ fun k => E.ℛ.evalOrZero F.y F.q₁ (F.coords3 k)

def Y : E.w.W.M.F := F.baseGather ⊞₂ F.cutAtSix

def p : E.w.W.M.F := E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k)

def gatheredCopy (k : Fin F.M) : E.w.W.M.F := E.ℛ.evalOrZero F.c F.q (E.addLiftedResidues F.X (F.coords3 k))

def C : E.w.W.M.F := coneSum Finset.univ F.gatheredCopy

def averageCopy : E.w.W.M.F := (F.M : ℝ≥0)⁻¹ • F.C

def evalNorm : ℝ := norm2 (E.ℛ.evalOrZero F.c F.q F.X)

def varianceTerm : ℝ := F.evalNorm ^ 2 * (1 - (F.M : ℝ)⁻¹)

def embeddedCopyPoint (k : Fin F.M) : E.S.X := E.embedScaled (F.p ⊞₂ F.gatheredCopy k)

def x' : E.S.X := E.embedScaled (F.p ⊞₂ F.averageCopy)

def imageBarycenter : E.S.X := Local2.BarycenterBounds.mean2 Finset.univ F.embeddedCopyPoint

end CopyFrame

end ZetaTheory.ZeroDensityData2

end
