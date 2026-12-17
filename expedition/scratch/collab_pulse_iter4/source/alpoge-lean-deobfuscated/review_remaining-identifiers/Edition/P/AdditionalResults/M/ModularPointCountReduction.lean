/- Reading edition
Sets up imported models, coordinate frames and relation rank conditions, then reduces a
subpolynomial bound on bounded solutions of modular systems to a chain of geometric and
analytic step hypotheses.
-/

import Mathlib
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.U.UltrafilterPointFamilyFramework
import P.AdditionalResults.T.TowerArgumentStatementInterfaces
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit
import P.AdditionalResults.H.HeckeIncidenceCountingFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.PointCountReduction

noncomputable section

open Filter Topology ModularFiniteness.F

def hBoxCompat {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure ImportedModel where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [eq_of_subset_dim_le : DecidableEq ι]
  L : Type
  UniformPowerComparison : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  TaggedIndex : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] ImportedModel.fin ImportedModel.eq_of_subset_dim_le

structure ImportedModel.withinBounds (M : ImportedModel) : Prop where
  hDegreeLeOne : ∀ (l : M.L) (m : ℕ) (ζ : Fin M.K → ℂ), (M.R l m ζ).totalDegree ≤ 1
  eval_relations_eq_zero : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.UniformPowerComparison m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.TaggedIndex m d ζ → M.TaggedIndex m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (hBoxCompat d') (M.R l m ζ) = 0) → M.TaggedIndex m d' ζ

def hasAlgebraicDeformation (M : ImportedModel) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ (d : ℂ → M.ι → ℂ) (ζ : ℂ → Fin M.K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), M.UniformPowerComparison m (d s) (ζ s)) ∧
    ∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

abbrev IntegerMatrixFamily (M : ImportedModel) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

def IsRegularResolution (M : ImportedModel) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) : Prop :=
  On2 S (fun m x => M.TaggedIndex m (g m x) x.1 ∧ ¬ hasAlgebraicDeformation M m x.1)

def eventuallyConstantMatrices {M : ImportedModel} (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) : Prop :=
  ∀ᶠ m in PointCountHypotheses, ∃ g₀ : M.ι → ℤ, ∀ x ∈ S m, g m x = g₀

def hasRelationOfDegree {M : ImportedModel} (δ : ℕ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (J : Finset M.ι) : Prop :=
  ∀ᶠ m in PointCountHypotheses, ∃ G : MvPolynomial M.ι ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (hBoxCompat (g m x)) G = 0

def HasDegreeBound {M : ImportedModel} (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (J : Finset M.ι) : Prop :=
  ∃ δ : ℕ, hasRelationOfDegree δ S g J

def relationsOnAllSubsets {M : ImportedModel} (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset M.ι, J.card = k + 1 → hasRelationOfDegree δ S g J

def leadingPartIn {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

theorem leadingPartIn_eq_general {n : ℕ} (j : ModularFiniteness.GL.IsSeparatelyHolomorphic n) (G : MvPolynomial (ModularFiniteness.GL.IsSeparatelyHolomorphic n) ℂ) :
    ModularFiniteness.GL.leadingPartIn j G = leadingPartIn j G := rfl

def leadingPartsNonvanishing {M : ImportedModel} (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ)
    (hJ8 : Finset M.ι) : Prop :=
  ∀ j, j ∉ hJ8 → ∀ᶠ m in PointCountHypotheses, (Pm j m).vars ⊆ insert j hJ8 ∧
    ∀ x ∈ S m, MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0

structure ReductionData2 (M : ImportedModel) where
  bigN : ℕ
  ℓ : ℕ
  numRelations : ℕ
  add7 : ℕ
  emb : ℕ → X M.K 0 → X bigN ℓ
  basePoint11 : ℕ → X bigN ℓ → M.ι → ℂ
  zeta : ℕ → X bigN ℓ → Fin M.K → ℂ
  f : Fin add7 → ℕ → X bigN ℓ → ℂ
  h : ℕ → X bigN ℓ →ₗ[ℂ] (Fin numRelations → ℂ)
  eg : M.ι → Fin bigN
  hStepAux5 : ℕ → M.ι → ℤ
  SymplecticGrowth : Fin ℓ → Fin M.K → ℚ

open Classical in
def ReductionData2.xLeft {M : ImportedModel} (Frame2 : ReductionData2 M) (S : SetSequence M.K 0) : SetSequence Frame2.bigN Frame2.ℓ :=
  fun m => (S m).image (Frame2.emb m)

open Classical in
def ReductionData2.pull {M : ImportedModel} (Frame2 : ReductionData2 M) (S : SetSequence M.K 0) (S' : SetSequence Frame2.bigN Frame2.ℓ) : SetSequence M.K 0 :=
  fun m => (S m).filter (fun x => Frame2.emb m x ∈ S' m)

structure ReductionData2.Spec {M : ImportedModel} (Frame2 : ReductionData2 M) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (Frame2.emb m) (S m : Set (X M.K 0))
  base : Base T (Frame2.xLeft S)
  filtration3 : ∀ i, isModelledFunction T (Frame2.xLeft S) (Frame2.f i)
  definable : ∀ i, On2 (Frame2.xLeft S) (fun m x => Frame2.f i m x = 0)
  embedding2 : ∀ e, ∃ i, ∀ m x, Frame2.f i m x = MvPolynomial.eval (Frame2.basePoint11 m x) (Pm e m)
  firstMem : ∀ m, ∀ x ∈ S m, Frame2.basePoint11 m (Frame2.emb m x) = hBoxCompat (g m x)
  decompMem : ∀ m, ∀ x ∈ S m, Frame2.zeta m (Frame2.emb m x) = x.1
  egInjective : Function.Injective Frame2.eg
  applyEq : ∀ m x (e : M.ι), Frame2.basePoint11 m x e = (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (Frame2.eg e)
  cardLe3 : ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ (zeta7 : Fin M.K → ℂ) (projMap3 : X Frame2.bigN Frame2.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, Frame2.zeta m x = zeta7 + projMap3 x) ∧ ∀ x, ‖projMap3 x‖ ≤ T m ^ C * ‖x‖
  coeff_operator_eigen_eq : ∀ m x, x.2 = fun i => ∑ j, ((Frame2.SymplecticGrowth i j : ℚ) : ℂ) * Frame2.zeta m x j
  finrank_add_eq : Frame2.ℓ + Module.finrank ℚ Λ = M.K
  linearComboNotMem : ∀ κ : Fin Frame2.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • Frame2.SymplecticGrowth i) ∉ Λ
  rankLe : Frame2.numRelations ≤ Frame2.ℓ
  separated2 : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ Frame2.xLeft S m, ∀ x' ∈ Frame2.xLeft S m, Frame2.h m x = Frame2.h m x'
  h_bound : Frame2.numRelations = Frame2.ℓ → ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∀ x x' : X Frame2.bigN Frame2.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖Frame2.h m x - Frame2.h m x'‖)
  encode : ∀ᶠ m in PointCountHypotheses, ∀ x₀ ∈ Frame2.xLeft S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Frame2.f i m x = 0) →
    Frame2.h m x = Frame2.h m x₀ → M.UniformPowerComparison m (Frame2.basePoint11 m x) (Frame2.zeta m x)
  torsion_card_eq_of_base_change : ∀ᶠ m in PointCountHypotheses, ∀ x₀ ∈ Frame2.xLeft S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Frame2.f i m x = 0) →
    Frame2.h m x = Frame2.h m x₀ → Frame2.basePoint11 m x = Frame2.basePoint11 m x₀ → Frame2.zeta m x = Frame2.zeta m x₀ → x = x₀

def frameExistence2 (M : ImportedModel) (T : ℕ → ℝ) : Prop :=
  ∀ (S : SetSequence M.K 0) (g : IntegerMatrixFamily M), ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution M S g → EventuallyPowerLowerBound T S → ModularFiniteness.GL.isLocStable T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, On2 S (fun m x => MvPolynomial.eval (hBoxCompat (g m x)) (Pm e m) = 0)) →
    ∃ (S' : SetSequence M.K 0) (Frame2 : ReductionData2 M), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ Frame2.Spec T S' g (ModularFiniteness.GL.Loc T S) Pm

def coordinatesTransferProperties : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M),
    ModularFiniteness.GL.baseMultiplicity T → Frame2.Spec T S g Λ Pm →
    (EventuallyPowerLowerBound T S → EventuallyPowerLowerBound T (Frame2.xLeft S)) ∧
    (∀ (k : ℕ) (indices : Fin k → M.ι), On2 (Frame2.xLeft S) (isScaledIntegral T (Frame2.eg ∘ indices))) ∧
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → EventuallyPowerLowerBound T S' →
      boundedSubdatumEmbedding (Frame2.pull S S') S ∧ EventuallyPowerLowerBound T (Frame2.pull S S')

def characterGivesNewLocDirection : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M),
    ModularFiniteness.GL.baseMultiplicity T → Frame2.Spec T S g Λ Pm → ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → hasConcentratedCharacter T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ModularFiniteness.GL.Loc T (Frame2.pull S S')

def concentrationGivesNewLocDirection : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M),
    ModularFiniteness.GL.baseMultiplicity T → Frame2.Spec T S g Λ Pm → Frame2.numRelations = Frame2.ℓ → 0 < Frame2.ℓ →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) →
    (∀ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ t0 : Fin Frame2.bigN → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ModularFiniteness.GL.Loc T (Frame2.pull S S')

def coordRelationPullsBack : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M),
    ModularFiniteness.GL.baseMultiplicity T → Frame2.Spec T S g Λ Pm → ∀ (k : ℕ) (indices : Fin k → M.ι), Function.Injective indices →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) →
    (∃ Dg : ℕ, ∀ᶠ m in PointCountHypotheses, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (Frame2.eg (indices i))) G = 0) →
    HasDegreeBound (Frame2.pull S S') g (Finset.univ.image indices)

def hTwoLeShift : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M), Frame2.Spec T S g Λ Pm →
    ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∀ y : ℂ → X Frame2.bigN Frame2.ℓ, AnalyticAt ℂ y 0 → y 0 = Frame2.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧ Frame2.h m (y s) = Frame2.h m (Frame2.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Frame2.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![Frame2.basePoint11 m (y s) e, Frame2.basePoint11 m (y s) e'] H = 0) →
      hasAlgebraicDeformation M m x.1

def NoBadSubdatum : Prop :=
  hTwoLeShift → ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M) (k : ℕ) (indices : Fin k → M.ι),
    ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution M S g → Frame2.Spec T S g Λ Pm → leadingPartsNonvanishing S g Pm (Finset.univ.image indices) →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → EventuallyPowerLowerBound T S' →
      On2 S' (ModularFiniteness.GL.hasFibreCurve Frame2.f Frame2.h (Frame2.eg ∘ indices)) → False

def SubdatumPullback : Prop :=
  ModularFiniteness.B.primeCountBound → hTwoLeShift → pigeonholeLargeSubfamily → ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M) (k : ℕ)
    (indices : Fin k → M.ι) (δ : ℕ), M.withinBounds → 1 ≤ k → Function.Injective indices → ModularFiniteness.GL.baseMultiplicity T →
    IsRegularResolution M S g → Frame2.Spec T S g Λ Pm → leadingPartsNonvanishing S g Pm (Finset.univ.image indices) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → EventuallyPowerLowerBound T S' →
      On2 S' (ModularFiniteness.GL.hasSliceParametrization Frame2.f Frame2.h (Frame2.eg ∘ indices)) →
      ∃ (S'' : SetSequence M.K 0) (g' : IntegerMatrixFamily M), boundedSubdatumEmbedding S'' (Frame2.pull S S') ∧ EventuallyPowerLowerBound T S'' ∧
        IsRegularResolution M S'' g' ∧ eventuallyConstantMatrices S'' g'

def relationOrLeadingPartsDichotomy : Prop :=
  pigeonholeLargeSubfamily → ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (k : ℕ) (hJ8 : Finset M.ι),
    ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution M S g → EventuallyPowerLowerBound T S → relationsOnAllSubsets S g k → hJ8.card = k →
    ∃ S' : SetSequence M.K 0, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ (HasDegreeBound S' g hJ8 ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, On2 S' (fun m x => MvPolynomial.eval (hBoxCompat (g m x)) (Pm e m) = 0)) ∧
        leadingPartsNonvanishing S' g Pm hJ8)

def relationRankStep (M : ImportedModel) (T : ℕ → ℝ) : Prop :=
  ∀ (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (k : ℕ) (hJ8 : Finset M.ι), ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution M S g → EventuallyPowerLowerBound T S →
    relationsOnAllSubsets S g k → hJ8.card = k →
    ∃ S' : SetSequence M.K 0, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ 1 ≤ k ∧
      (HasDegreeBound S' g hJ8 ∨ ∃ g' : IntegerMatrixFamily M, IsRegularResolution M S' g' ∧ eventuallyConstantMatrices S' g')

def relationRankStepFromTools : Prop :=
  ModularFiniteness.F.analyticFiber → ModularFiniteness.B.primeCountBound → pigeonholeLargeSubfamily → coveringLargeSubfamily → ModularFiniteness.GL.existsLocStableSubfamily → coordinatesTransferProperties → characterGivesNewLocDirection → hTwoLeShift → NoBadSubdatum → SubdatumPullback →
    relationOrLeadingPartsDichotomy → coordRelationPullsBack → concentrationGivesNewLocDirection → ∀ (M : ImportedModel) (T : ℕ → ℝ), M.withinBounds → frameExistence2 M T → relationRankStep M T

theorem relationsOnAllSubsets_top {M : ImportedModel} (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) : relationsOnAllSubsets S g (Fintype.card M.ι) := by
  refine ⟨1, le_rfl, fun J hIndexJ => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  omega

theorem relationsOnAllSubsets_zero_of_constant {M : ImportedModel} (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (hc : eventuallyConstantMatrices S g) :
    relationsOnAllSubsets S g 0 := by
  refine ⟨1, le_rfl, fun J hIndexJ => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using hIndexJ)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (hBoxCompat g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => hBoxCompat g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (hBoxCompat g₀ e) : MvPolynomial M.ι ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial M.ι ℂ).totalDegree
            (MvPolynomial.C (hBoxCompat g₀ e) : MvPolynomial M.ι ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def LocalUniformization : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ), relationRankStep M T → ∀ (S : SetSequence M.K 0) (g : IntegerMatrixFamily M),
    ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution M S g → EventuallyPowerLowerBound T S → False

def PolynomialBoundOfLogDescent : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ), M.withinBounds → ModularFiniteness.F.analyticFiber → ModularFiniteness.B.primeCountBound → pigeonholeLargeSubfamily → coveringLargeSubfamily → frameExistence2 M T →
    ∀ (S : SetSequence M.K 0) (g : IntegerMatrixFamily M), ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution M S g → EventuallyPowerLowerBound T S → False

theorem reductionImpliesMain (n1 : ModularFiniteness.GL.existsLocStableSubfamily) (exists_estimate : coordinatesTransferProperties) (exists_vector : characterGivesNewLocDirection) (hComp11 : hTwoLeShift) (hAOneLe : NoBadSubdatum) (exists_refinement2 : SubdatumPullback)
    (hOneLeG3 : relationOrLeadingPartsDichotomy) (hLogTwoLt3 : coordRelationPullsBack) (exists_local_vector : concentrationGivesNewLocDirection) (li : relationRankStepFromTools) (locUnif : LocalUniformization) : PolynomialBoundOfLogDescent := by
  intro M T hM slotDegree stabilizer_proj_eq_of_cond_indep pf pc fr S g hT hR hB
  exact locUnif M T (li slotDegree stabilizer_proj_eq_of_cond_indep pf pc n1 exists_estimate exists_vector hComp11 hAOneLe exists_refinement2 hOneLeG3 hLogTwoLt3 exists_local_vector M T hM fr) S g hT hR hB

abbrev FinSumIndex (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev MatrixCoeffIndex (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

def modular_uniform_below_budget {n k : ℕ} (ζ : FinSumIndex n k → ℂ) : FinSumIndex n k → ℂ :=
  Sum.elim (fun i => ModularFiniteness.jComplex (ζ (Sum.inl i))) (fun j => hIdem4 (ζ (Sum.inr j)))

def comm2 {c c' : ℕ} (d : MatrixCoeffIndex c c' → ℂ) (e : Fin c) (r s : Fin 2) : ℂ := d (Sum.inl (e, r, s))

def satisfiesModularSystem {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : MatrixCoeffIndex c c' → ℂ) (ζ : FinSumIndex n k → ℂ) : Prop :=
  (∀ F ∈ generators6, MvPolynomial.eval (modular_uniform_below_budget ζ) F = 0) ∧ (∀ i : Fin n, 0 < (ζ (Sum.inl i)).im) ∧
    (∀ e : Fin c, comm2 d e 0 0 * comm2 d e 1 1 - comm2 d e 0 1 * comm2 d e 1 0 ≠ 0 ∧
      comm2 d e 0 0 * ζ (Sum.inl (pr e).1) + comm2 d e 0 1 =
        ζ (Sum.inl (pr e).2) * (comm2 d e 1 0 * ζ (Sum.inl (pr e).1) + comm2 d e 1 1) ∧
      ((pr e).1 = (pr e).2 → comm2 d e 1 0 ≠ 0)) ∧
    ∀ l : Fin c', ∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j) = d (Sum.inr l)

def boundedModularSolution {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d : MatrixCoeffIndex c c' → ℤ) (ζ : FinSumIndex n k → ℂ) : Prop :=
  satisfiesModularSystem pr generators6 a (hBoxCompat d) ζ ∧ (∀ e, |((d e : ℤ) : ℝ)| ≤ T) ∧ (∀ v, ‖ζ v‖ ≤ T) ∧
    (∀ v, |(ζ v).re| ≤ 1) ∧ ∀ i : Fin n, 1 / 2 ≤ (ζ (Sum.inl i)).im

def hasAtypicalDeformation {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (p : FinSumIndex n k → ℂ) : Prop :=
  ∃ (d : ℂ → MatrixCoeffIndex c c' → ℂ) (ζ : ℂ → FinSumIndex n k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
    ζ 0 = p ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), satisfiesModularSystem pr generators6 a (d s) (ζ s)) ∧
    ∀ e e' : MatrixCoeffIndex c c', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def atypicalPointCount : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ))
    (ε : ℝ), 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (a : Fin c' → Fin k → ℤ)
      (CellAssignment : Finset (FinSumIndex n k → ℂ)), (∀ ζ ∈ CellAssignment, ∃ d : MatrixCoeffIndex c c' → ℤ, boundedModularSolution pr generators6 T a d ζ) →
      c0 * T ^ ε < (CellAssignment.card : ℝ) → ∃ p ∈ CellAssignment, hasAtypicalDeformation pr generators6 a p

def splitCoords {n k : ℕ} (x : Fin (n + k) → ℂ) : FinSumIndex n k → ℂ := fun v => x (finSumFinEquiv v)

def AugmentedCoordinateModelBound {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ)
    (ζ : FinSumIndex n k → ℂ) : Fin c ⊕ Fin c' → MvPolynomial (MatrixCoeffIndex c c') ℂ :=
  Sum.elim
    (fun e => MvPolynomial.X (Sum.inl (e, 0, 0) : MatrixCoeffIndex c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
      MvPolynomial.X (Sum.inl (e, 0, 1) : MatrixCoeffIndex c c') - MvPolynomial.C (ζ (Sum.inl (pr e).2)) *
        (MvPolynomial.X (Sum.inl (e, 1, 0) : MatrixCoeffIndex c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
          MvPolynomial.X (Sum.inl (e, 1, 1) : MatrixCoeffIndex c c')))
    (fun l => MvPolynomial.C (∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j)) -
      MvPolynomial.X (Sum.inr l : MatrixCoeffIndex c c'))

def modularModel {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) : ImportedModel where
  K := n + k
  ι := MatrixCoeffIndex c c'
  L := Fin c ⊕ Fin c'
  UniformPowerComparison m d x := satisfiesModularSystem pr generators6 (a m) d (splitCoords x)
  TaggedIndex m d x := boundedModularSolution pr generators6 (T m) (a m) d (splitCoords x)
  R l m x := AugmentedCoordinateModelBound pr (a m) (splitCoords x) l

def modelRelationsLinear : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ) (ζ : FinSumIndex n k → ℂ)
    (l : Fin c ⊕ Fin c'), (AugmentedCoordinateModelBound pr a ζ l).totalDegree ≤ 1

def modelRelationsVanish : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : MatrixCoeffIndex c c' → ℂ) (ζ : FinSumIndex n k → ℂ), satisfiesModularSystem pr generators6 a d ζ →
    ∀ l, MvPolynomial.eval d (AugmentedCoordinateModelBound pr a ζ l) = 0

def modelSwapProperty : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d d' : MatrixCoeffIndex c c' → ℤ) (ζ ζ' : FinSumIndex n k → ℂ),
    boundedModularSolution pr generators6 T a d ζ → boundedModularSolution pr generators6 T a d' ζ' → (∀ l, MvPolynomial.eval (hBoxCompat d') (AugmentedCoordinateModelBound pr a ζ l) = 0) →
    boundedModularSolution pr generators6 T a d' ζ

theorem modularModel_withinBounds (h1 : modelRelationsLinear) (h2 : modelRelationsVanish) (h3 : modelSwapProperty) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : (modularModel pr generators6 T a).withinBounds :=
  ⟨fun l m x => h1 n k c c' pr (a m) (splitCoords x) l,
    fun m d x hR l => h2 n k c c' pr generators6 (a m) d (splitCoords x) hR l,
    fun m d d' x x' h h' hr => h3 n k c c' pr generators6 (T m) (a m) d d' (splitCoords x) (splitCoords x') h h' hr⟩

def noSequenceImpliesCount : Prop :=
  (∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : SetSequence (n + k) 0) (g : IntegerMatrixFamily (modularModel pr generators6 T a)),
    ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution (modularModel pr generators6 T a) S g → EventuallyPowerLowerBound T S → False) → atypicalPointCount

def signNormalization : Prop :=
  pigeonholeLargeSubfamily → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : SetSequence (n + k) 0) (g : IntegerMatrixFamily (modularModel pr generators6 T a)),
    ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution (modularModel pr generators6 T a) S g → EventuallyPowerLowerBound T S → ModularFiniteness.GL.isLocStable T S →
    ∃ (S' : SetSequence (n + k) 0) (σ : Fin (n + k) → ℝ), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ i : Fin n, σ (Fin.castAdd k i) = 1) ∧
      ∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ ModularFiniteness.GL.Loc T S →
        On2 S' (fun m x => BoxInputIndex T m < σ j * (x.1 j).im)

def ReductionData2.hasSplitHeight {M : ImportedModel} (Frame2 : ReductionData2 M) (T : ℕ → ℝ) : Prop :=
  ∃ (hl : Frame2.numRelations = Frame2.ℓ) (indexMap12 : Fin Frame2.ℓ → Fin Frame2.bigN), ∀ (m : ℕ) (x : X Frame2.bigN Frame2.ℓ) (l : Fin Frame2.ℓ),
    Frame2.h m x (Fin.cast hl.symm l) = x.2 l - ((T m : ℝ) : ℂ) * x.1 (indexMap12 l)

def modularFrameExistence : Prop :=
  pigeonholeLargeSubfamily → coveringLargeSubfamily → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n)
    (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ)) (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ)
    (S : SetSequence (n + k) 0) (g : IntegerMatrixFamily (modularModel pr generators6 T a)) (σ : Fin (n + k) → ℝ),
    ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution (modularModel pr generators6 T a) S g → EventuallyPowerLowerBound T S →
    (∀ j, σ j = 1 ∨ σ j = -1) → (∀ i : Fin n, σ (Fin.castAdd k i) = 1) →
    (∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ ModularFiniteness.GL.Loc T S →
      On2 S (fun m x => BoxInputIndex T m < σ j * (x.1 j).im)) →
    ∀ (Pm : MatrixCoeffIndex c c' → ℕ → MvPolynomial (MatrixCoeffIndex c c') ℂ) (δ : ℕ),
      (∀ e m, (Pm e m).totalDegree ≤ δ) →
      (∀ e, On2 S (fun m x => MvPolynomial.eval (hBoxCompat (g m x)) (Pm e m) = 0)) →
      ∃ (S' : SetSequence (n + k) 0) (Frame2 : ReductionData2 (modularModel pr generators6 T a)), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧
        Frame2.Spec T S' g (ModularFiniteness.GL.Loc T S) Pm ∧ Frame2.hasSplitHeight T

def frameFromToolkit : Prop :=
  ModularFiniteness.GL.concentrateNearBasePoint → ModularFiniteness.GL.qExpansionModelled → ModularFiniteness.GL.complementBasisDecomposition → ModularFiniteness.F.ClosedUnderAdd → ModularFiniteness.F.ClosedUnderMul → ModularFiniteness.F.scalarMulClosed → ModularFiniteness.F.constCoordClosed →
    ModularFiniteness.F.subfamilyClosed → modularFrameExistence

theorem modularModel_frameExistence (hSubLe7 : signNormalization) (hComp10 : modularFrameExistence) (pf : pigeonholeLargeSubfamily) (pc : coveringLargeSubfamily) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (generators6 : Finset (MvPolynomial (FinSumIndex n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : frameExistence2 (modularModel pr generators6 T a) T := by
  intro S g hT hR hB hM Pm δ hHomogMonic hStep
  obtain ⟨S1, σ, hs1, hB1, hσ, hSigmaProp, hL⟩ := hSubLe7 pf n k c c' pr generators6 T a S g hT hR hB hM
  have hLocEq : ModularFiniteness.GL.Loc T S1 = ModularFiniteness.GL.Loc T S := hM S1 hs1 hB1
  obtain ⟨frameData, Frame2, hFrameSpec, hFrameBound, hF, -⟩ := hComp10 pf pc n k c c' pr generators6 T a S1 g σ hT (eventuallyOn_of_subfamily hR hs1) hB1
    hσ hSigmaProp (fun j hj => hL j (by rwa [hLocEq] at hj)) Pm δ hHomogMonic (fun e => eventuallyOn_of_subfamily (hStep e) hs1)
  refine ⟨frameData, Frame2, fun m => (hFrameSpec m).trans (hs1 m), hFrameBound, ?_⟩
  rw [← hLocEq]
  exact hF

theorem atypical_count_of_components (slotDegree : ModularFiniteness.F.analyticFiber) (stabilizer_proj_eq_of_cond_indep : ModularFiniteness.B.primeCountBound) (pf : pigeonholeLargeSubfamily) (pc : coveringLargeSubfamily) (desc : PolynomialBoundOfLogDescent)
    (st : noSequenceImpliesCount) (h1 : modelRelationsLinear) (h2 : modelRelationsVanish) (h3 : modelSwapProperty) (hSubLe7 : signNormalization) (hComp10 : modularFrameExistence) : atypicalPointCount :=
  st fun _ _ _ _ pr generators6 T a S g hT hR hB =>
    desc (modularModel pr generators6 T a) T (modularModel_withinBounds h1 h2 h3 pr generators6 T a) slotDegree stabilizer_proj_eq_of_cond_indep pf pc
      (modularModel_frameExistence hSubLe7 hComp10 pf pc pr generators6 T a) S g hT hR hB

def fullReductionChain : Prop :=
  ModularFiniteness.F.analyticFiber → ModularFiniteness.B.primeCountBound → pigeonholeLargeSubfamily → coveringLargeSubfamily → ModularFiniteness.GL.existsLocStableSubfamily → coordinatesTransferProperties → characterGivesNewLocDirection → hTwoLeShift → NoBadSubdatum → SubdatumPullback →
    relationOrLeadingPartsDichotomy → coordRelationPullsBack → concentrationGivesNewLocDirection → relationRankStepFromTools → LocalUniformization → noSequenceImpliesCount → modelRelationsLinear → modelRelationsVanish → modelSwapProperty → signNormalization → modularFrameExistence → atypicalPointCount

theorem fullReductionChain_holds : fullReductionChain := by
  intro slotDegree stabilizer_proj_eq_of_cond_indep pf pc n1 exists_estimate exists_vector hComp11 hAOneLe exists_refinement2 hOneLeG3 hLogTwoLt3 exists_local_vector li locUnif st h1 h2 h3 hSubLe7 hComp10
  exact atypical_count_of_components slotDegree stabilizer_proj_eq_of_cond_indep pf pc (reductionImpliesMain n1 exists_estimate exists_vector hComp11 hAOneLe exists_refinement2 hOneLeG3 hLogTwoLt3 exists_local_vector li locUnif) st h1 h2 h3 hSubLe7 hComp10

end

end ModularFiniteness.PointCountReduction
