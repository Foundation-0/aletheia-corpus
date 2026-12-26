/- Reading edition
Sets up integer matrix tuples, algebraic relations among entries, localization submodules
and coordinate data for Hecke incidence points, then reduces modular incidence counting to
a chain of stated reduction steps.
-/

import Mathlib
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.U.UltrafilterPointFamilyFramework
import P.AdditionalResults.T.TowerArgumentStatementInterfaces
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.GL

noncomputable section

open Filter Topology ModularFiniteness.F

structure GaussianFiltrationData where
  n : ℕ
  generators6 : Finset (MvPolynomial (Fin n) ℂ)
  a : Fin n → Fin n
  fiberTranslationCentralizer : Finset (Fin n)
  hIdem9 : ∀ i, a (a i) = a i
  hNonzero28 : ∀ i, a i ∈ fiberTranslationCentralizer → i ∈ fiberTranslationCentralizer

abbrev IsSeparatelyHolomorphic (n : ℕ) : Type := Fin n × Fin 2 × Fin 2

abbrev MatrixTuple (n : ℕ) : Type := Fin n → Matrix (Fin 2) (Fin 2) ℤ

abbrev IntegerMatrixFamily (n : ℕ) : Type := ℕ → X n 0 → MatrixTuple n

def toC {n : ℕ} (g : MatrixTuple n) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => (g i).map (fun x : ℤ => (x : ℂ))

def toR {n : ℕ} (g : MatrixTuple n) : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => (g i).map (fun x : ℤ => (x : ℝ))

def entryCoords {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : IsSeparatelyHolomorphic n → ℂ :=
  fun e => G e.1 e.2.1 e.2.2

def intEntryCoords {n : ℕ} (g : MatrixTuple n) : IsSeparatelyHolomorphic n → ℂ := entryCoords (toC g)

def isBoundedHeckeWitness (D : GaussianFiltrationData) (T : ℝ) (N : Fin D.n → ℕ) (g : MatrixTuple D.n) (z : Fin D.n → ℂ) : Prop :=
  (∀ (i : Fin D.n) (r s : Fin 2), |((g i r s : ℤ) : ℝ)| ≤ T) ∧ (∀ i, (g i).det = (N i : ℤ)) ∧
    IsModularIncidence D.generators6 D.a D.fiberTranslationCentralizer (toR g) z

def baseMultiplicity (T : ℕ → ℝ) : Prop := Tendsto T PointCountHypotheses atTop ∧ ∀ m, 1 ≤ T m

def IsRegularResolution (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n) : Prop :=
  On2 S (fun m x => isBoundedHeckeWitness D (T m) (N m) (g m x) x.1 ∧ ¬ LocalModelGrowth D.generators6 D.a D.fiberTranslationCentralizer x.1)

def eventuallyConstantMatrices {n : ℕ} (S : SetSequence n 0) (g : IntegerMatrixFamily n) : Prop :=
  ∀ᶠ m in PointCountHypotheses, ∃ g₀ : MatrixTuple n, ∀ x ∈ S m, g m x = g₀

def hasRelationOfDegree {n : ℕ} (δ : ℕ) (S : SetSequence n 0) (g : IntegerMatrixFamily n) (J : Finset (IsSeparatelyHolomorphic n)) : Prop :=
  ∀ᶠ m in PointCountHypotheses, ∃ G : MvPolynomial (IsSeparatelyHolomorphic n) ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (intEntryCoords (g m x)) G = 0

def HasDegreeBound {n : ℕ} (S : SetSequence n 0) (g : IntegerMatrixFamily n) (J : Finset (IsSeparatelyHolomorphic n)) : Prop := ∃ δ : ℕ, hasRelationOfDegree δ S g J

def relationsOnAllSubsets {n : ℕ} (S : SetSequence n 0) (g : IntegerMatrixFamily n) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset (IsSeparatelyHolomorphic n), J.card = k + 1 → hasRelationOfDegree δ S g J

def leadingPartIn {n : ℕ} (j : IsSeparatelyHolomorphic n) (G : MvPolynomial (IsSeparatelyHolomorphic n) ℂ) : MvPolynomial (IsSeparatelyHolomorphic n) ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

def countingOfNoLargeFamily : Prop :=
  (∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n),
    baseMultiplicity T → IsRegularResolution D T N S g → EventuallyPowerLowerBound T S → False) → ModularFiniteness.ModularIncidenceCounting

def nonCentralizerFixedIndices (D : GaussianFiltrationData) : Finset (Fin D.n) := Finset.univ.filter (fun i => D.a i = i ∧ i ∉ D.fiberTranslationCentralizer)

def DivisorBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((N.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε

def ExistsHeightPartition : Prop :=
  pigeonholeLargeSubfamily → ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n),
    baseMultiplicity T → IsRegularResolution D T N S g → EventuallyPowerLowerBound T S →
    ∃ (S' : SetSequence D.n 0) (Ti : Finset (Fin D.n)), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ Ti ⊆ nonCentralizerFixedIndices D ∧
      On2 S' (fun m x => ∀ i ∈ nonCentralizerFixedIndices D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

def TriangularizationStatement : Prop :=
  ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (Ti : Finset (Fin D.n)), baseMultiplicity T → IsRegularResolution D T N S g → Ti ⊆ nonCentralizerFixedIndices D →
    On2 S (fun m x => ∀ i ∈ nonCentralizerFixedIndices D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti)) →
    On2 S (fun m x => ∀ i : Fin D.n,
      (D.a i ∈ Ti → g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) ∧
      (D.a i ∉ Ti → ‖x.1 i‖ ≤ T m ^ 6))

def diagonalEntriesStabilize : Prop :=
  pigeonholeLargeSubfamily → coveringLargeSubfamily → DivisorBound → ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0)
    (g : IntegerMatrixFamily D.n) (I : Finset (Fin D.n)), baseMultiplicity T → IsRegularResolution D T N S g → EventuallyPowerLowerBound T S →
    On2 S (fun m x => ∀ i ∈ I, g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) →
    ∃ (S' : SetSequence D.n 0) (A_comp_add hInvol : ℕ → Fin D.n → ℤ), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧
      On2 S' (fun m x => ∀ i ∈ I, g m x i 0 0 = A_comp_add m i ∧ g m x i 1 1 = hInvol m i)

def HasUpperTriangularForm (D : GaussianFiltrationData) (T : ℕ → ℝ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n) (I : Finset (Fin D.n))
    (A_comp_add hInvol : ℕ → Fin D.n → ℤ) : Prop :=
  (∀ i, i ∈ I ↔ D.a i ∈ I) ∧ Disjoint I D.fiberTranslationCentralizer ∧
    On2 S (fun m x => ∀ i : Fin D.n,
      (i ∈ I → g m x i 1 0 = 0 ∧ g m x i 0 0 = A_comp_add m i ∧ g m x i 1 1 = hInvol m i) ∧
      (i ∉ I → ‖x.1 i‖ ≤ T m ^ 6))

def nearlyConstantImDirections {n : ℕ} (T : ℕ → ℝ) (S : SetSequence n 0) : Set (Fin n → ℚ) :=
  {μ | ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ c : ℝ, ∀ x ∈ S m,
    |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η}

def Loc {n : ℕ} (T : ℕ → ℝ) (S : SetSequence n 0) : Submodule ℚ (Fin n → ℚ) where
  carrier := nearlyConstantImDirections T S
  zero_mem' := by
    intro η _
    refine ⟨0, Filter.Eventually.of_forall fun m => ⟨0, fun x _ => ?_⟩⟩
    simp
  add_mem' := by
    intro μ ν hμ hν η hη
    obtain ⟨C1, h1⟩ := hμ η hη
    obtain ⟨nuConstant, h2⟩ := hν η hη
    refine ⟨C1 + nuConstant, (h1.and h2).mono fun m hm => ?_⟩
    obtain ⟨⟨c1, hc1⟩, ⟨c2, hSecondBound⟩⟩ := hm
    refine ⟨c1 + c2, fun x hx => ?_⟩
    have e : ∑ j, (((μ + ν) j : ℚ) : ℝ) * (x.1 j).im =
        (∑ j, (μ j : ℝ) * (x.1 j).im) + ∑ j, (ν j : ℝ) * (x.1 j).im := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Rat.cast_add, add_mul]
    have a1 := abs_le.mp (hc1 x hx)
    have a2 := abs_le.mp (hSecondBound x hx)
    have e2 : (C1 + nuConstant) * T m ^ η = C1 * T m ^ η + nuConstant * T m ^ η := by ring
    rw [e, abs_le, e2]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  smul_mem' := by
    intro q μ hμ η hη
    obtain ⟨C, h⟩ := hμ η hη
    refine ⟨|(q : ℝ)| * C, h.mono fun m hm => ?_⟩
    obtain ⟨c, hc⟩ := hm
    refine ⟨(q : ℝ) * c, fun x hx => ?_⟩
    have e : ∑ j, (((q • μ) j : ℚ) : ℝ) * (x.1 j).im = (q : ℝ) * ∑ j, (μ j : ℝ) * (x.1 j).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      ring
    rw [e, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)

def isLocStable {n : ℕ} (T : ℕ → ℝ) (S : SetSequence n 0) : Prop :=
  ∀ S' : SetSequence n 0, boundedSubdatumEmbedding S' S → EventuallyPowerLowerBound T S' → Loc T S' = Loc T S

def existsLocStableSubfamily : Prop :=
  ∀ (n : ℕ) (T : ℕ → ℝ) (S : SetSequence n 0), EventuallyPowerLowerBound T S → ∃ S' : SetSequence n 0, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ isLocStable T S'

theorem isLocStable_mono {n : ℕ} {T : ℕ → ℝ} {S S' : SetSequence n 0} (h : isLocStable T S) (hs : boundedSubdatumEmbedding S' S)
    (hb : EventuallyPowerLowerBound T S') : isLocStable T S' :=
  fun S'' hs' hb' => (h S'' (fun m => (hs' m).trans (hs m)) hb').trans (h S' hs hb).symm

def unlocalizedCoordsHaveLargeIm : Prop :=
  pigeonholeLargeSubfamily → ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n),
    baseMultiplicity T → IsRegularResolution D T N S g → EventuallyPowerLowerBound T S → isLocStable T S →
    ∃ S' : SetSequence D.n 0, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ ∀ j : Fin D.n,
      (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S → On2 S' (fun m x => BoxInputIndex T m < (x.1 j).im)

def isHeckeCorrespondencePoint (D : GaussianFiltrationData) (G : Fin D.n → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin D.n → ℂ) : Prop :=
  jMap z ∈ commonZeros D.generators6 ∧ ∀ i : Fin D.n, 0 < (z i).im ∧ (G i).det ≠ 0 ∧
    G i 0 0 * z (D.a i) + G i 0 1 = z i * (G i 1 0 * z (D.a i) + G i 1 1) ∧
    (i ∈ D.fiberTranslationCentralizer → G i 1 0 ≠ 0)

structure ReductionData2 (D : GaussianFiltrationData) where
  bigN : ℕ
  ℓ : ℕ
  numRelations : ℕ
  add7 : ℕ
  emb : ℕ → X D.n 0 → X bigN ℓ
  basePoint11 : ℕ → X bigN ℓ → Fin D.n → Matrix (Fin 2) (Fin 2) ℂ
  zeta : ℕ → X bigN ℓ → Fin D.n → ℂ
  f : Fin add7 → ℕ → X bigN ℓ → ℂ
  h : ℕ → X bigN ℓ →ₗ[ℂ] (Fin numRelations → ℂ)
  eg : IsSeparatelyHolomorphic D.n → Fin bigN
  hStepAux5 : ℕ → IsSeparatelyHolomorphic D.n → ℤ
  SymplecticGrowth : Fin ℓ → Fin D.n → ℚ

open Classical in
def ReductionData2.xLeft {D : GaussianFiltrationData} (Frame2 : ReductionData2 D) (S : SetSequence D.n 0) : SetSequence Frame2.bigN Frame2.ℓ :=
  fun m => (S m).image (Frame2.emb m)

open Classical in
def ReductionData2.pull {D : GaussianFiltrationData} (Frame2 : ReductionData2 D) (S : SetSequence D.n 0) (S' : SetSequence Frame2.bigN Frame2.ℓ) : SetSequence D.n 0 :=
  fun m => (S m).filter (fun x => Frame2.emb m x ∈ S' m)

structure ReductionData2.Spec {D : GaussianFiltrationData} (Frame2 : ReductionData2 D) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0)
    (g : IntegerMatrixFamily D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) : Prop where
  inj : ∀ m, Set.InjOn (Frame2.emb m) (S m : Set (X D.n 0))
  base : Base T (Frame2.xLeft S)
  filtration3 : ∀ i, isModelledFunction T (Frame2.xLeft S) (Frame2.f i)
  definable : ∀ i, On2 (Frame2.xLeft S) (fun m x => Frame2.f i m x = 0)
  embedding2 : ∀ e, ∃ i, ∀ m x, Frame2.f i m x = MvPolynomial.eval (entryCoords (Frame2.basePoint11 m x)) (Pm e m)
  firstMem : ∀ m, ∀ x ∈ S m, Frame2.basePoint11 m (Frame2.emb m x) = toC (g m x)
  decompMem : ∀ m, ∀ x ∈ S m, Frame2.zeta m (Frame2.emb m x) = x.1
  egInjective : Function.Injective Frame2.eg
  applyEq : ∀ m x (e : IsSeparatelyHolomorphic D.n),
    entryCoords (Frame2.basePoint11 m x) e = (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (Frame2.eg e)
  cardLe3 : ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ (zeta7 : Fin D.n → ℂ) (projMap3 : X Frame2.bigN Frame2.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
    (∀ x, Frame2.zeta m x = zeta7 + projMap3 x) ∧ ∀ x, ‖projMap3 x‖ ≤ T m ^ C * ‖x‖
  coeff_operator_eigen_eq : ∀ m x, x.2 = fun i => ∑ j, ((Frame2.SymplecticGrowth i j : ℚ) : ℂ) * Frame2.zeta m x j
  finrank_add_eq : Frame2.ℓ + Module.finrank ℚ Λ = D.n
  linearComboNotMem : ∀ κ : Fin Frame2.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • Frame2.SymplecticGrowth i) ∉ Λ
  rankLe : Frame2.numRelations ≤ Frame2.ℓ
  separated2 : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ Frame2.xLeft S m, ∀ x' ∈ Frame2.xLeft S m, Frame2.h m x = Frame2.h m x'
  h_bound : Frame2.numRelations = Frame2.ℓ → ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∀ x x' : X Frame2.bigN Frame2.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖Frame2.h m x - Frame2.h m x'‖)
  encode : ∀ᶠ m in PointCountHypotheses, ∀ x₀ ∈ Frame2.xLeft S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Frame2.f i m x = 0) →
    Frame2.h m x = Frame2.h m x₀ → isHeckeCorrespondencePoint D (Frame2.basePoint11 m x) (Frame2.zeta m x)
  torsion_card_eq_of_base_change : ∀ᶠ m in PointCountHypotheses, ∀ x₀ ∈ Frame2.xLeft S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Frame2.f i m x = 0) →
    Frame2.h m x = Frame2.h m x₀ → Frame2.basePoint11 m x = Frame2.basePoint11 m x₀ → Frame2.zeta m x = Frame2.zeta m x₀ → x = x₀

def ValuationFieldModels : Prop :=
  pigeonholeLargeSubfamily → coveringLargeSubfamily → ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (I : Finset (Fin D.n)) (A_comp_add hInvol : ℕ → Fin D.n → ℤ),
    baseMultiplicity T → IsRegularResolution D T N S g → EventuallyPowerLowerBound T S → HasUpperTriangularForm D T S g I A_comp_add hInvol →
    (∀ j : Fin D.n, (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S →
      On2 S (fun m x => BoxInputIndex T m < (x.1 j).im)) →
    ∀ (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, On2 S (fun m x => MvPolynomial.eval (intEntryCoords (g m x)) (Pm e m) = 0)) →
    ∃ (S' : SetSequence D.n 0) (Frame2 : ReductionData2 D), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ Frame2.Spec T N S' g (Loc T S) Pm

def concentrateNearBasePoint : Prop :=
  pigeonholeLargeSubfamily → coveringLargeSubfamily → ∀ (α : Type) (T : ℕ → ℝ), baseMultiplicity T → ∀ (S : FinsetSequence α) (k : ℕ)
    (φ : Fin k → ℕ → α → ℂ),
    (∀ i, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C * T m ^ η) →
    EventuallyPowerLowerBound T S → ∃ (S' : FinsetSequence α) (x0 : ℕ → α) (η' : ℝ), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ 0 < η' ∧
      (∀ᶠ m in PointCountHypotheses, x0 m ∈ S' m) ∧ ∀ i, On2 S' (fun m x => ‖φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η'))

def qExpansionModelled : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), baseMultiplicity T → ∀ S : SetSequence N ℓ, Base T S →
    ∀ (zeta7 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ),
      AnalyticOnNhd ℂ φ (Metric.ball 0 1) →
      ((κ' = 0 ∧ ∀ᶠ m in PointCountHypotheses, ‖hIdem4 (zeta7 m)‖ ≤ 1 / 2) ∨
        On2 S (fun m x => BoxInputIndex T m < (zeta7 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) →
      isModelledFunction T S (fun m x => φ (hIdem4 (zeta7 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i)))

def selectIndependentRows : Prop :=
  ∀ (n ℓ : ℕ) (T : ℕ → ℝ), baseMultiplicity T → ∀ (ε : ℕ → Fin n → Fin ℓ → ℚ) (d0 : ℕ), 1 ≤ d0 →
    (∀ m i l, ∃ z : ℤ, (d0 : ℚ) * ε m i l = z) →
    ∀ C : ℝ, (∀ᶠ m in PointCountHypotheses, ∀ i l, |((ε m i l : ℚ) : ℝ)| ≤ C * T m) →
    ∃ (numRelations : ℕ) (rowIndex2 : Fin numRelations → Fin n) (ρ : ℕ → Fin n → Fin numRelations → ℚ), numRelations ≤ ℓ ∧
      (∀ᶠ m in PointCountHypotheses, ∀ i, ε m i = ∑ k, ρ m i k • ε m (rowIndex2 k)) ∧
      (numRelations = ℓ → ∃ C' : ℝ, ∀ᶠ m in PointCountHypotheses, ∀ E : Fin ℓ → ℂ,
        ‖E‖ ≤ T m ^ C' * ‖fun k => ∑ l, ((ε m (rowIndex2 k) l : ℚ) : ℂ) * E l‖)

def complementBasisDecomposition : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℚ (Fin n → ℚ)),
    ∃ (s' ℓ : ℕ) (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
      (κ' : Fin n → Fin ℓ → ℚ),
      s' + ℓ = n ∧ LinearIndependent ℚ μ ∧ Submodule.span ℚ (Set.range μ) = Λ ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i) ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ Λ ↔ κ' j = 0) ∧
      (∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) ∧
      ∀ u : Fin s' → ℂ, Function.Injective fun vectors : (Fin s' → ℂ) × (Fin ℓ → ℂ) =>
        fun j => ∑ i, ((κ j i : ℚ) : ℂ) * (u i + vectors.1 i) + ∑ i, ((κ' j i : ℚ) : ℂ) * vectors.2 i

def constructCoordinatesFromTools : Prop :=
  concentrateNearBasePoint → qExpansionModelled → selectIndependentRows → complementBasisDecomposition → ModularFiniteness.F.ClosedUnderAdd → ModularFiniteness.F.ClosedUnderMul → ModularFiniteness.F.scalarMulClosed → ModularFiniteness.F.constCoordClosed → ModularFiniteness.F.subfamilyClosed → ValuationFieldModels

def coordinatesTransferProperties : Prop :=
  ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (Frame2 : ReductionData2 D),
    baseMultiplicity T → Frame2.Spec T N S g Λ Pm →
    (EventuallyPowerLowerBound T S → EventuallyPowerLowerBound T (Frame2.xLeft S)) ∧
    (∀ (k : ℕ) (indices : Fin k → IsSeparatelyHolomorphic D.n), On2 (Frame2.xLeft S) (isScaledIntegral T (Frame2.eg ∘ indices))) ∧
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → EventuallyPowerLowerBound T S' →
      boundedSubdatumEmbedding (Frame2.pull S S') S ∧ EventuallyPowerLowerBound T (Frame2.pull S S')

def characterGivesNewLocDirection : Prop :=
  ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (Frame2 : ReductionData2 D),
    baseMultiplicity T → Frame2.Spec T N S g Λ Pm → ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → hasConcentratedCharacter T S' →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (Frame2.pull S S')

def concentrationGivesNewLocDirection : Prop :=
  ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (Frame2 : ReductionData2 D),
    baseMultiplicity T → Frame2.Spec T N S g Λ Pm → Frame2.numRelations = Frame2.ℓ → 0 < Frame2.ℓ →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) →
    (∀ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ t0 : Fin Frame2.bigN → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (Frame2.pull S S')

def coordRelationPullsBack : Prop :=
  ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (Frame2 : ReductionData2 D),
    baseMultiplicity T → Frame2.Spec T N S g Λ Pm → ∀ (k : ℕ) (indices : Fin k → IsSeparatelyHolomorphic D.n), Function.Injective indices →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) →
    (∃ Dg : ℕ, ∀ᶠ m in PointCountHypotheses, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (Frame2.eg (indices i))) G = 0) →
    HasDegreeBound (Frame2.pull S S') g (Finset.univ.image indices)

def hTwoLeShift : Prop :=
  ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (Frame2 : ReductionData2 D),
    Frame2.Spec T N S g Λ Pm →
    ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∀ y : ℂ → X Frame2.bigN Frame2.ℓ, AnalyticAt ℂ y 0 → y 0 = Frame2.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧ Frame2.h m (y s) = Frame2.h m (Frame2.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Frame2.zeta m (y s) = x.1) →
      (∀ e e' : IsSeparatelyHolomorphic D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![entryCoords (Frame2.basePoint11 m (y s)) e, entryCoords (Frame2.basePoint11 m (y s)) e'] H = 0) →
      LocalModelGrowth D.generators6 D.a D.fiberTranslationCentralizer x.1

def localInjectivityOnFibres : Prop :=
  ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (Frame2 : ReductionData2 D),
    Frame2.Spec T N S g Λ Pm →
    ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∀ y : ℂ → X Frame2.bigN Frame2.ℓ, ContinuousAt y 0 → y 0 = Frame2.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧ Frame2.h m (y s) = Frame2.h m (Frame2.emb m x) ∧
        Frame2.basePoint11 m (y s) = Frame2.basePoint11 m (Frame2.emb m x) ∧ Frame2.zeta m (y s) = Frame2.zeta m (Frame2.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = Frame2.emb m x

theorem localInjectivityOnFibres_holds : localInjectivityOnFibres := by
  intro D T N S g Λ Pm Frame2 hF
  filter_upwards [hF.torsion_card_eq_of_base_change] with m hm
  intro x hx y hy hy0 hXY
  have hx' : Frame2.emb m x ∈ Frame2.xLeft S m := by
    unfold ReductionData2.xLeft
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (Frame2.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), hXY] with s hs1 hSqrtLe4
  exact hs1 hSqrtLe4.1 hSqrtLe4.2.1 hSqrtLe4.2.2.1 hSqrtLe4.2.2.2

def primeComponentCountBound : Prop :=
  ∀ (n : ℕ) (hJ8 : Finset (IsSeparatelyHolomorphic n)) (δ : ℕ), 1 ≤ δ → ∀ G : IsSeparatelyHolomorphic n → MvPolynomial (IsSeparatelyHolomorphic n) ℂ,
    (∀ j, j ∉ hJ8 → G j ≠ 0 ∧ (G j).vars ⊆ insert j hJ8 ∧ (G j).totalDegree ≤ δ) →
    ∀ Ps : Finset (Ideal (MvPolynomial (IsSeparatelyHolomorphic n) ℂ)),
      (∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ hJ8 → G j ∈ P) ∧
        ∀ F : MvPolynomial (IsSeparatelyHolomorphic n) ℂ, F.vars ⊆ hJ8 → F ∈ P → F = 0) →
      Ps.card ≤ δ ^ (4 * n)

theorem primeComponentCountBound_holds (hC : ModularFiniteness.B.primeCountBound) : primeComponentCountBound := by
  intro n hJ8 δ hδ G hG Ps hPs
  have hG' : ∀ j, j ∉ hJ8 → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑hJ8 : Set (IsSeparatelyHolomorphic n))) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC (IsSeparatelyHolomorphic n) hJ8 δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial (IsSeparatelyHolomorphic n) ℂ))) ⊆ ModularFiniteness.B.transversePrimes hJ8 G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [ModularFiniteness.B.transversePrimes, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  have hc : Fintype.card (IsSeparatelyHolomorphic n) = 4 * n := by
    simp only [IsSeparatelyHolomorphic, Fintype.card_prod, Fintype.card_fin]
    ring
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial (IsSeparatelyHolomorphic n) ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (ModularFiniteness.B.transversePrimes hJ8 G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card (IsSeparatelyHolomorphic n) - hJ8.card) := hcard
    _ ≤ δ ^ (4 * n) := Nat.pow_le_pow_right hδ (by rw [hc]; exact Nat.sub_le _ _)

def leadingPartsNonvanishing {n : ℕ} (S : SetSequence n 0) (g : IntegerMatrixFamily n) (Pm : IsSeparatelyHolomorphic n → ℕ → MvPolynomial (IsSeparatelyHolomorphic n) ℂ)
    (hJ8 : Finset (IsSeparatelyHolomorphic n)) : Prop :=
  ∀ j, j ∉ hJ8 → ∀ᶠ m in PointCountHypotheses, (Pm j m).vars ⊆ insert j hJ8 ∧
    ∀ x ∈ S m, MvPolynomial.eval (intEntryCoords (g m x)) (leadingPartIn j (Pm j m)) ≠ 0

def hasFibreCurve {N ℓ a offset18 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
      (fun i => (y u).1 (J i)) = fun i => x.1 (J i)

def hasSliceParametrization {N ℓ a offset18 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin offset18 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
    ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
      (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

def NoBadSubdatum : Prop :=
  hTwoLeShift → ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (Frame2 : ReductionData2 D)
    (k : ℕ) (indices : Fin k → IsSeparatelyHolomorphic D.n),
    baseMultiplicity T → IsRegularResolution D T N S g → Frame2.Spec T N S g Λ Pm → leadingPartsNonvanishing S g Pm (Finset.univ.image indices) →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → EventuallyPowerLowerBound T S' →
      On2 S' (hasFibreCurve Frame2.f Frame2.h (Frame2.eg ∘ indices)) → False

def SubdatumPullback : Prop :=
  primeComponentCountBound → hTwoLeShift → pigeonholeLargeSubfamily → ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0)
    (g : IntegerMatrixFamily D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (Frame2 : ReductionData2 D) (k : ℕ) (indices : Fin k → IsSeparatelyHolomorphic D.n)
    (δ : ℕ), 1 ≤ k → Function.Injective indices → baseMultiplicity T → IsRegularResolution D T N S g → Frame2.Spec T N S g Λ Pm →
    leadingPartsNonvanishing S g Pm (Finset.univ.image indices) → 1 ≤ δ → (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → EventuallyPowerLowerBound T S' →
      On2 S' (hasSliceParametrization Frame2.f Frame2.h (Frame2.eg ∘ indices)) →
      ∃ (S'' : SetSequence D.n 0) (g' : IntegerMatrixFamily D.n), boundedSubdatumEmbedding S'' (Frame2.pull S S') ∧ EventuallyPowerLowerBound T S'' ∧
        IsRegularResolution D T N S'' g' ∧ eventuallyConstantMatrices S'' g'

def relationOrLeadingPartsDichotomy : Prop :=
  pigeonholeLargeSubfamily → ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n)
    (k : ℕ) (hJ8 : Finset (IsSeparatelyHolomorphic D.n)), baseMultiplicity T → IsRegularResolution D T N S g → EventuallyPowerLowerBound T S → relationsOnAllSubsets S g k →
    hJ8.card = k →
    ∃ S' : SetSequence D.n 0, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ (HasDegreeBound S' g hJ8 ∨
      ∃ (Pm : IsSeparatelyHolomorphic D.n → ℕ → MvPolynomial (IsSeparatelyHolomorphic D.n) ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, On2 S' (fun m x => MvPolynomial.eval (intEntryCoords (g m x)) (Pm e m) = 0)) ∧
        leadingPartsNonvanishing S' g Pm hJ8)

def relationRankStep : Prop :=
  ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n) (k : ℕ)
    (hJ8 : Finset (IsSeparatelyHolomorphic D.n)), baseMultiplicity T → IsRegularResolution D T N S g → EventuallyPowerLowerBound T S → relationsOnAllSubsets S g k → hJ8.card = k →
    ∃ S' : SetSequence D.n 0, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ 1 ≤ k ∧
      (HasDegreeBound S' g hJ8 ∨ ∃ g' : IntegerMatrixFamily D.n, IsRegularResolution D T N S' g' ∧ eventuallyConstantMatrices S' g')

def relationRankStepFromTools : Prop :=
  ModularFiniteness.F.analyticFiber → primeComponentCountBound → pigeonholeLargeSubfamily → coveringLargeSubfamily → DivisorBound → ExistsHeightPartition → TriangularizationStatement → diagonalEntriesStabilize → existsLocStableSubfamily → unlocalizedCoordsHaveLargeIm → ValuationFieldModels → coordinatesTransferProperties →
    characterGivesNewLocDirection → hTwoLeShift → NoBadSubdatum → SubdatumPullback → relationOrLeadingPartsDichotomy → coordRelationPullsBack → concentrationGivesNewLocDirection → relationRankStep

theorem relationsOnAllSubsets_top {n : ℕ} (S : SetSequence n 0) (g : IntegerMatrixFamily n) : relationsOnAllSubsets S g (4 * n) := by
  refine ⟨1, le_rfl, fun J hIndexJ => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  have h2 : Fintype.card (IsSeparatelyHolomorphic n) = n * (2 * 2) := by simp [IsSeparatelyHolomorphic, Fintype.card_prod, Fintype.card_fin]
  omega

def constantImpliesRelationsZero : Prop := ∀ (n : ℕ) (S : SetSequence n 0) (g : IntegerMatrixFamily n), eventuallyConstantMatrices S g → relationsOnAllSubsets S g 0

theorem constantImpliesRelationsZero_holds : constantImpliesRelationsZero := by
  intro n S g hc
  refine ⟨1, le_rfl, fun J hIndexJ => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using hIndexJ)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (intEntryCoords g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => intEntryCoords g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (intEntryCoords g₀ e) : MvPolynomial (IsSeparatelyHolomorphic n) ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial (IsSeparatelyHolomorphic n) ℂ).totalDegree
            (MvPolynomial.C (intEntryCoords g₀ e) : MvPolynomial (IsSeparatelyHolomorphic n) ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def LocalUniformization : Prop :=
  relationRankStep → ∀ (D : GaussianFiltrationData) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SetSequence D.n 0) (g : IntegerMatrixFamily D.n),
    baseMultiplicity T → IsRegularResolution D T N S g → EventuallyPowerLowerBound T S → False

def MainReduction : Prop :=
  ModularFiniteness.F.analyticFiber → primeComponentCountBound → pigeonholeLargeSubfamily → coveringLargeSubfamily → countingOfNoLargeFamily → DivisorBound → ExistsHeightPartition → TriangularizationStatement → diagonalEntriesStabilize → existsLocStableSubfamily → unlocalizedCoordsHaveLargeIm → ValuationFieldModels →
    coordinatesTransferProperties → characterGivesNewLocDirection → hTwoLeShift → NoBadSubdatum → SubdatumPullback → relationOrLeadingPartsDichotomy → coordRelationPullsBack → concentrationGivesNewLocDirection → relationRankStepFromTools → LocalUniformization → ModularFiniteness.ModularIncidenceCounting

theorem modularCountingAssembly_holds : ModularFiniteness.GL.MainReduction := by
  intro slotDegree hSizeBound pf pc st hProbInput hExistsSample hSampleBound hExistsProbabilityBound n1 sampleDegrees hSampleComp hExistsEstimate hExistsVector hVectorComp hAOneLe hExistsRefinement hOneLeG hLogTwoLt hExistsLocalVector li hRoutingCostLe
  exact st (hRoutingCostLe (li slotDegree hSizeBound pf pc hProbInput hExistsSample hSampleBound hExistsProbabilityBound n1 sampleDegrees hSampleComp hExistsEstimate hExistsVector hVectorComp hAOneLe hExistsRefinement hOneLeG hLogTwoLt hExistsLocalVector))

end

end ModularFiniteness.GL
