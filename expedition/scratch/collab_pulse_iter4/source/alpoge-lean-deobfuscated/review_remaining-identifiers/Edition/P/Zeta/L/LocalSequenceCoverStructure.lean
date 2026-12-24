/- Reading edition
Packages a prime-local cover with scale bounds, Frobenius element and independence data,
and defines modular lifts, band sets, Frobenius orbit normalization, stage chains, class
masses and Gram pairings used in later estimates.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.C.CoordinateReductionMod

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def gatheredPairSet {w : Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ} (ℛ : RealizationSystem w sc c B) (g : ExtendedGridPoint) :
    Set (w.W.M.F × w.W.M.F) :=
  {y | ∃ (m q : ℕ) (_ : NeZero q) (a a' : GaloisWeightFamily L) (X : SampleDomain → ResidueVector w.D q), 1 ≤ m ∧ m ≤ sc.n ∧
    GaloisWeightFamily.On2 g m a ∧ GaloisWeightFamily.On2 g m a' ∧ IsAdmissibleExtension w sc m q ∧ Uniform2 X ∧ y = (ℛ.evalOrZero a q X, ℛ.evalOrZero a' q X)}

structure ZeroDensityData2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  w : Quantitative2.Setup2 L
  sc : InfiniteDepthScaling
  B : ℝ
  depth6 : ℕ
  ℛ : RealizationSystem w sc depth6 B
  Z : ℝ
  hundred_le : 100 ≤ Z
  scale_le_S : w.supportedSet ^ 10 ≤ Z
  hZLeNPrime : Z ≤ sc.n
  hLoPrimeBound : Real.log sc.lo ≤ Real.sqrt Z
  degreeBound11 : Real.log sc.Y ≤ Real.sqrt Z
  p : Place2 L
  primeBound : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  Frame2 : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (Frame2 • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : ExtendedGridPoint
  width_params_exist : w.HasBalancedWitness depth6 sc g
  hAdmit : g.β * sc.T ≤ B
  hKLe12 : (g.K : ℝ) ≤ Z
  scaled_bound_le : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  index7 : ℕ
  hFiberCondition : 2 ≤ N₁
  hFiberBound2 : 1 ≤ m₁
  hFiberRange : m₁ ≤ index7
  hFiberEstimate : (N₁ : ℝ) * g.η ≤ 1 / 50
  clippedFloor : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  primeField : g.K = N₁ * index7
  υ : ℕ
  hLoLower : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  hLoUpper : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  cp : PermutingSymmetry w.toExt
  S : ImportedHeightTransferSite w.toLocalExpansionData cp p
  γ : ℝ
  hRadiusPos5 : 0 < γ
  indep : Indep S (gatheredPairSet ℛ g) (g.β * Z).toNNReal sc.T γ

namespace ZeroDensityData2
variable (E : ZeroDensityData2 L)

abbrev P : ℕ := (E.p.1.P : ℕ)

def withinBounds (c : ℕ) : Prop := c ≤ E.depth6 ∧ E.Z ^ c ≤ E.sc.T ∧ E.γ ≤ (E.sc.T ^ c)⁻¹

theorem withinBounds.mono {E : ZeroDensityData2 L} {c c' : ℕ} (hc : c' ≤ c) (h : E.withinBounds c) : E.withinBounds c' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  refine ⟨le_trans hc h1, le_trans (pow_le_pow_right₀ hOneLeZ hc) h2, le_trans h3 ?_⟩
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)

def A : ℝ≥0 := (E.g.β * E.Z).toNNReal

def Υ : ℕ := E.P ^ E.υ

instance upsilon_neZero : NeZero E.Υ := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def top : ℕ := E.P ^ ⌈E.Z ^ 5⌉₊

instance top_neZero : NeZero E.top := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def AdmissibleModulus (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ q ∧ E.P ^ r * E.Υ ^ 2 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

def upper_companion (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) : SampleDomain → ResidueVector E.w.D (E.P ^ r) :=
  fun o => coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (E.w.galoisIntegerLift 1 X o)

abbrev restrictedGather (a : GaloisWeightFamily L) (q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector E.w.D q) : E.S.R.F := E.S.reduce2 (E.ℛ.evalOrZero a q X)

def liftStable (m r : ℕ) (δ : ℝ) (a : GaloisWeightFamily L) : Prop :=
  ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (X : SampleDomain → ResidueVector E.w.D q) (X' : SampleDomain → ResidueVector E.w.D q'),
    E.AdmissibleModulus m r q → E.AdmissibleModulus m r q' → Uniform2 X → Uniform2 X' →
    prob (fun o => E.upper_companion r X o ≠ E.upper_companion r X' o) ≤ E.sc.τ / 8 → dist (E.restrictedGather a q X) (E.restrictedGather a q' X') ≤ δ

def complementModulus (r : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - r)

instance complementModulus_neZero (r : ℕ) : NeZero (E.complementModulus r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def liftWithHigh (r : ℕ) (X : SampleDomain → ResidueVector E.w.D E.top) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) : SampleDomain → ResidueVector E.w.D E.top :=
  fun o j => (((E.upper_companion r X o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod E.top)

def addLiftedResidues {q q' : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (Y : SampleDomain → ResidueVector E.w.D q') : SampleDomain → ResidueVector E.w.D q :=
  fun ω j => X ω j + (((Y ω j).val : ℕ) : ZMod q)

def liftWithHighMod (r : ℕ) {q q'' : ℕ} (Y : SampleDomain → ResidueVector E.w.D q) (H : SampleDomain → ResidueVector E.w.D q'') (N : ℕ) : SampleDomain → ResidueVector E.w.D N :=
  fun ω j => (((E.upper_companion r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N)

def highDigitStable (m r : ℕ) (δ : ℝ) (a : GaloisWeightFamily L) : Prop :=
  E.AdmissibleModulus m r E.top → ∀ (X : SampleDomain → ResidueVector E.w.D E.top) (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)),
    Uniform2 (fun o => (X o, H o)) → dist (E.restrictedGather a E.top X) (E.restrictedGather a E.top (E.liftWithHigh r X H)) ≤ δ

def gradedFamily (j : ℕ) : Finset ℕ := Finset.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1)

def bandSet (j : ℕ) : Set ℝ := ⋃ t ∈ E.gradedFamily j, E.g.schemeTensor t

def bandScale (j : ℕ) : ℝ := E.g.β * Real.exp (j * E.N₁ * E.g.η)

def bandWidth : ℝ := ((E.N₁ : ℝ) - 1) * E.g.η

def frobeniusNormalize (x : (L ≃ₐ[ℚ] L) × ℕ) : (L ≃ₐ[ℚ] L) × ℕ :=
  (E.Frame2⁻¹ ^ ((E.index7 - 1 - x.2) / E.m₁) * x.1, x.2 + (E.index7 - 1 - x.2) / E.m₁ * E.m₁)

abbrev DepthProfile (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ

def weightLevelSet (f : DepthProfile L) : GaloisWeightFamily L := fun τ k μ =>
  ∑ j ∈ Finset.range E.index7, if k < f τ j then (E.bandSet j).indicator 1 μ else 0

abbrev WeightProfile (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℝ≥0

def weight3 (v : WeightProfile L) : GaloisWeightFamily L := fun τ k μ =>
  ∑ j ∈ Finset.range E.index7, v τ j k * (E.bandSet j).indicator 1 μ

open Classical in
def IsBoundedIncrementSequence (m r : ℕ) (F : ℕ → DepthProfile L) : Prop :=
  F 0 = 0 ∧ (∀ i < r, ∃ τ j, j < E.index7 ∧
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j (F i τ j + 1))) ∧
    ∀ i ≤ r, ∀ τ j, F i τ j ≤ m

def ImportedChain (m r : ℕ) (f : DepthProfile L) : Prop := ∃ F : ℕ → DepthProfile L, E.IsBoundedIncrementSequence m r F ∧ F r = f

def total_layout_size_le (f : DepthProfile L) : ℕ := ∑ τ, ∑ j ∈ Finset.range E.index7, f τ j

def disjointSupports (f f' : DepthProfile L) : Prop :=
  ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.index7 → y.2 < E.index7 → f x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 → E.frobeniusNormalize x ≠ E.frobeniusNormalize y

open Classical in
def siteImage : Finset ((L ≃ₐ[ℚ] L) × ℕ) := (Finset.univ ×ˢ Finset.range E.index7).image E.frobeniusNormalize

open Classical in
def classMass (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ :=
  ∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = V), f x.1 x.2

open Classical in
def restrictToClass (v : WeightProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) : WeightProfile L :=
  fun τ j k => if E.frobeniusNormalize (τ, j) = V then v τ j k else 0

def augmentedMatrix6 (μ : Type) [DecidableEq μ] : Matrix (Option μ) (Option μ) ℤ :=
  fun i j => if i = j ∨ (i ≠ none ∧ j = none) then 1 else 0

def matrixCombine {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ} (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) :
    ι → SampleDomain → ResidueVector E.w.D (E.P ^ r) :=
  fun i ω => ∑ j, G i j • E.upper_companion r (X j) ω

def SizeParams (m : ℕ) (a : GaloisWeightFamily L) (q : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ E.sc.n ∧ (m : ℝ) ≤ E.Z ∧ GaloisWeightFamily.On2 E.g m a ∧ IsAdmissibleExtension E.w E.sc m q

def IsFlatAt (z : E.w.W.M.F) : Prop := Small2 E.w.toExt E.sc.T z ∧ NearBoundedPoint E.w.toExt E.sc.T (E.sc.T ^ 2)⁻¹ z

def jointlyNondegenerate {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) : Prop :=
  Uniform2 (fun o i => X i o)

def combinedOutput {ν : Type} [Fintype ν] (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) : E.w.W.M.F :=
  coneSum Finset.univ fun i => E.ℛ.evalOrZero (a i) (q i) (X i)

def gramPairing {ι : Type} [Fintype ι] (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) : ℝ :=
  pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X))

end ZeroDensityData2

end ZetaTheory
