/- Reading edition
Defines configurations of component curves glued at paired places, node divisors, glued
section spaces, reduction models with valuations and residue maps, Gauss supremum norms,
annulus data and a derivation pairing nondegeneracy condition.
-/

import P.Arithmetic.P.PlacesDivisorsAndFramesOfFunctionFields
import P.Arithmetic.A.AveragedVolumesOverScaledPoints

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open Module
open scoped NNReal Classical

structure NodalConfiguration (L : Type) [Field L] where
  ι : Type
  [fint : Fintype ι]
  K : ι → Type
  [field : ∀ i, Field (K i)]
  [alg : ∀ i, Algebra L (K i)]
  [saturated_of_lift_base : ∀ i, IsCurveFunctionField L (K i)]
  X : ∀ i, Frame L (K i)
  other4 : (Σ i, Place5 L (K i)) → Σ i, Place5 L (K i)
  pos : Nonempty ι
  mapEq : ∀ β, other4 (other4 β) = β
  fin : {β | other4 β ≠ β}.Finite
  other : ∀ β, other4 β ≠ β → (other4 β).1 ≠ β.1

attribute [instance] NodalConfiguration.fint NodalConfiguration.field NodalConfiguration.alg NodalConfiguration.saturated_of_lift_base

namespace NodalConfiguration
variable {L : Type} [Field L] (S : NodalConfiguration L)

abbrev n : ℕ := Fintype.card S.ι

def IsConnected2 : Prop := ∀ s : Set S.ι, s.Nonempty → (∀ β : Σ i, Place5 L (S.K i), β.1 ∈ s → (S.other4 β).1 ∈ s) → s = Set.univ

abbrev ComponentPlace : Type := Σ i, Place5 L (S.K i)

def nodeSupport2 : Finset S.ComponentPlace := S.fin.toFinset

def indicatorDivisor (i : S.ι) : Divisor2 L (S.K i) := .ofFunctionOrZero fun P => if ⟨i, P⟩ ∈ S.nodeSupport2 then 1 else 0

def d (i : S.ι) : ℤ := ((S.X i).K + S.indicatorDivisor i).indexWeight

def gen (β : S.ComponentPlace) : S.K β.1 := (if β ∈ S.nodeSupport2 then β.2.uniformizer5 else 1) / (S.X β.1).D β.2.uniformizer5

def gluedDifferentials (n : ℤ) (E : ∀ i, Divisor2 L (S.K i)) : Submodule L (∀ i, S.K i) :=
  .span L {q | (∀ i, q i ∈ (S.X i).R n (n • S.indicatorDivisor i + E i)) ∧ ∀ β ∈ S.nodeSupport2,
    β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.other4 β).2.val (q (S.other4 β).1 * S.gen (S.other4 β) ^ n)}

def IsStableDegreeData : Prop := (∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → genus2 L (S.K i) = 0)) ∧
  ∀ β ∈ S.nodeSupport2, S.d β.1 = 0 ↔ 0 < S.d (S.other4 β).1

def positiveDegreeBranches : Finset S.ComponentPlace := S.nodeSupport2.filter fun β => 0 < S.d β.1

def proximity2 (β : S.ComponentPlace) : S.ComponentPlace :=
  if h : ∃ β' ∈ S.nodeSupport2, β' ≠ β ∧ (S.other4 β').1 = (S.other4 β).1 then h.choose else β

end NodalConfiguration

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

variable (F) in
structure ReductionData5 (S : NodalConfiguration L) where
  v : S.ι → Valuation F ℝ≥0
  red : ∀ i, F → S.K i
  z : S.ι → F

variable (Ω F) in
structure GaussianRayAgreement (S : NodalConfiguration L) extends ReductionData5 F S where
  sp : Place5 Ω F → S.ComponentPlace
  par : S.ComponentPlace → F

namespace GaussianRayAgreement
variable {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (X : Frame Ω F)

def Over (x : Place5 Ω F) (β : S.ComponentPlace) : Prop := M.sp x = β ∨ M.sp x = S.other4 β

def CoordPolynomial (β : S.ComponentPlace) : Set F := {a | (∀ x, M.Over x β → x.OrderAtLeast3 0 a) ∧ M.v β.1 a ≤ 1 ∧ M.v (S.other4 β).1 a ≤ 1}

def branchLength (β : S.ComponentPlace) : ℝ := size2 (M.v (S.other4 β).1 (M.par β))

def branchLengthPairSum (β : S.ComponentPlace) : ℝ := M.branchLength β + M.branchLength (S.proximity2 β)

def total_layout_size_le : ℝ := (∑ β ∈ S.nodeSupport2, M.branchLength β) / 2

def gen (β : S.ComponentPlace) : F := (if β ∈ S.nodeSupport2 then M.par β else 1) / X.D (M.par β)

def differentialNorm (n : ℤ) (i : S.ι) (q : F) : ℝ≥0 := M.v i (q / X.D (M.z i) ^ n)

def reduceQuotientByDerivPow (n : ℤ) (q : F) (i : S.ι) : S.K i := M.red i (q / X.D (M.z i) ^ n)

def push (E : Divisor2 Ω F) (i : S.ι) : Divisor2 L (S.K i) :=
  .ofFunctionOrZero fun P => E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0

end GaussianRayAgreement

structure IsReductionModel (b : Valuation Ω ℝ≥0) {S : NodalConfiguration L} (M : ReductionData5 F S) : Prop where
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c
  inj : Function.Injective M.v
  mulLe : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f + f') = M.red i f + M.red i f'
  addLe : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f * f') = M.red i f * M.red i f'
  chartRegular : ∀ i c, M.red i (algebraMap Ω F (algebraMap L Ω c)) = algebraMap L (S.K i) c
  regularMem : ∀ i f, M.v i f ≤ 1 → (M.red i f = 0 ↔ M.v i f < 1)
  evaluate3 : ∀ i y, ∃ f, M.v i f ≤ 1 ∧ M.red i f = y
  frame : ∀ i, M.v i (M.z i) ≤ 1 ∧ M.red i (M.z i) = (S.X i).x

structure IsAdaptedModel (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) : Prop
    extends IsReductionModel b M.toReductionData5 where
  group : ∀ i f, ∃ c, M.v i f = b c
  exists_dualising_nodal_derivation2 : ∀ i (a : Derivation ℤ F F), (∀ c, M.v i (a (algebraMap Ω F c)) ≤ b c) → M.v i (a (M.z i)) ≤ 1 →
    ∀ f, M.v i (a f) ≤ M.v i f
  exists_gauss_norm_eq_weighted_coeff : ∀ β, ∃ x, M.Over x β
  value : ∀ β, ∀ a ∈ M.CoordPolynomial β, β.2.OrderAtLeast3 0 (M.red β.1 a) ∧
    ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1
  lift : ∀ (β : S.ComponentPlace) y, β.2.OrderAtLeast3 0 y → ∃ a ∈ M.CoordPolynomial β, M.red β.1 a = y ∧
    (β ∈ S.nodeSupport2 → M.red (S.other4 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.other4 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.order3 a = β.2.order3 (M.red β.1 (c • a)) +
      if β ∈ S.nodeSupport2 then (S.other4 β).2.order3 (M.red (S.other4 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.CoordPolynomial β ∧ β.2.order3 (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.nodeSupport2 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.other4 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.CoordPolynomial β, w a ≤ 1
  count : 2 * (genus2 Ω F + S.n) = 2 * ∑ i, genus2 L (S.K i) + S.nodeSupport2.card + 2
  dim : ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
    HasOrthogonalBasis b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def IsGaussValuation2 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ c, w (algebraMap Ω F c) = b c ∧ w (z - algebraMap Ω F c) = max 1 (b c)

def gaussSupNorm (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (q : F) : ℝ≥0 :=
  sSup {s | ∃ w z, IsGaussValuation2 b w z ∧ s = w (q / X.D z ^ n)}

variable (L) in
def delta (X : Frame Ω F) (b : Valuation Ω ℝ≥0) : ℝ :=
  sInf {s | ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel X b M ∧ S.IsStableDegreeData ∧ s = M.total_layout_size_le}

structure NodeAnnulusData (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (β : S.ComponentPlace) (η : ℝ)
    (m : Valuation F ℝ≥0) (x y : F) (c : Ω) (A : Subring F) : Prop where
  size : c ≠ 0 ∧ b c < 1 ∧ M.branchLengthPairSum β - η ≤ 2 * size2 (b c) ∧ 2 * size2 (b c) ≤ M.branchLengthPairSum β
  mul : x * y = algebraMap Ω F (c ^ 2)
  taylorGaussNorm : IsGaussValuation2 b m (x / algebraMap Ω F c)
  le : ∀ a ∈ A, m a ≤ 1
  split : ∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap Ω F e + x * a' + y * a''
  exists_dualising_nodal_derivation2 : ∀ f, m (x * X.D f / X.D x) ≤ m f
  unitSubmodule : ∀ W : Submodule Ω F, Module.Finite Ω W → HasOrthogonalBasis b m W
  form : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, gaussSupNorm X n b q ≤ 1 → q * (x / X.D x) ^ n ∈ A ∧
    (M.reduceQuotientByDerivPow X n q β.1 ≠ 0 →
      size2 (m (q * (x / X.D x) ^ n)) ≤ β.2.order3 (M.reduceQuotientByDerivPow X n q β.1 * S.gen β ^ n) * ((M.branchLengthPairSum β + η) / 2))

variable (L F) in
structure WeightedCopyFamily (t : Ω) where
  N : FiniteIntermediateField L t
  X : Frame Ω F
  ρ : (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F)
  hFixed66 : ∀ γ c, ρ γ (algebraMap Ω F c) = algebraMap Ω F (γ c)
  fix : ∀ γ, ρ γ X.x = X.x
  cont : ∀ f, ∃ N' : FiniteIntermediateField L t, ∀ γ, (∀ a ∈ N'.1, γ a = a) → ρ γ f = f

namespace WeightedCopyFamily
variable {t : Ω} (C : WeightedCopyFamily L F t)

def ν (n : ℤ) (b : NormalizedPlace L t) : F → ℝ≥0 := gaussSupNorm C.X n b.1

def HasInvariantValuations (b : NormalizedPlace L t) {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.IsPullbackBy γ b → ∀ i, ∃ j, ∀ f, M.v j (C.ρ γ f) = M.v i f

def Good (b : NormalizedPlace L t) : Prop := ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M ∧ S.nodeSupport2 = ∅ ∧
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.IsPullbackBy γ b → ∀ i f, M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1

def hat (n : ℤ) (b : NormalizedPlace L t) : F → ℝ≥0 := spanGauge b.1 {q | q ∈ C.X.R n 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν n b q ≤ 1}

def meanDelta : ℝ := mean2 fun b : NormalizedPlace L t => delta L C.X b.1

def la : ℝ := (avgLogCovolume (C.ν 2) (C.X.R 2 0) + C.meanDelta) / 13

def twelveLambdaSubMeanDelta : ℝ := 12 * C.la - C.meanDelta

end WeightedCopyFamily

def derivationResidueSum (X : Frame Ω F) (a : Derivation ℤ F F) (q : F) : Ω := ∑ᶠ P : Place5 Ω F, X.residue4 P (q * a P.uniformizer5 / X.D P.uniformizer5)

def ExtendsDerivation (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) : Prop := ∀ c, a (algebraMap Ω F c) = algebraMap Ω F (d c)

def IsPairingNondegenerate (X : Frame Ω F) : Prop :=
  ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, ExtendsDerivation d a → derivationResidueSum X a q = 0) → q = 0

end ArithmeticCore.ValuedFunctionFields
