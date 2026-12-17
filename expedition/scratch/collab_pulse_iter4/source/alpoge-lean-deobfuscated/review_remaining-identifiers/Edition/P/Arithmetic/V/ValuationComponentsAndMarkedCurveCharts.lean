/- Reading edition
Defines valuation components, paired branches, compatible divisor sections and polynomial
charts, then specifies the algebraic and gluing conditions for marked curve atlases.
-/

import P.AdditionalResults.C.CanonicalDivisorsFromDerivations
import P.AdditionalResults.R.RiemannRochViaAdeleDuality
import P.AdditionalResults.F.FunctionFieldNormOrdersAndResidues
import P.AdditionalResults.D.DegreeOneMorphismsAndFunctionFieldTowers

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def gen (R : Subring K) (s : Set L) : Subring L := Subring.closure (algebraMap K L '' R ∪ s)

instance (R : Subring K) (s : Set L) : Algebra R (gen R s) := (((algebraMap K L).comp R.subtype).codRestrict (gen R s)
  fun a => Subring.subset_closure (.inl ⟨a, a.2, rfl⟩)).toAlgebra

def genInclusion {R : Subring K} {s t : Set L} (h : gen R s ≤ gen R t) : gen R s →ₐ[R] gen R t :=
  { Subring.inclusion h with commutes' := fun _ => rfl }

def hScaleBound10 (R : Subring K) (φ : L) : Subring L := (integralClosure (gen R {φ}) L).toSubring

def IsSubringUnit (C : Subring L) (x : L) : Prop := x ≠ 0 ∧ x ∈ C ∧ x⁻¹ ∈ C

def LiesOver3 (W : ValuationSubring K) (U : ValuationSubring L) : Prop := ∀ a, algebraMap K L a ∈ U ↔ a ∈ W

variable (K) in
def HasTranscendentalResidue (U : ValuationSubring L) (x : L) : Prop := x ∈ U ∧ ∀ a : K, 1 ≤ U.valuation (x - algebraMap K L a)

def valuationSubringOfSet (S : Set L) : ValuationSubring L := if h : ∃ U : ValuationSubring L, (U : Set L) = S then h.choose else ⊤

variable (W : ValuationSubring K)

variable (L) in
@[ext] structure ResidualTranscendentalValuation : Type where
  V : ValuationSubring L
  above : LiesOver3 W V
  hGenusBound4 : ∃ x, HasTranscendentalResidue K V x

namespace ResidualTranscendentalValuation
variable {W} (V : ResidualTranscendentalValuation L W)

abbrev residueField4 : Type := ResidueField V.V

def genericFiberProjection : W →+* V.V := ((algebraMap K L).comp W.subtype).codRestrict V.V fun a => (V.above a).2 a.2

instance : IsLocalHom V.genericFiberProjection := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
  have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
  have : algebraMap K L (a : K)⁻¹ ∈ V.V := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
  exact .of_mul_eq_one ⟨_, (V.above _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩

instance : Algebra (ResidueField W) V.residueField4 := (ResidueField.map V.genericFiberProjection).toAlgebra

def reduce2 (x : L) : V.residueField4 := if h : x ∈ V.V then residue V.V ⟨x, h⟩ else 0

def g : ℤ := genus2 (ResidueField W) V.residueField4

end ResidualTranscendentalValuation

variable (L) in
abbrev GoodReductionData : Type := Σ V : ResidualTranscendentalValuation L W, Place2 (ResidueField W) V.residueField4

def residualTranscendenceLocus (f : L) : Set (ResidualTranscendentalValuation L W) := {V | HasTranscendentalResidue K V.V f}

def compositeValuationSubring (Q : Place2 K L) : ValuationSubring L := valuationSubringOfSet {x | Q.1 x ≤ 1 ∧ Q.ev x ∈ W}

def localizedCoordinateSubring (f : L) (U : ValuationSubring L) : Subring L := Subring.closure {x | ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧
  ∃ s ∈ hScaleBound10 W.toSubring φ, U.valuation s = 1 ∧ s * x ∈ hScaleBound10 W.toSubring φ}

variable {W}

def GoodReductionData.ring (b : GoodReductionData L W) : ValuationSubring L := valuationSubringOfSet {x | x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) ≤ 1}

def GoodReductionData.localizedCoordinateSubring (b : GoodReductionData L W) (f : L) : Subring L := Pipeline.localizedCoordinateSubring W f b.ring

variable (W) in
structure MarkedReductionData (f : L) {m : ℕ} (Q : Fin m → Place2 K L) : Type where
  N : Finset (GoodReductionData L W)
  points9 : Fin m → GoodReductionData L W
  tr : Transcendental K f
  on : ∀ b ∈ N, b.1 ∈ residualTranscendenceLocus W f
  memCover : ∀ j, (points9 j).1 ∈ residualTranscendenceLocus W f
  pair : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f
  off : ∀ j, points9 j ∉ N
  inj : Function.Injective points9
  centre : ∀ j, (points9 j).localizedCoordinateSubring f = localizedCoordinateSubring W f (compositeValuationSubring W (Q j))
  count : 2 * (genus2 K L : ℤ) - 2 ≤ ∑ᶠ V ∈ residualTranscendenceLocus W f, (2 * V.g - 2) + N.card

namespace MarkedReductionData
variable {f : L} {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

def componentBranchCount (V : ResidualTranscendentalValuation L W) : ℤ := (ν.N.filter fun b => b.1 = V).card

def formally_smooth_special_fiber (V : ResidualTranscendentalValuation L W) : ℤ := ν.componentBranchCount V + (Finset.univ.filter fun j => (ν.points9 j).1 = V).card

def IsStable2 : Prop := ∀ V ∈ residualTranscendenceLocus W f, 0 < 2 * V.g - 2 + ν.formally_smooth_special_fiber V

def HasSimpleMarkedFibersAndDivisor : Prop := (∀ b, b ∈ ν.N ∨ b ∈ Set.range ν.points9 → ∃ a : K, W.valuation a = 1 ∧
  b.2.ord2 (b.1.reduce2 (f - algebraMap K L a)) = 1) ∧ ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → |b.2.ord2 (b.1.reduce2 f)| ≤ 1

end MarkedReductionData

variable (W) in
structure Preliminaries5 (f : L) : Type where
  t : Subring L → L
  D : Divisor3 K L
  E : ∀ V : ResidualTranscendentalValuation L W, Divisor3 (ResidueField W) V.residueField4
  unit : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.1.V.valuation (t (b.localizedCoordinateSubring f)) = 1
  generic2 : ∀ Q, D Q = -Q.ord2 (t (localizedCoordinateSubring W f (compositeValuationSubring W Q)))
  closed : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → E b.1 b.2 = -b.2.ord2 (b.1.reduce2 (t (b.localizedCoordinateSubring f)))

def Preliminaries5.IsCompatibleSection {f : L} (c : Preliminaries5 W f) (y : ∀ V : ResidualTranscendentalValuation L W, V.residueField4) : Prop := (∀ V ∈ residualTranscendenceLocus W f, y V ∈ riemannRochSpace (c.E V)) ∧
  ∀ b b' : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b'.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f →
    b.2.ev (y b.1 / b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) = b'.2.ev (y b'.1 / b'.1.reduce2 (c.t (b'.localizedCoordinateSubring f)))

def coeffDerivative5 (G : K[X][Y]) : K[X][Y] := G.sum fun n a => monomial n (derivative a)

def hessianDet (G : K[X][Y]) : K[X][Y] := coeffDerivative5 (coeffDerivative5 G) * derivative (derivative G) - coeffDerivative5 (derivative G) ^ 2

variable (K L) in
structure GaussianRayAgreement (m : ℕ) : Type where
  φ : L
  z : L
  G : K[X][Y]
  h : K[X][Y]
  points9 : Option (Fin m)

namespace GaussianRayAgreement
variable {m : ℕ} (c : GaussianRayAgreement K L m) (R : Subring K) (Q : Fin m → Place2 K L)

def val (p : K[X][Y]) : L := aevalAeval c.φ c.z p

abbrev ring : Subring L := gen R {c.φ, c.z, (c.val c.h)⁻¹}

def residualTerm : L := c.points9.elim 1 fun j => c.φ - algebraMap K L ((Q j).ev c.φ)

def chartRatio (d : Derivation K L L) : L := d c.φ / (c.val (derivative c.G) * c.residualTerm Q)

structure Good : Prop where
  tr : Transcendental K c.φ
  monic : c.G.Monic
  degree : c.G.natDegree = finrank K⟮c.φ⟯ L
  root : c.val c.G = 0
  top : K⟮c.φ, c.z⟯ = ⊤
  coeff : ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R
  ne : c.val c.h ≠ 0
  nodal : ∃ p ∈ ({coeffDerivative5 c.G, derivative c.G, hessianDet c.G} : Set K[X][Y]), IsSubringUnit (c.ring R) (c.val p)
  off : ∀ j, c.points9 ≠ some j → 1 < (Q j).1 c.φ ∨ (Q j).1 (c.val c.h) < 1
  point : ∀ j, c.points9 = some j → IsSubringUnit (c.ring R) (c.val (derivative c.G)) ∧
    (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
    (c.z - algebraMap K L ((Q j).ev c.z)) / c.residualTerm Q ∈ c.ring R

def PartialDerivativesGenerateUnitIdeal : Prop := ∃ α ∈ c.ring R, ∃ β ∈ c.ring R, α * c.val (coeffDerivative5 c.G) + β * c.val (derivative c.G) = 1

end GaussianRayAgreement

def InSubringSpan (R : Subring K) {n : ℕ} (e : Fin n → L) (y : L) : Prop := ∃ a : Fin n → K, (∀ i, a i ∈ R) ∧ y = ∑ i, a i • e i

def HasPolynomialTrace (φ y : L) (p : K[X]) : Prop := (Algebra.trace K⟮φ⟯ L y : L) = aeval φ p

variable (K L) in
structure ChartFamily (m : ℕ) : Type where
  n : ℕ
  e : Fin n → L
  f : L
  η : L
  toImportedCharts : Bool → Finset (GaussianRayAgreement K L m)

namespace ChartFamily
variable {m : ℕ} (Δ : ChartFamily K L m) (R : Subring K) (Q : Fin m → Place2 K L)

def φ (b : Bool) : L := if b then Δ.f⁻¹ else Δ.f

def u (b : Bool) : L := if b then Δ.η * Δ.f ^ 2 else Δ.η

abbrev ring (b : Bool) : Subring L := gen R (Set.range fun i => Δ.e i / Δ.u b)

structure Good (d : Derivation K L L) (k : ℕ) : Prop where
  tr : Transcendental K Δ.f
  indep : LinearIndependent K Δ.e
  span : ∀ C, IsDerivationDivisor d C → Submodule.span K (Set.range Δ.e) = riemannRochSpace (k • (C + ∑ j, point2 (Q j)))
  mem : ∀ b, InSubringSpan R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b
  integral : ∀ b i, Δ.e i / Δ.u b ∈ hScaleBound10 R (Δ.φ b)
  normal : ∀ b, hScaleBound10 (⊤ : Subring K) (Δ.φ b) ≤ Δ.ring ⊤ b
  chart2 : ∀ b, ∀ c ∈ Δ.toImportedCharts b, c.φ = Δ.φ b ∧ c.Good R Q ∧ c.z ∈ Δ.ring R b ∧ (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧
    IsSubringUnit (c.ring R) (Δ.u b / c.chartRatio Q d ^ k)
  cover : ∀ b, ∃ β : GaussianRayAgreement K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧ ∑ c ∈ Δ.toImportedCharts b, β c * c.val c.h = 1
  discr : ∀ b, ∃ (β : Fin (finrank K⟮Δ.φ b⟯ L) → L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ Δ.ring R b) ∧
    (∀ a a', HasPolynomialTrace (Δ.φ b) (β a * β a') (p a a')) ∧ IsSubringUnit R (p.det.coeff i)
  dual : ∃ (γ : Fin Δ.n → L) (p : Fin Δ.n → Fin Δ.n → K[X]) (i : Fin Δ.n → ℕ), (∀ a, γ a ∈ Δ.ring R false) ∧
    (∀ a a', HasPolynomialTrace Δ.f (Δ.e a / Δ.η * γ a') (p a a')) ∧ IsSubringUnit R (Matrix.of fun a a' => (p a a').coeff (i a')).det

end ChartFamily

def wittForm {F ι : Type} [Field F] (ρ : ι → F) (j : ι) : Subring F :=
  Subring.closure (Set.range (Rat.cast : ℚ → F) ∪ Set.range fun i => ρ i / ρ j)

structure FiniteChartCover {m : ℕ} (Q : Fin m → Place2 K L) (d : Derivation K L L) (k : ℕ) : Type where
  n : ℕ
  ρ : Fin n → K
  J : Finset (Fin n)
  Δ : Fin n → ChartFamily K L m
  r : Fin n → K
  ne : ∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0
  cover : ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, wittForm ρ j ≤ W.toSubring
  good : ∀ j ∈ J, (Δ j).Good (wittForm ρ j) Q d k
  glue : ∀ j ∈ J, ∀ j' ∈ J, r j' / r j ∈ wittForm ρ j ∧
    (∀ i, InSubringSpan (wittForm ρ j) (Δ j).e ((r j' / r j) • (Δ j').e i)) ∧
      ∀ b, InSubringSpan (wittForm ρ j) (Δ j).e ((r j' / r j) • (Δ j').u b)

end ArithmeticCore.Pipeline
