module
public import AbcConjecture.NumberFields.Vojta.EffectiveSharp.Statement
public import AbcConjecture.NumberFields.Vojta.Effective.GenericPoint.Statement
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.Cartan.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffSharp
open AbcVojtaHyperbolicity NumberField MvPolynomial Module Matrix AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Field AbcNumberFields.V.Sharp
open AbcNumberFields.V.Sharp.Cartan (place)
open Fintype (card)

def IsLocal {K F : Type} [Field K] [Field F] (z : Point K F) : Prop := ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

def GenericAt (e : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : Point K F) : Prop :=
  ∀ f, AlgOfSize e y f → f ∈ z.A

structure Chart : Type 1 extends Fibration where
  γ : Type
  ι : Type
  [fintypeγ : Fintype γ]
  [fintypeι : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : Point K ℚ
  isLocal : IsLocal z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] Chart.fintypeγ Chart.fintypeι

def bound (Λ : ℝ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp Λ) fun _ => 1

def mass (E : Finset Nat.Primes) : ℝ := ∑ q ∈ E, Real.log (q : ℕ)

namespace Chart
variable (X : Chart)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def Size (g : ℕ) : Prop := Sized g X.toFibration X.y X.c X.w

def HasHeightsBounded (g : ℕ) (J : ℝ) : Prop := (∀ l, ht (X.z.val (X.w l)) ≤ g * J) ∧ ∀ i, ht (X.z.val (X.T i)) ≤ g * J

def Slow (N : ℕ) (J : ℝ) : Prop := N ≤ J ∧ ∀ k, N * ht (X.z.val (X.c k)) ≤ J

def Exit (e : ℕ) (r : ℝ) : Prop := Exceptional e (X.z.val ∘ X.y) ∨ HasRelation e r (X.z.val ∘ X.T)

def Deep (G : ℕ → ℕ) (g : ℕ) (J : ℝ) : Prop :=
  X.Size g ∧ X.HasHeightsBounded g J ∧ ∃ g' ≥ g, X.Slow (G g') J ∧ ¬ X.Exit (G g) (J / (g' + 1))

def Ready (g e : ℕ) (J : ℝ) : Prop := X.Size g ∧ X.HasHeightsBounded g J ∧ X.Slow e J ∧ GenericAt e X.y X.z

def IsLevel (g : ℕ) (Φ : Finset X.K) : Prop :=
  IsSmallSetOfBoundedSize g X.y Φ ∧ (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def IsFree (g : ℕ) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v ∧ ∀ a i, AlgOfSize g X.y (v a (X.T i))

def IsInvolutive (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.IsFree g v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def Allowed (E : Finset Nat.Primes) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ E → absAt w (X.z.val f) = 1

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

open Classical in
def localVol (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : ℝ :=
  volume (place w) fun f : Φ => if X.Allowed E w f then X.row v f else 0

def vol (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type} [Fintype κ] [DecidableEq κ]
    (v : κ → Derivation ℚ X.K X.K) : ℝ := ∑ᶠ w, Real.log (X.localVol E Φ v w)

def excess (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.vol E Φ X.D - X.vol E Φ v

def HasShortBasis (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) ℚ, e.det ≠ 0 ∧
    ∀ w, ∀ f ∈ Φ, X.Allowed E w f → ∀ a, absAt w ((e *ᵥ X.row v f) a) ≤ bound Λ w

def HasShortForm (E : Finset Nat.Primes) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (Λ : ℝ) : Prop :=
  ∃ θ : Fin r → ℚ, θ ≠ 0 ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
    (∀ k, f k ∈ Φ ∧ X.Allowed E w (f k) ∧ absAt w (c k) ≤ bound (-Λ) w) ∧ logJac v f ≠ 0 ∧
      ∀ a, θ a = ∑ k, c k * X.row v (f k) a

def HasIntegrals (g : ℕ) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ (∀ k, AlgOfSize g X.y (t k)) ∧
    ∀ a k, v a (t k) = 0

structure Extension (X X' : Chart) where
  j : X.K →+* X'.K
  e : Fin X.s ↪ Fin X'.s
  coord : ∀ i, X'.T (e i) = j (X.T i)
  const : ∀ x ∈ X.κ, j x ∈ X'.κ
  size : ∀ g x, AlgOfSize g X.y x → AlgOfSize g X'.y (j x)
  val : ∀ x ∈ X.z.A, j x ∈ X'.z.A ∧ X'.z.val (j x) = X.z.val x

def Extension.Adjoins {X X' : Chart} (ε : Extension X X') {τ : Type} (ω : τ → ℚ) : Prop :=
  ∃ a : τ → X'.ι, (∀ t, X'.z.val (X'.w (a t)) = ω t) ∧ ∀ u : Derivation ℚ X'.K X'.K, (∀ x ∈ X'.κ, u x = 0) →
    (∀ x, u (ε.j x) = 0) → (∀ t, u (X'.w (a t)) = 0) → u = 0

def Adjoined (G : ℕ → ℕ) {τ : Type} (ω : τ → ℚ) (g e : ℕ) (J : ℝ) : Prop :=
  ∃ (X' : Chart) (ε : Extension X X') (g₁ : ℕ), ε.Adjoins ω ∧ g ≤ g₁ ∧ g₁ ≤ e ∧ X'.Deep G g₁ J
end Chart

variable (G G' : ℕ → ℕ)

def DeepMono : Prop := ∀ (G G' : ℕ → ℕ) (X : Chart) (g g₁ k : ℕ) (J : ℝ), Good G → g ≤ g₁ → g₁ ≤ G^[k] g →
  (∀ b ≥ g, G^[k + 3] b ≤ G' b) → X.Deep G' g J → X.Deep G g₁ J

def ValueLaws : Prop := ∀ (X : Chart) (g : ℕ) (J : ℝ), (X.Deep G g J → X.Ready g g J) ∧
  (X.Ready g (G g) J → ∀ f, AlgOfSize g X.y f → (f ≠ 0 → X.z.val f ≠ 0) ∧ ht (X.z.val f) ≤ G g * J ∧
    (f ∈ X.κ → ht (X.z.val f) ≤ G g * (1 + ∑ k, ht (X.z.val (X.c k)))))

def Adjoin : Prop := ∀ (X : Chart) (g : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), card τ ≤ g →
  (∀ t, ht (ω t) ≤ g * J) → X.Deep G' g J → X.Adjoined G ω g (G' g) J

def Dichotomy : Prop := ∀ (X : Chart) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.Ready g (G g) J → X.IsLevel g Φ → X.IsFree g v →
    X.HasShortForm E Φ v Λ ∨ X.HasShortBasis E Φ v (Λ + G g)

def ExcessMono : Prop := ∀ (X : Chart) (E : Finset Nat.Primes) (Φ Φ' : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Ready g (G g) J → X.IsLevel g Φ → X.IsLevel g Φ' → Φ ⊆ Φ' →
    X.IsFree g v → X.excess E Φ v ≤ X.excess E Φ' v + G g

def ShortFormStep : Prop := ∀ (X : Chart) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.Deep G' g J → X.IsLevel g Φ → X.IsInvolutive g v → -(g * J) ≤ Λ →
    X.HasShortForm E Φ v Λ → ∃ (X' : Chart) (Φ' : Finset X'.K) (r' g₁ : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ g ≤ g₁ ∧ X'.Deep G g₁ J ∧ X'.IsLevel g₁ Φ' ∧ X'.IsInvolutive g₁ v' ∧
        X.excess E Φ v + min Λ (r * Λ) ≤ X'.excess E Φ' v' + J / (g + 1)

def AlgebraicLeaves : Prop := ∀ (X : Chart) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Ready g (G g) J → X.IsLevel g Φ → X.IsInvolutive g v →
    (∀ Φ', X.IsLevel (G g) Φ' → Φ ⊆ Φ' → X.HasShortBasis E Φ' v (-(J / (g + 1)))) → X.HasIntegrals (G g) v

def LeafSpace : Prop := ∀ (X : Chart) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.Deep G g J → X.IsLevel g Φ → X.IsFree g v → X.HasIntegrals g v →
    X.excess E Φ v ≤ mass E + J / (g + 1)

def ExcessBelow (n : ℕ) : Prop := ∀ (X : Chart) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), r < n → X.Deep G g J → X.IsLevel g Φ → X.IsInvolutive g v →
    X.excess E Φ v ≤ mass E + J / (g + 1)

def FreePoints (q : ℕ → Prop) : Prop := ∀ (X : Chart) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  q X.s → X.Deep G g J → X.IsLevel g Φ → X.HasShortBasis E Φ X.D (mass E + J / (g + 1))

def NoSharpViolator : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      Tangent ρ x v → G g ≤ ∑ l, ht (x l) → (∀ w, tangentJac x v (a w) ≠ 0) → (∀ w, tangentJac x v (b w) ≠ 0) →
      (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
        frameSum (tangentJac x v) (fun I s => x (I s)) a b → Exceptional (G g) (x ∘ .inl)

def Around (G G₁ H G' : ℕ → ℕ) : Prop := Lift G G₁ ∧ (∀ b, G₁ b ≤ H b) ∧ Lift H G'

def climb (G : ℕ → ℕ) (b : ℕ) : ℕ := jump^[4 * b + 8] G b

def sharpBound (B integralCoordDegreeBound : ℕ → ℕ) : ℕ → ℕ := jump^[9] (climb (jump^[8] (baseBound B integralCoordDegreeBound)))

def ValueLawsOf : Prop := ∀ G G', Lift G G' → Size.Laws G → QuotHeight G → ValueLaws G'
def ExcessStepOf : Prop := DeepMono → ∀ n G G₁ H G', Around G G₁ H G' → ValueLaws G → Dichotomy G → ExcessMono G →
  AlgebraicLeaves G → LeafSpace G → ShortFormStep G H → ExcessBelow G n → ExcessBelow G' (n + 1)
def FreePointsOf : Prop := DeepMono → Limit.VerticalExpansion → ∀ n G G₁ H G', Around G G₁ H G' → ValueLaws G →
  Dichotomy G → ShortFormStep G H → ExcessBelow G n → FreePoints G' (· ≤ n)
def DimensionUniformBoundOf : Prop := DeepMono → ∀ G, Good G → Good (climb G) ∧ (∀ b, G b ≤ climb G b) ∧
  ((∀ n, FreePoints (jump^[4 * n + 4] G) (· ≤ n)) → From (climb G) fun G' => FreePoints G' fun _ => True)
def SharpBoundComputable : Prop := ∀ B integralCoordDegreeBound : ℕ → ℕ, Computable B → Computable integralCoordDegreeBound → Computable (sharpBound B integralCoordDegreeBound)
def SharpOfWith : Prop := ∀ e C, VojtaSharpWith e C → VojtaSharp

end AbcNumberFields.V.EffSharp
