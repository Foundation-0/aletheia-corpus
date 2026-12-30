module
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.Ultralimit.Statement
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.LinearForms

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Sharp.Cartan
open Module AbcVojtaHyperbolicity Filter AbcNumberFields.V.Sharp.Limit

def rows {𝒮 : Setting} (X : Sheet 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.Allowed i w f then 𝒮.𝔸.val i (m f a) else 0

def place (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

def logRow {𝒮 : Setting} (X : Sheet 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)

def Free {𝒮 : Setting} (X : Sheet 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def logVolume {𝒮 : Setting} (X : Sheet 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (v : κ → Derivation ℚ X.K X.K) (i : ℕ) : ℝ := ∑ᶠ w, Real.log (volume (place w) (rows X Φ (logRow X v) i w))

def bound (𝒮 : Setting) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1

def HasShortForm {𝒮 : Setting} (X : Sheet 𝒮) {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) :
    Prop := ∃ θ : Fin r → 𝒮.𝔸.L, θ ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
  (∀ k, f k ∈ Φ ∧ X.Allowed i w (f k) ∧ absAt w (c k) ≤ bound 𝒮 μ i w) ∧ logJac v f ≠ 0 ∧
    ∀ a, 𝒮.𝔸.val i (θ a) = ∑ k, c k * 𝒮.𝔸.val i (X.dlog v (f k) a)

def Dichotomy : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.IsLevel Φ → X.IsFree v → ∀ ε > (0 : ℝ), HasShortForm X Φ v μ ∨ X.HasShortBasis Φ v (μ + ε)

def ShortFormStep : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.IsLevel Φ → X.IsInvolutive v → HasShortForm X Φ v μ →
    ∃ (X' : Sheet 𝒮) (Φ' : Finset X'.K) (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ X'.IsLevel Φ' ∧ X'.IsInvolutive v' ∧ X.excess Φ v + min μ (r * μ) ≤ X'.excess Φ' v'

def PlaceLaws : Prop := (∀ w x, place w x = absAt w x) ∧ (∀ q, IsNonarchimedean (place (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (absAt w x)).Finite ∧ ∑ᶠ w, Real.log (absAt w x) = 0 ∧
    ∑ᶠ w, |Real.log (absAt w x)| ≤ 2 * ht x

def VolumeLimit : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (Φ : Finset X.K) (κ : Type) [Fintype κ] [DecidableEq κ]
  (u : κ → Derivation ℚ X.K X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.IsLevel Φ → Free X u → X.IsFree v →
  Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v) →
    (∀ᶠ i in 𝒮.U, (∀ w, 0 < volume (place w) (rows X Φ (logRow X u) i w)) ∧
      (Function.support fun w => Real.log (volume (place w) (rows X Φ (logRow X u) i w))).Finite) ∧
    Tendsto (fun i => logVolume X Φ u i / 𝒮.J i) 𝒮.U (nhds (X.vol Φ (X.dlog v)))

def Summation : Prop := ∀ (𝒮 : Setting) (a a' : ℕ → Option Nat.Primes → ℝ) (x x' μ N : ℝ) (n : ℕ) (y : 𝒮.𝔸.L), y ≠ 0 →
  (∀ᶠ i in 𝒮.U, (Function.support fun w => Real.log (a i w)).Finite ∧
    (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
      absAt w (𝒮.𝔸.val i y) * a i w ≤ slack (place w) N * bound 𝒮 μ i w ^ n * a' i w) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U (nhds x) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U (nhds x') → x + n * μ ≤ x'

structure Prolongs {𝒮 : Setting} (X X' : Sheet 𝒮) (j : X.K →+* X'.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (W : Submodule X'.K (Derivation ℚ X'.K X'.K)) : Prop where
  comp : ∀ x, X'.ι (j x) = X.ι x
  mem_iff : ∀ u, u ∈ W ↔ (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)

def Adjoin : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (τ : Type) [Fintype τ] (y : τ → 𝒮.𝔸.L),
  ∃ (X' : Sheet 𝒮) (j : X.K →+* X'.K) (g : τ → X'.K), (∀ x, X'.ι (j x) = X.ι x) ∧ (∀ t, X'.ι (g t) = y t) ∧
    ∀ u : Derivation ℚ X'.K X'.K, (∀ x, u (j x) = 0) → (∀ t, u (g t) = 0) → u = 0

def Prolongation : Prop := ∀ (𝒮 : Setting) (X X' : Sheet 𝒮) (j : X.K →+* X'.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K), (∀ x, X'.ι (j x) = X.ι x) → X.IsFree v → ∃ W, Prolongs X X' j v W ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ W, ∀ x, u (j x) = ∑ a, c a * j (v a x)) ∧ (X.IsInvolutive v → Involutive W)

def ProlongedExcess : Prop := ∀ (𝒮 : Setting) (X X' : Sheet 𝒮) (j : X.K →+* X'.K) (Φ : Finset X.K) (Φ' : Finset X'.K)
  (r r' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K), X.IsLevel Φ → X'.IsLevel Φ' →
  (∀ f ∈ Φ, j f ∈ Φ') → X.IsFree v → X'.IsFree v' → Prolongs X X' j v (Submodule.span X'.K (Set.range v')) →
    X.excess Φ v ≤ X'.excess Φ' v'

def CharacteristicGain : Prop := ∀ (𝒮 : Setting) (X : Sheet 𝒮) (Φ : Finset X.K) (n r c r' : ℕ) (f₀ g₀ : Fin n → X.K)
  (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (v : Fin r' → Derivation ℚ X.K X.K) (t : 𝒮.𝔸.L) (μ : ℝ)
  (𝒯 : Finset ((Fin n → X.K) × (Fin n → X.K))), X.IsLevel Φ → Free X b → X.IsFree v → t ≠ 0 →
  Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) → Involutive (Submodule.span X.K (Set.range b)) →
  (∀ x, logForm f₀ g₀ (b (.inl x)) = 0) → logForm f₀ g₀ (b (.inr ())) ≠ 0 →
  (∀ a x, logForm f₀ g₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => logForm f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ p ∈ 𝒯, (∀ x, logForm p.1 p.2 (b x) = logForm f₀ g₀ (b x)) ∧ ∀ k l,
    (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ) ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ)) →
  (∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ ∧ X.Allowed i w (p.1 k) ∧
    absAt w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ bound 𝒮 μ i w) →
  2 * X.vol Φ (X.dlog fun a => b (.inl (.inl a))) + (c + 2) * μ ≤ 2 * X.vol Φ (X.dlog v)

def VolumeLimitOf : Prop := ValueLaws → PlaceLaws → VerticalExpansion → VolumeLimit
def SummationOf : Prop := ValueLaws → PlaceLaws → Summation
def AdjoinOf : Prop := SheetExists → Adjoin
def ProlongationOf : Prop := DualExists → VerticalExpansion → Prolongation
def ProlongedExcessOf : Prop := ValueLaws → SheetExists → VerticalExpansion → Prolongation → VolumeLimit → Summation →
  QuotientMono → ProlongedExcess
def CharacteristicGainOf : Prop := ValueLaws → PlaceLaws → VolumeLimit → Summation → FormsBound → BilinearBound →
  BracketFormula → CharacteristicGain
def ExcessMonoOf : Prop := ProlongedExcess → ExcessMono
def DichotomyOf : Prop := ValueLaws → HeightLaws → PlaceLaws → VolumeLimit → ShortFormOrVectors → Dichotomy
def ShortFormStepOf : Prop := ValueLaws → Adjoin → Prolongation → CharacteristicSystem → ProlongedExcess →
  CharacteristicGain → ShortFormStep
def FreePointsOfForms : Prop :=
  SheetExists → Dichotomy → ExcessMono → ShortFormStep → AlgebraicLeaves → LeafSpace → FreePoints

theorem freePoints_of (values : ValueLaws) (heights : HeightLaws) (expansion : VerticalExpansion) (dual : DualExists)
    (sheet : SheetExists) (leaves : AlgebraicLeaves) (space : LeafSpace) (places : PlaceLaws) (pivot : AdaptedBasis)
    (bounds : BoundsOf) (transfer : Transference) (lattice : LatticeBasis) (short : ShortFormOrVectorsOf)
    (bracket : BracketFormula) (system : CharacteristicSystemOf) (limit : VolumeLimitOf) (sum : SummationOf)
    (adjoin : AdjoinOf) (prolongByNode : ProlongationOf) (excess : ProlongedExcessOf) (gain : CharacteristicGainOf)
    (mono : ExcessMonoOf) (dichotomy : DichotomyOf) (step : ShortFormStepOf) (free : FreePointsOfForms) : FreePoints :=
  let volumes := limit values places expansion
  let grow := excess values sheet expansion (prolongByNode dual expansion) volumes (sum values places) (bounds pivot).2.2
  free sheet (dichotomy values heights places volumes (short transfer lattice)) (mono grow)
    (step values (adjoin sheet) (prolongByNode dual expansion) (system bracket) grow
      (gain values places volumes (sum values places) (bounds pivot).1 (bounds pivot).2.1 bracket)) leaves space

end AbcNumberFields.V.Sharp.Cartan
