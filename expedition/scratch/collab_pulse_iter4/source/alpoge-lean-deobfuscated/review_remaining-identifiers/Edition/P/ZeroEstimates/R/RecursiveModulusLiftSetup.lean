/- Reading edition
Defines a parameter structure for prime-power moduli and algebraic-integer multipliers
over a number field, together with positivity facts, suffix products, and
backward-recursive lifted sequences.
-/

module
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

structure ChainGluingData (b : Module.Basis D ℤ (𝓞 L)) (c : ℝ) where
  q₀ : Nat.Primes
  e : ℕ
  n : ℕ
  N : ℕ
  B₀ : ℕ
  R' : ℕ
  [instFintype6 : NeZero B₀]
  [instDecidableEq6 : NeZero R']
  π : ℕ → 𝓞 L
  lowerScale : ℝ
  law : IntegralBasisBounds2 b c
  hECondition3 : 1 ≤ e
  hOneLeLowerScale : 1 ≤ lowerScale
  houseBound3 : ∀ k, NumberField.house (π k : L) ≤ lowerScale
  le_u : c ^ 4 * lowerScale ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ)
  hScaleProductLeBZero : c ^ 4 * lowerScale * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)
  hQZeroPowDvdBZero : (q₀ : ℕ) ^ e ∣ B₀
  X : (k : ℕ) → SampleDomain → ResidueVector D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)
  Z : SampleDomain → ResidueVector D B₀
  R : SampleDomain → ResidueVector D ((q₀ : ℕ) ^ (2 * e * n) * R')
  modulus5 : ℕ → SampleDomain → ResidueVector D ((q₀ : ℕ) ^ (2 * e * n) * R')
  baseCondition3 : ℕ → SampleDomain → ResidueVector D B₀
  exists_uniform_multiplier_of_lifts : Uniform2 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (modulus5 j ω, baseCondition3 j ω))

namespace ChainGluingData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

attribute [instance] ChainGluingData.instFintype6 ChainGluingData.instDecidableEq6

abbrev u : ℕ := (G.q₀ : ℕ) ^ G.e
abbrev s : ℕ := (G.q₀ : ℕ) ^ (2 * G.e)
abbrev S : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n)
abbrev M (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * (G.n - k)) * G.B₀
abbrev stepModulus (k : ℕ) : ℕ := (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
abbrev topModulus : ℕ := (G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'

instance instNeZeroModulus2 (k : ℕ) : NeZero (G.M k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance instNeZeroStepModulus (k : ℕ) : NeZero (G.stepModulus k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩
instance instNeZeroModulusBound : NeZero G.topModulus := ⟨Nat.mul_ne_zero (pow_ne_zero _ G.q₀.2.ne_zero) (NeZero.ne _)⟩

theorem b0_pos : 0 < G.B₀ := Nat.pos_of_ne_zero (NeZero.ne _)

def piSuffixProd (k : ℕ) : 𝓞 L := ∏ j ∈ Finset.Ico k G.n, G.π j

def totalLift : 𝓞 L := ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * G.piSuffixProd k

def largeRec : ℕ → SampleDomain → 𝓞 L
  | 0 => fun ω => lift2 b (G.Z ω)
  | j + 1 => fun ω => lift2 b (coordReduce b (G.M (G.n - (j + 1)))
      (lift2 b (G.X (G.n - (j + 1)) ω) + (G.s : 𝓞 L) * largeRec j ω))

def largeRecursionAtLevel (k : ℕ) : SampleDomain → 𝓞 L := G.largeRec (G.n - k)

def descendFromTop (top : SampleDomain → 𝓞 L) : ℕ → SampleDomain → 𝓞 L
  | 0 => top
  | j + 1 => fun ω => lift2 b (coordReduce b (G.stepModulus (G.n - (j + 1)))
      (lift2 b (G.X (G.n - (j + 1)) ω) + G.π (G.n - (j + 1)) * descendFromTop top j ω))

def small (top : SampleDomain → 𝓞 L) (k : ℕ) : SampleDomain → 𝓞 L := G.descendFromTop top (G.n - k)

def digitPrefix (k j : ℕ) : SampleDomain → 𝓞 L := if j < k then fun ω => lift2 b (G.X j ω) else G.largeRecursionAtLevel j

def scaledTop (c₀ : ℤ) : SampleDomain → 𝓞 L := fun ω => (c₀ : 𝓞 L) * lift2 b (G.R ω)

def smallWithTop (c₀ : ℤ) (k j : ℕ) : SampleDomain → 𝓞 L :=
  if j < k then fun ω => lift2 b (G.X j ω) else if j = G.n then fun ω => lift2 b (G.R ω) else G.small (G.scaledTop c₀) j

end ChainGluingData
end ZeroEstimates.Field
