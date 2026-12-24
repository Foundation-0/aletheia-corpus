/- Reading edition
Defines jointly nondegenerate level data, two backward modular recursions with different
multipliers and coordinate families that switch between original and recursively computed
values.
-/

module
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

structure LevelData where
  q₀ : Nat.Primes
  b : ℕ
  b₀ : ℕ
  b₁ : ℕ
  n : ℕ
  N : ℕ
  hOneLeB10 : 1 ≤ b
  hb1Large : 2 * b * n ≤ b₁
  hb0Large : b₁ + 2 * b * n + b ≤ b₀
  hb0Bound : 2 * b * n + n + 4 * b ≤ b₀
  X : (k : ℕ) → SampleDomain → ZMod ((q₀ : ℕ) ^ (b + 2 * b * (n - k - 1) + b₀))
  Z : SampleDomain → ZMod ((q₀ : ℕ) ^ b₀)
  R : SampleDomain → ZMod ((q₀ : ℕ) ^ b₁)
  modulus5 : ℕ → SampleDomain → ZMod ((q₀ : ℕ) ^ b₁)
  baseCondition3 : ℕ → SampleDomain → ZMod ((q₀ : ℕ) ^ b₀)
  exists_uniform_multiplier_of_lifts : Uniform2 fun ω => ((fun k : Fin n => X k ω), Z ω, R ω, fun j : Fin N => (modulus5 j ω, baseCondition3 j ω))

namespace LevelData
variable (L : LevelData)

abbrev u : ℕ := (L.q₀ : ℕ) ^ L.b
abbrev s : ℕ := (L.q₀ : ℕ) ^ (2 * L.b)
abbrev B₀ : ℕ := (L.q₀ : ℕ) ^ L.b₀
abbrev M (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * (L.n - k) + L.b₀)
abbrev stepModulus (k : ℕ) : ℕ := (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)

def largeRec : ℕ → SampleDomain → ℤ
  | 0 => lift2 L.Z
  | j + 1 => fun ω => (((lift2 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * largeRec j ω : ℤ) :
      ZMod (L.M (L.n - (j + 1)))).val : ℤ)

def largeRecursionAtLevel (k : ℕ) : SampleDomain → ℤ := L.largeRec (L.n - k)

def smallRec (top : SampleDomain → ℤ) : ℕ → SampleDomain → ℤ
  | 0 => top
  | j + 1 => fun ω => (((lift2 (L.X (L.n - (j + 1))) ω + (L.q₀ : ℤ) * smallRec top j ω : ℤ) :
      ZMod (L.stepModulus (L.n - (j + 1)))).val : ℤ)

def small (top : SampleDomain → ℤ) (k : ℕ) : SampleDomain → ℤ := L.smallRec top (L.n - k)

def largeCoordinates (k j : ℕ) : SampleDomain → ℤ := if j < k then lift2 (L.X j) else L.largeRecursionAtLevel j

def scaledTop (c : ℤ) : SampleDomain → ℤ := fun ω => c * lift2 L.R ω

def smallCoordinates (c : ℤ) (k j : ℕ) : SampleDomain → ℤ :=
  if j < k then lift2 (L.X j) else if j = L.n then lift2 L.R else L.small (L.scaledTop c) j

end LevelData
end ZeroEstimates
