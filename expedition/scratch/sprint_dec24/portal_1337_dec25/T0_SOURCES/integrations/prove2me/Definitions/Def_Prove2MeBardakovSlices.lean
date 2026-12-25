import Mathlib

noncomputable section

namespace Prove2MeBardakovSlices

abbrev Coeffs := ℕ → ℕ → ℕ → ℤ

def Expansion (n : ℕ) (f : Coeffs) : Prop :=
  ∀ α β z : ℂ,
    let x := α ^ n
    let y := β ^ n
    let ω := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    (∏ k ∈ Finset.range n, (z - (α + ω ^ k * β) ^ n)) =
      ∑ c ∈ Finset.range (n / 3 + 1),
        ∑ b ∈ Finset.range ((n - 3 * c) / 2 + 1),
          let a := n - 3 * c - 2 * b
          (f a b c : ℂ) * (x + y + z) ^ a *
            (x * y + y * z + z * x) ^ b * (x * y * z) ^ c

def sliceValue (n c : ℕ) (f : Coeffs) (u : ℝ) : ℝ :=
  ∑ b ∈ Finset.range ((n - 3 * c) / 2 + 1),
    (f (n - 3 * c - 2 * b) b c : ℝ) * u ^ b

def sample (n c j : ℕ) : ℝ :=
  let s := Real.sin (j * Real.pi / n) / Real.sin ((j + c : ℕ) * Real.pi / n)
  let t := (-1 : ℝ) ^ c * s ^ n
  t / (1 + t) ^ 2

end Prove2MeBardakovSlices
