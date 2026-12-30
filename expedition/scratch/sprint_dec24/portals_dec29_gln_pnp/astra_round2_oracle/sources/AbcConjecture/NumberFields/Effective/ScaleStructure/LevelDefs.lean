import AbcConjecture.NumberFields.Effective.IntegerVariables.Defs
import AbcConjecture.NumberFields.Effective.ScaleStructure.Defs
import AbcConjecture.Foundations.JetTheory.Lifts.Variables
import AbcConjecture.Foundations.Heights.MostPrimes.Counting
import AbcConjecture.Foundations.Heights.ZetaClasses.OnePrime
import AbcConjecture.Foundations.Heights.Transfer.TilingLaws
import AbcConjecture.Foundations.WittJets.Definitions.ExactModules

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

structure Lev {A : Arith} (d : Degree A) (n : ℕ) where
  c₀ : ℝ
  hA : d.HeightLaws c₀
  W : Finset Nat.Primes
  pmin : ℕ
  lP : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ lP
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  κ_nonneg : 0 ≤ κ
  eX : ℝ
  ζ : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n
  isZeta : ∀ P ∈ W, IsZeta (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), Unif (fun ω α => E α ω) → ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, WittJets.Exact (ζ' P) κ'
  near : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    Unif (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ eX * ∑ q, (a q : ℝ)
  eCB : ℕ → ℝ → ℝ
  cb : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    Interlace (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin → CurveBoundAt (ζ P) κ α γ a k (eCB k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  sizes_nonneg : ∀ z ∈ sizes, 0 ≤ z
  ρL : ℕ
  hL : ℝ
  aL : ℝ
  eL : ℝ
  πL : ℝ
  lift : ℝ → Fin n → A.M.F
  liftConditions : ∀ z ∈ sizes, ∀ j : Fin n, A.Fin' (lift z j) ∧ HarderNarasimhan.IsIntegerLabel (lift z j) ρL ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + aL ∧
    ∀ P ∈ W, ∃ E, HatAt ((P : ℕ) ^ n) (fun _ : Unit => JetTheory.sized z 0) E πL ∧
      dist (A.reduceFiltration P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  Rm : ℕ
  Dm : ℝ
  η : ℝ
  one_le : 1 ≤ Rm
  η_pos : 0 < η

namespace Lev
variable {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n)

def Low (y : A.M.F) : Prop := A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y S.Rm ∧ d.D y ≤ S.Dm
def lost : ℝ := 4 * (S.Dm + S.c₀ * (S.Rm : ℝ) ^ 2) / S.η
def tr : ℝ := √(8 * S.Rm * S.η)
def fano (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.lP))
def Most (m : ℝ) (q : Nat.Primes → Prop) : Prop := ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end Lev

variable {A : Arith} {d : Degree A} {n : ℕ}
structure Num (S : Lev d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  win : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  lP : S.lP = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  kap : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  eX : 0 ≤ S.eX ∧ S.eX ≤ √(2 * n) * S.lam / t ^ 2
  eCB : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.eCB k s ∧ S.eCB k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  ρL : (S.ρL : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  aL : 0 ≤ S.aL ∧ S.aL ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  πL : 0 ≤ S.πL ∧ S.πL ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  Rm : S.Rm = ⌊J ^ (1 / 4 : ℝ)⌋₊
  Dm : S.Dm = J ^ 3
  η : S.η = J⁻¹ ^ 2
end AbcNumberFields.E
