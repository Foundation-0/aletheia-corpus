import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement
import AbcConjecture.NumberFields.Effective.FreeScale.Tiling

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.FreeScale
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

structure FreeScaleData {A : Arith} (d : Degree A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.HeightLaws c₀
  hBig : Big n b C c₀ J t
  ζ : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n
  tiled : Tiled d b C J t (windows (1 / 2) (eta t) (t ^ b)) ζ
  beside : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    WittJets.ExactSetup.Beside (eta t) (windows (1 / 2) (eta t) (t ^ b)) (lamOf b t) (ζ' P) (ζ P)

def FreeScaleData.Λ {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScaleData d n) : Finset ℝ := windows (1 / 2) (eta W.t) (W.t ^ W.b)

def ScaleSumLifts : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScaleData d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (bad : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y ⌊W.t ^ (W.b + 5)⌋₊) ∧ IsSumLift d W.c₀ W.b W.C W.J W.t (kap W.t W.Λ) W.ζ j z (JetTheory.sized z 0) y bad err

def KapNum : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScaleData d n),
  ((lamOf W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ kap W.t W.Λ ∧ kap W.t W.Λ ≤ WittJets.windowFirstMoment (eta W.t) W.Λ ∧
  WittJets.windowFirstMoment (eta W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * kap W.t W.Λ ∧
  WittJets.windowFirstMoment (eta W.t) W.Λ ≤ 2 / 5 * ((lamOf W.b W.t : ℕ) : ℝ) ^ 2

namespace FreeScaleData
variable {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScaleData d n)
def ρLW : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def hLW : ℝ := 3 / √W.t
def aLW : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def eLW : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def eXW : ℝ := √(2 * n) * eta W.t * (lamOf W.b W.t : ℝ)
def freeScaleCurveBoundError (k : ℕ) (s : ℝ) : ℝ := eta W.t * (n * kap W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (lamOf W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end FreeScaleData

def LevLifts : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScaleData d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y W.ρLW ∧ d.D y ≤ (1 + W.hLW) * ((j : ℕ) + 1) * kap W.t W.Λ * z + W.aLW ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * primes W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ windowPrimes W.J, P ∉ B → ∃ E, HatAt ((P : ℕ) ^ n) (fun _ : Unit => JetTheory.sized z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.eLW
def LevLiftsOf : Prop := ScaleSumLifts → LevLifts

def WindowCurveBound : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScaleData d n),
  (∀ P ∈ windowPrimes W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    Interlace (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    CurveBoundAt (W.ζ P) (kap W.t W.Λ) α γ a k (W.freeScaleCurveBoundError k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.freeScaleCurveBoundError k s ∧ W.freeScaleCurveBoundError k s ≤ n * ((lamOf W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def WindowCurveBoundOf : Prop := CurveTile → WindowCurveBound

def LevZeta : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScaleData d n), ∀ P ∈ windowPrimes W.J,
  IsZeta (W.ζ P) (kap W.t W.Λ) (kap₁ W.t W.Λ) (lamOf W.b W.t) ∧
  WittJets.Exact (W.ζ' P) (WittJets.windowFirstMoment (eta W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    Unif (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.eXW * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    Unif (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def ExistsLev : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} (W : FreeScaleData d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : Lev d n, Num S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def ExistsLevOf : Prop := GoodWindowPrimes → LevLifts → WindowCurveBound → LevZeta → KapNum → ExistsLev

end AbcNumberFields.E.FreeScale
