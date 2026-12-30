import AbcConjecture.NumberFields.Effective.ScaleStructure.LevelDefs
import AbcConjecture.NumberFields.Effective.SymmetryLemma.Defs
import AbcConjecture.NumberFields.Effective.Exact.Defs
import AbcConjecture.NumberFields.LiouvilleRule.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact

structure Ctx {A : Arith} (d : Degree A) (n : ℕ) where
  S : Lev d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  zX : ℝ
  zW : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def app {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IVar) : τ → IVar := fun β ω => φ (fun α => Z α ω) β
def shA {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def Sep {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
def IsCarriedByNearlyFixingElement {A : Arith} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → IVar) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : GG, Off (mvF g Z) (app φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace Ctx
variable {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n)
def lam : ℝ := K.S.lam
def er (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ'
def Mild (c : ℕ) (y : A.M.F) : Prop := A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
def HasSmallRangeAndHeight (y : A.M.F) : Prop := HarderNarasimhan.IsIntegerLabel y K.ρ₀ ∧ d.D y ≤ K.D₁
def Mid (y : A.M.F) : Prop := A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
def IsEffectiveStandardRep {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.Mild c y ∧ IsRep K.S Z a y e (i * K.π) (c * K.μ)
def hgt {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Heights.mass n K.S.κ (fun j => a (α, j)) * z α

structure Nums : Prop where
  Q_ge : 100 ≤ K.Q
  n_pos : 0 < n
  n_le : n ≤ K.Q
  J_ge : (K.Q : ℝ) ^ 60 ≤ K.J
  lam_ge : (K.Q : ℝ) ^ 60 ≤ K.lam
  kap : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  eX : 0 ≤ K.S.eX ∧ K.S.eX * (K.Q : ℝ) ^ 2 ≤ K.er 60
  tr : K.S.tr ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  mg : 2 * K.S.c₀ * (K.S.Rm : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.Rm ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.Dm ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lost : 0 ≤ K.S.lost ∧ K.S.lost ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  room : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  prob : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.zX) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.lP - K.zX) ≤ K.π
  zs : 0 ≤ K.zX ∧ 0 ≤ K.S.lP ∧ K.zX + K.S.lP ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.zX ≤ K.zW ∧ K.zW ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.zX ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.zW + i * K.L ∈ K.S.sizes
  win : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def HasCanonicalRepresentatives₂ : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ Sized (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.HasSmallRangeAndHeight y ∧ K.IsEffectiveStandardRep Z a y (K.er 60) 100 1 ∧ d.D y ≤ K.hgt z a + K.er 60 * K.lam * K.J
structure CurveIn {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  conf : IsConfiguration₂ Z z 0
  big : ∀ δ, K.zX ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  gap : z γ + K.zX ≤ z α
  slim : K.HasSmallRangeAndHeight y
  rp : K.IsEffectiveStandardRep Z a y (K.er 60) 100 1
  il : Interlace (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
def HasStep : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.CurveIn Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.IsEffectiveStandardRep (variableShear Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.er 60)) 98 2) ∧
    K.S.Most K.μ fun q => ∀ m : ℕ, dist ((A.pl q).nu ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).nu ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.er 60
def HasCon : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.CurveIn Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.IsEffectiveStandardRep (variableShear Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.er 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * Steps.lenAt A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
structure Std : Prop where
  num : K.Nums
  exK : K.HasCanonicalRepresentatives₂
  step : K.HasStep
  con : K.HasCon
end Ctx

def lowestLevelSize (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
def szSet (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => lowestLevelSize J t Q + i * (J / (Q : ℝ) ^ 13))
def mkCtx {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : Ctx d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  zX := t ^ 2
  zW := lowestLevelSize J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
structure Pre {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : Num S b J t
  big : Big n b C S.c₀ J t
  Q_ge : 100 ≤ Q
  n_pos : 0 < n
  n_le : n ≤ Q
  t_ge : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = szSet J t Q

end AbcNumberFields.E.Scale
