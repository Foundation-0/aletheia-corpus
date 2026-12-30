module

public import AbcConjecture.Foundations.Heights.Transfer.ZetaCone
public import AbcConjecture.Foundations.Places

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

section Tr
variable {A : Arith} (d : Degree A) (R : Regime) (lam : ℕ → ℕ)

structure Adm (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.Fin' (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, HarderNarasimhan.IsIntegerLabel (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).mean) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev FiltrationConeUltralimit (A : Arith) := MetricUltralimit₂ R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def Rep (y : ℕ → A.M.F) (x : FiltrationConeUltralimit R lam A) : Prop := Adm d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def Bdd (a : ℝ≥0) : Set (FiltrationConeUltralimit R lam A) :=
  {x | ∃ y, Rep d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), HarderNarasimhan.IsIntegerLabel (y i) ⌈(a : ℝ) * lam i⌉₊}
def Tame : Set (FiltrationConeUltralimit R lam A) := {x | ∃ y, Rep d R lam y x} ∩ closure (⋃ a, Bdd d R lam a)
noncomputable def ClassHeight (x : FiltrationConeUltralimit R lam A) : ℝ :=
  sInf {r | ∃ y, Rep d R lam y x ∧ r = ulim R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def Reduces (x : FiltrationConeUltralimit R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, Rep d R lam y x ∧ (fun p => dist (A.reduceFiltration p.2 (y p.1)) (w p)) =o[R.mostP] fun p => (lam p.1 : ℝ)
end Tr

structure Setup (R : Regime) where
  A : Arith
  d : Degree A
  c₀ : ℝ
  hA : d.HeightLaws c₀
  lam : ℕ → ℕ
  lam_top : Tendsto lam atTop atTop
  lam_ge : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  lam_le : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  κ_pos : 0 < κ
  kp : ℕ → ℝ
  kp₁ : ℕ → ℝ
  kappa_tendsto : Tendsto (fun i => kp i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  kp₁_lim : Tendsto (fun i => kp₁ i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, Comb (p := p.2) (A.res p.2) R.n
  isZeta : ∀ᶠ p in R.mostP, IsZeta (ζ p) (kp p.1) (kp₁ p.1) (lam p.1)
  curveBound : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    Interlace (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.mostP, CurveBoundAt (ζ p) (kp p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.IsSize z → ∀ j : Fin R.n, ∃ (L : IntVariableSeq) (y : ℕ → A.M.F) (E : _), R.HasSize L z ∧ Adm d R lam y ∧
    ulim R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.sz z ∧ R.Hat (fun _ : Unit => L) E ∧
    (fun p => dist (A.reduceFiltration p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.mostP] fun p => (lam p.1 : ℝ)

end AbcFoundations.Heights
