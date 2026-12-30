import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Statement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ}

def planeMass (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (mass n κ (fun j => a (top β, j)) - mass n κ fun j => a (bot β, j))

def CurveLawExact (ξ : CombOver W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : Witt p),
    Unif (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, Interlace (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : Witt p))) →
    k * nrm (ξ Z w a) ^ 2 - planeMass κ top bot a ≤
      ip (hS p (fun v => ptK (N v : ZMod p)) (fun v => ξ Z (shearRows top bot (N v : Witt p) w) a) (residuePoint s))
        (ξ Z (shearRows top bot s w) a)

structure IsWitness (ξ : CombOver W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : Witt p)
    (a b : σ × Fin n → ℝ≥0) (c : HarderNarasimhan.CurveFiltration (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) W.M) : Prop where
  fin : c.HasFiniteCurveDegree
  fib : c.fib (residuePoint s) = ξ Z (shearRows top bot s w) b
  generic : ∀ᶠ t in cofinite, c.fib (t : JetTheory.Kb p) = ξ Z (shearRows top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, ip (ξ Z (shearRows top bot (N v : Witt p) w) a) (ξ Z (shearRows top bot (N v : Witt p) w) b) -
      planeMass κ top bot b ≤ ∑ v, c.con (ptK (N v : ZMod p)) (ξ Z (shearRows top bot (N v : Witt p) w) a) - c.dg

def HasWitnesses (ξ : CombOver W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : Witt p),
    Unif (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, Interlace (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : Witt p))) → ∃ c, IsWitness ξ κ Z w top bot N s a a c

def rowShear {A σ : Type} [DecidableEq σ] (α γ : σ) (t : Witt p) (w : Matrix σ A (Witt p)) : Matrix σ A (Witt p) :=
  shearRows (fun _ : Unit => α) (fun _ => γ) t w

structure IsPlaneCurve (ξ : CombOver W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (JetTheory.Kb p))
    (c : HarderNarasimhan.CurveFiltration (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) W.M) : Prop where
  fin : c.HasFiniteCurveDegree
  dg : c.dg ≤ mass n κ (fun j => e (α, j)) - mass n κ fun j => e (γ, j)
  fib : ∃ B : Finset (JetTheory.Kb p), Disjoint B F ∧ ∀ t : JetTheory.Kb p, t ∉ B → ∀ t' : Witt p, t'.coeff 0 = t →
    c.fib (t : JetTheory.Kb p) = ξ Z (rowShear α γ t' w) e ∧
      nrm (ξ Z w e) ^ 2 ≤ c.con (t : JetTheory.Kb p) (ξ Z (rowShear α γ t' w) e)

def planePart {σ : Type} [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∨ x.1 = γ then a x else 0

end AbcNumberFields.DegreeFree.Continued.Curve
