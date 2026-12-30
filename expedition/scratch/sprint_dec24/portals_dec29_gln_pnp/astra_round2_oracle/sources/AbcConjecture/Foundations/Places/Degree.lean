module

public import AbcConjecture.Foundations.Places.ArithmeticData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

def supNorm {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
def fstProjMatrix (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
def inrMatrix (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
def bijectionMatrix (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
def sumLogRowSupport {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace Arith
variable (A : Arith) {ι κ : Type} [Fintype ι] [Fintype κ]
def tauAtE (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.bar ℓ (S.map (intCastMatrix₂ ℚ t))) ((A.bar ℓ S).map t)
def eTotalTorsion (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.tauAtE ℓ t S
def supDef (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.bar ℓ (S ⊔ S')) (A.bar ℓ S ⊔ A.bar ℓ S')).toReal
variable {A}
abbrev img (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := PP.Sub.map (intCastMatrix₂ ℚ t) S
abbrev ker (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ PP.Sub.comap (intCastMatrix₂ ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := PP.Sub.comap (intCastMatrix₂ ℚ (inrMatrix ι κ)) S
abbrev sharp (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := PP.Sub.map (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) S
abbrev perm (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := PP.Sub.map (bijectionMatrix ℚ e) S
abbrev subDirectSum (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := PP.Sub.oplus S S'
abbrev copies (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := PP.Sub.pi fun _ : Fin n => S
end Arith

open Arith in
structure Degree (A : Arith) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Word S → A.eTotalTorsion t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.Word S → deg S ≤ 0
  oplus : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.Word S → A.Word S' →
    deg (subDirectSum S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.Word S → deg (perm e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.Word S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.steps, -Real.binEntropy (FiniteLengthSystem.lg U) ≤ deg U
  img : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Word S →
    Function.Injective g.mulVec →
    deg S + A.tau g S - FiniteLengthSystem.lg S * Real.log (supNorm g) - sumLogRowSupport g ≤ deg (Arith.img g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.Word S →
    deg S + A.tau (fstProjMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (sharp S)

end AbcFoundations
