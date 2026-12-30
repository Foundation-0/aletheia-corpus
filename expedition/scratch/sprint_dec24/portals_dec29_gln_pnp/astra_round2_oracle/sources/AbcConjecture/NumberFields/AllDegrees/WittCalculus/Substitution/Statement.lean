import AbcConjecture.NumberFields.AllDegrees.WittCalculus.GridStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc.GridSub
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

def substPoint (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : Pt p ι (O K fun _ : Fin d => n) :=
  Pt.frob (fun l => n - dep l) fun l => eval₂ (WittVector.map C) (uni p (fun _ : Fin d => n) K) (Ξ l)

def SubstEval : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : O K dep), (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (substPoint p n K dep Ξ) R) =
      ev K dep (Pt.frob (fun l => n - dep l) fun l => eval z (Ξ l)) R

def SubstDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : O K dep), (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ weightedDegreeLE p dep K 1 N →
    ev K dep (substPoint p n K dep Ξ) R ∈ weightedDegreeLE p (fun _ : Fin d => n) K 1 (e₀ * N)

def SubstIndex : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ) (R : O K dep),
    (∀ l, dep l ≤ n) → R ∈ indGt dep K (Pt.frob (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (substPoint p n K dep Ξ) R ∈ indGt (fun _ : Fin d => n) K y 1 θ

end AbcNumberFields.DegreeFree.Calc.GridSub
