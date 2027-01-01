import Erdos1183.CleanYBuild
import Erdos1183.CleanYArchive

/-!
Instantiate the abstract opening grid with the actual product of
first-conditioned slabs and independent thinning coins. The only
remaining inputs are deterministic descriptions, their counts,
and the pre-epoch comparison of queried signs.
-/
namespace Erdos1183.Near.Remote.Plane.Kernel
open Finset Law Growth Growth.Time Schedule.Levy
open scoped Classical
noncomputable section

variable {W : Type} {Ω M D G τ σ δ B β Ξ Y A : Type*} {Λ : G → Type*} {J n : ℕ}
    [Fintype G] [DecidableEq D] [DecidableEq W] [DecidableEq G]
    [∀ g, DecidableEq (Λ g)] [Fintype W] [∀ g, Fintype (Λ g)]
    {p : Plane W G Λ D J n}
    (r : p.Kernel Ω) (f : τ → p.Row Ω M) (names : τ → ℕ → Finset M)

def grid : Opening.Grid Ω τ W M (Index W Λ) (Letter W Λ) J where
  gate j := (f j).gate
  names := names
  law := r.law

def links : (r.grid f names).Links where
  block := p.piece
  short j := (f j).short
  pos j := (f j).positive
  size j := (f j).small
  inc j _ h := (f j).incident h
  width := p.small

variable [Fintype Ω] [Fintype τ] {μ : Law Ω} {early : σ → Restriction W}

omit [Fintype τ] in
theorem marginals (μ : Law Ω) : (r.grid f names).marginals μ :=
  fun x _ j => (f j).marginal r x

def Success (μ : Law Ω) (early : σ → Restriction W) (ρ : Law (Ω × Draws W Λ)) :=
  (r.grid f names).Result μ r.pins early ρ

variable {r f names} {ρ : Law (Ω × Draws W Λ)}

theorem Success.support (h : r.Success f names μ early ρ) {x : Ω} {y : Draws W Λ}
    (hy : 0 < ρ.mass (x,y)) :
    0 < μ.mass x ∧
    (∀ z : Sigma Λ, 0 < (r.first x z).mass (y (.inr z))) ∧
    (∀ j, (f j).gate.bound ≤ ((f j).mask y).card ∨
       (f j).gate.loss < (errors ((f j).word x) ((f j).target x) \ (f j).mask y).card) ∧
    (∀ j, (early j).keeps (fun w => p.test w none y)) := by
  obtain ⟨hx,hp,hc,hw⟩ := Opening.Grid.Result.support h hy
  exact ⟨hx,r.component hp,hc,hw⟩

variable [DecidableEq M] [DecidableEq τ] [Fintype σ] [DecidableEq σ]
    [Fintype Ξ] [Fintype Y] [Fintype A] [DecidableEq A]

theorem execute (a : Opening.Ready J) (w : Witnesses early J n)
    (total : ∑ _ : W, prune J ≤ Schedule.Levy.charge J)
    (book : ∀ k, (r.grid f names).Book k δ B)
    (report : ∀ k, ∀ h : List τ, h.length = moment J → (r.grid f names).present k h →
      Nonempty ((r.grid f names).Report μ h (seed J) β Ξ Y A)) :
    ∃ ρ, r.Success f names μ early ρ :=
  Opening.Grid.execute a (r.links f names) (r.marginals f names μ) book report r.pins w total

end
end Erdos1183.Near.Remote.Plane.Kernel
