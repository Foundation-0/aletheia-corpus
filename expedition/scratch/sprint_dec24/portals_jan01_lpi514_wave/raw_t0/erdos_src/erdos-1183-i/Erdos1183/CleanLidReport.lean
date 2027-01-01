import Erdos1183.CleanLidBook
import Erdos1183.CleanLidFrame

/-!
The only pre-epoch comparison needed for an opening list is the
incoming word on its displayed sites. The assignment of signs
to coordinates may depend on the two outer samples.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n : ℕ} {G Ω β Ξ Y ι σ : Type*}
    [Fintype Ω] [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]
    {R : Ω → Record} {μ : Law Ω}

structure Prior (P : World) (S L : Finset ℕ) (J : ℕ) (R : Ω → Record) (μ : Law Ω)
    (h : List (Sample P S L J)) (β Ξ Y ι : Type*) [Fintype Ξ] [Fintype Y]
    [Fintype ι] [DecidableEq ι] where
  source : Source Ω Ξ Y ι
  obs : Ω → β
  compare : Dominates μ source.law Set.univ obs (Real.exp (Levy.seed J))
  reads : ∀ z ∈ h, ∀ x y, obs x = obs y → ∀ j : Fin z.row.val.1.n,
    (R x).incoming P z.row.val.1.i (z.row.val.1.point j) =
    (R y).incoming P z.row.val.1.i (z.row.val.1.point j)
  strip : ∀ ξ y, ∃ a : Strip P S (newBands L J) ι,
    a.Realizes (R ∘ source.decode ξ y) (source.bank ξ y)

namespace Setup
variable [Fintype G] [DecidableEq G] (v : Setup P S L J n G) (r : v.First Ω)

def report {h : List (Sample P S L J)} (a : Prior P S L J R μ h β Ξ Y ι) :
    (v.grid r R).Report μ h (Levy.seed J) β Ξ Y ι where
  source := a.source
  obs := a.obs
  prior := a.compare
  reads x hx _ _ he := ⟨funext (a.reads x hx _ _ he),rfl⟩
  frame ξ y := v.frame r R h (a.strip ξ y).choose (a.strip ξ y).choose_spec

variable {early : σ → Remote.Restriction (P.KeysAt S J 0)} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 700000 in
theorem execute (w : Remote.Witnesses early J n)
    (a : ∀ k, ∀ h : List (Sample P S L J), h.length = moment J → (v.grid r R).present k h →
      Nonempty (Prior P S L J R μ h β Ξ Y ι)) :
    ∃ ρ, r.Success (v.path R) names μ early ρ := by
  have hp : 0 < J := Nat.zero_lt_of_lt v.batch.tested
  have hq := v.ready.ordinary.total P.kit rfl v.batch.region (hp.trans_le v.batch.room)
    le_rfl (v.batch.exacted_le le_rfl (next_growth hp)) (Nat.zero_le _)
  exact Remote.Plane.Kernel.execute v.ready w hq (v.book r R)
    (fun k h he ht => (a k h he ht).map <| v.report r)

end Setup
end
end Erdos1183.World.Lid
