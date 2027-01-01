import Foundations.ReflectTests

/-! The normalized hereditary representation condition. Reindexing
uses the direct image of an argument under a ground-model function.
The support supplied by a representative has rank and size below δ. -/
namespace UniversalDet.Foundations.Cross
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Preserve Iteration
variable {M I S : Z} {κ δ η ζ α : Ord} {s : OrdinaryTower M δ}

def pull (p : Supported M δ) (I e y : Z) :=
  reindex (CountableIn M I) p.f.support (CountableIn M p.f.support) p.Y e p.f.graph y

def Hereditary (s : OrdinaryTower M δ) (p : Supported M δ) :=
  ∀ I ∈ M, I.rank < δ → ∀ e ∈ M, IsFunc I p.f.support e →
    ∀ y ∈ p.Y, ∃ ξ : Ord, Represents s I (pull p I e y) ξ.toZFSet

def AllHereditary (s : OrdinaryTower M δ) :=
  ∀ ξ : Ord, ξ.toZFSet ∈ M → ∃ p : Supported M δ,
    (∃ η < δ, ∃ e ∈ M, Onto η.toZFSet p.f.support e) ∧
    Represents s p.f.support p.f.graph ξ.toZFSet ∧ Hereditary s p

theorem AllHereditary.reps (h : AllHereditary s) : RepresentsAll s := by
  intro ξ k
  obtain ⟨p,⟨η,lt,e,he,u⟩,r,_⟩ := h _ k
  refine ⟨_,p.f.inside,_,lt,_,he,u,p.Y.rank,?_,_,p.vis,?_,r⟩
  · rw [p.ord.toZFSet_rank_eq]; exact p.hy
  rw [p.ord.toZFSet_rank_eq]
  exact p.f.fn

namespace ReflectionMap
variable (w : ReflectionMap M κ η ζ)

def Reads (q : Supported M κ) (p : Supported M δ) : Prop :=
  ∃ Y ∈ rankIn M η, w.j Y = p.Y ∧ q.Y = p.Y ∧
    ∃ F ∈ rankIn M η, w.j F = p.f.graph ∧ w.j q.f.support = p.f.support ∧
      w.Trace q.f.support Y F q.f.graph

def code (p : Supported M δ) := pair p.Y (pair p.f.support p.f.graph)

theorem code_in (m : ModelsZF M) (p : Supported M δ) : code p ∈ M :=
  m.ordered p.hy (m.ordered p.f.inside p.vis)

theorem self (p : Supported M κ) (h : w.Hit (code p)) (lt : p.f.support.rank < η)
    (fix : ∀ x ∈ M, x.rank ≤ p.f.support.rank → w.j x = x) : w.Reads p p := by
  obtain ⟨⟨Y,hy,eq⟩,k⟩ := w.split h
  obtain ⟨F,hf,e⟩ := (w.split k).2
  have hx := rankIn_iff.mpr ⟨p.f.inside,lt⟩
  refine ⟨Y,hy,eq,rfl,F,hf,e,fix _ p.f.inside le_rfl,?_⟩
  have t := fixed (w := w) hx hy hf fix (by rw [eq,e]; exact p.f.fn)
  rwa [e] at t

theorem shrink (v : Level M δ) (le : κ ≤ δ) (p : Supported M δ) (h : w.Hit (code p))
    (her : Hereditary v.t p) :
    ∃ q : Supported M κ, w.Reads q p ∧ ScoreOrder.Constant (v.evaluate le) q := by
  obtain ⟨⟨Y,hy,eq⟩,k⟩ := w.split h
  obtain ⟨⟨X,hx,ex⟩,F,hf,ef⟩ := w.split k
  obtain ⟨y,hm⟩ := p.ne
  have he := w.graph_in hx
  have acts := w.acts hx
  rw [ex] at acts
  have xm := low hx
  have small := (rankIn_iff.mp hx).2.trans w.small
  obtain ⟨ξ,c⟩ := her _ xm (small.trans_le le) _ he acts _ hm
  let e := graphOn X w.j
  let g : Probe M p.Y κ := ⟨X,pull p X e y,xm,small,reindex_fn _ _ p.f.fn hm⟩
  have hg : g.Visible M := reindex_in w.m (countable_in w.m xm) p.f.inside
    (countable_in w.m p.f.inside) p.hy he p.vis hm
  let q : Supported M κ := ⟨p.Y,p.hy,p.ord,p.ne,g,hg⟩
  refine ⟨q,⟨Y,hy,eq,rfl,F,hf,ef,ex,?_⟩,ξ,?_⟩
  · have tr := reindexed (w := w) hx hy hf (by rw [ex,eq,ef]; exact p.f.fn)
      (y := y) (by rwa [eq])
    rw [ex,eq,ef] at tr
    exact tr
  let b := GHCode.board v.t v.m v.cnt v.lim p.hy p.ord p.ne
  exact (b.rep_iff (f := q.view le (fun _ h => h : q.Y ⊆ q.Y)) hg).mpr c

end ReflectionMap
end
end UniversalDet.Foundations.Cross
