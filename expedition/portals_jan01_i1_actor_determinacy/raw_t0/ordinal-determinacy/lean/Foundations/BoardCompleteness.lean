import Foundations.ExtendibleCut
import Foundations.ThreeInputs

/-! On a common domain, use a single bound for the signed tests
of a subset of that bound. -/
namespace UniversalDet.Foundations.Agreement
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {D M V X Y S A : Z} {δ θ α : Ord}

def Full (b : Board D Y δ M) :=
  ∀ α : Ord, α.toZFSet ∈ M → (∀ k, α.toZFSet ∈ (b.tower.images k).map Y) →
    ∃ f : Probe D Y δ, f.Visible M ∧ b.RepresentsAt f α

theorem full (b : Board D Y δ M) (hd : δ.toZFSet ∈ M) (r : RepresentsAll b.tower)
    (low : ∀ X ∈ M, X.rank < δ → X ∈ D) : Full b := by
  intro α ha ub
  let c := GHCode.board b.tower b.model b.count b.limit (b.sub b.bound) b.ordinal b.inhabited
  obtain ⟨f,hf,e⟩ := GHCode.represent c hd r ha ub
  have h := low _ f.inside f.small
  have fn : IsFunc (CountableIn D f.support) Y f.graph := by rw [← b.same h]; exact f.fn
  let g : Probe D Y δ := ⟨_,_,h,f.small,fn⟩
  exact ⟨g,hf,(b.rep_iff (f := g) hf).mpr ((c.rep_iff hf).mp e)⟩

def Signed (b : Board D Y δ M) (S : Z) :=
  ∀ f : Probe D Y δ, f.Visible M → b.Constant f → Tests true M f S ∨ Tests false M f S

theorem signed_iff (b : Board D Y δ M) (h : Full b) (ord : Fixed b.tower Y)
    (hs : OrdSet M S) (sub : S ⊆ Y) : Signed b S ↔ Fixed b.tower S := by
  constructor
  · intro t
    suffices inc : ∀ k l, (b.tower.images k).map S ⊆ (b.tower.images l).map S from
      fun k l => ZFSet.ext (fun _ => ⟨fun q => inc k l q,fun q => inc l k q⟩)
    intro k l x hx
    let j := b.tower.images k
    have ox := b.tower.image_ordinals k hs.1 hs.2 x hx
    rw [← ox.toZFSet_rank_eq] at hx ⊢
    have ha := old_ordinal b.tower.base (b.tower.target k (j.trans _ (j.elem.maps hs.1) hx))
    have y := Persist.map_subset b.model.1 j hs.1 (b.sub b.bound) sub hx
    obtain ⟨f,hf,e⟩ := h _ ha (fun i => by rw [ord i k]; exact y)
    rcases t f hf ⟨_,e⟩ with yes|no
    · have w : (b.score f l).toZFSet ∈ (b.tower.images l).map S := (b.tests_iff true hf hs.1).mp yes l
      rwa [e l] at w
    have u : (b.score f k).toZFSet ∉ (b.tower.images k).map S := (b.tests_iff false hf hs.1).mp no k
    rw [e k] at u
    exact (u hx).elim
  rintro fixed f hf ⟨β,c⟩
  obtain ⟨i⟩ := b.some_index
  have read (yes : Bool) (k : sign yes β.toZFSet ((b.tower.images i).map S)) :
      Tests yes M f S := by
    apply (b.tests_iff yes hf hs.1).mpr
    intro l
    rwa [c l,fixed l i]
  by_cases hit : β.toZFSet ∈ (b.tower.images i).map S
  · exact .inl (read true hit)
  exact .inr (read false hit)

abbrev Seen (D Y : Z) (δ : Ord) := { f : Probe D Y δ // f.Visible D }

def scores (b : Board D Y δ M) (f : Seen D Y δ) := b.score f.val

theorem approximates (b : Board D Y δ M) (h : Full b)
    (old : ∀ f : Probe D Y δ, f.Visible M → f.Visible D) :
    ScoreOrder.Approximates (scores b) := by
  intro f
  have hf : f.val.Visible M := b.sub f.property
  obtain ⟨k,w⟩ := b.minimum f.val
  have lt (l) : (b.score f.val k).toZFSet ∈ (b.tower.images l).map Y := by
    have e := b.score_lt hf l
    rcases (w l).eq_or_lt with t|t
    · rwa [t]
    let j := b.tower.images l
    exact (maps_ordinal j.elem b.model.1.trans j.trans (b.sub b.bound) b.ordinal).isTransitive _ e
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr t)
  obtain ⟨g,hg,c⟩ := h _ (b.score_old hf k) lt
  exact ⟨⟨g,old g hg⟩,⟨_,c⟩,fun i => (c i).le.trans (w i),fun e => (ne_of_lt (e k)) (c k)⟩

end
end UniversalDet.Foundations.Agreement
