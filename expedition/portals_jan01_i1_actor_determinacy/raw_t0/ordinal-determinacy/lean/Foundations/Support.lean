import Foundations.FixedHeight
import Foundations.ScoreOrder
import UniversalDet.CompanionFinite

/-! Working with all ordinal bounds at once. A support of rank below κ
can be evaluated at any larger height without changing its graph. -/
namespace UniversalDet.Foundations.Cross
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Order
variable {M Y : Z} {κ δ : Ord}

structure Supported (M : Z) (κ : Ord) where
  Y : Z
  hy : Y ∈ M
  ord : Y.IsOrdinal
  ne : Y.Nonempty
  f : Probe M Y κ
  vis : f.Visible M

structure Level (M : Z) (δ : Ord) where
  t : OrdinaryTower M δ
  m : ModelsZFC M
  cnt : (M : Set Z).Countable
  lim : IsSuccLimit δ

def Supported.view (p : Supported M κ) (le : κ ≤ δ) (sub : p.Y ⊆ Y) : Probe M Y δ :=
  ⟨p.f.support,p.f.graph,p.f.inside,p.f.small.trans_le le,Companion.widen sub p.f.fn⟩

theorem common (p q : Supported M κ) :
    ∃ Y ∈ M, Y.IsOrdinal ∧ Y.Nonempty ∧ p.Y ⊆ Y ∧ q.Y ⊆ Y := by
  rcases Arena.compare p.ord q.ord with h|h|h
  · exact ⟨_,q.hy,q.ord,q.ne,fun _ k => q.ord.isTransitive _ h k,fun _ k => k⟩
  · exact ⟨_,q.hy,q.ord,q.ne,fun _ k => h ▸ k,fun _ k => k⟩
  · exact ⟨_,p.hy,p.ord,p.ne,fun _ k => k,fun _ k => p.ord.isTransitive _ h k⟩

namespace Level
variable (u : Level M κ) (v : Level M δ)

def evaluate (le : κ ≤ δ) (p : Supported M κ) : v.t.Index → Ord :=
  (GHCode.board v.t v.m v.cnt v.lim p.hy p.ord p.ne).score
    (p.view le (fun _ h => h : p.Y ⊆ p.Y))

theorem cmp (le : κ ≤ δ) (p q : Supported M κ) (hy : Y ∈ M) (o : Y.IsOrdinal)
    (ne : Y.Nonempty) (hp : p.Y ⊆ Y) (hq : q.Y ⊆ Y) (s : Bool) :
    GH s M (p.view le hp) (q.view le hq) ↔
      ∀ k, compares s (v.evaluate le p k) (v.evaluate le q k) :=
  (GHCode.board v.t v.m v.cnt v.lim hy o ne).gh_iff s
    (f := p.view le hp) (g := q.view le hq) p.vis q.vis

theorem compare (le : κ ≤ δ) (s : Bool) (p q : Supported M κ) :
    (∀ k, compares s (u.evaluate le_rfl p k) (u.evaluate le_rfl q k)) ↔
      ∀ k, compares s (v.evaluate le p k) (v.evaluate le q k) := by
  obtain ⟨Y,hy,o,ne,hp,hq⟩ := common p q
  exact (u.cmp le_rfl p q hy o ne hp hq s).symm.trans (v.cmp le p q hy o ne hp hq s)

theorem approximate (hd : δ.toZFSet ∈ M) (reps : RepresentsAll v.t) :
    ScoreOrder.Approximates (v.evaluate le_rfl) := by
  intro p
  let b := GHCode.board v.t v.m v.cnt v.lim p.hy p.ord p.ne
  obtain ⟨i,l⟩ := b.minimum p.f
  have bound : ∀ k, (b.score p.f i).toZFSet ∈ (v.t.images k).map p.Y := by
    intro k
    rcases (l k).eq_or_lt with e|lt
    · rw [e]; exact b.score_lt p.vis k
    let j := v.t.images k
    have o := Iteration.maps_ordinal j.elem v.m.1.trans j.trans p.hy p.ord
    exact o.isTransitive _ (b.score_lt p.vis k) (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  obtain ⟨g,hg,c⟩ := GHCode.represent b hd reps (b.score_old p.vis i) bound
  exact ⟨⟨_,p.hy,p.ord,p.ne,g,hg⟩,⟨_,c⟩,fun k => (c k).le.trans (l k),
    fun h => (not_lt_of_ge (c i).ge) (h i)⟩

theorem equiv (le : κ ≤ δ) (hk : κ.toZFSet ∈ M) (reps : RepresentsAll u.t)
    (app : ScoreOrder.Approximates (v.evaluate le)) (p : Supported M κ) :
    ScoreOrder.Constant (u.evaluate le_rfl) p ↔ ScoreOrder.Constant (v.evaluate le) p :=
  ScoreOrder.iff_constant (a := u.evaluate le_rfl) (b := v.evaluate le)
    (u.compare v le false) (u.compare v le true) (u.approximate hk reps) app p

end Level
end
end UniversalDet.Foundations.Cross
