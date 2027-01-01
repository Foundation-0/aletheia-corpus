import Continuum.Recognize
namespace CanonicalContinuum.Tag
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M N V I R X S K J H G F T W B D Y E U A C p q r i j k x y z a b : Z}

variable {e : Z → Z}

/-- Internal back-and-forth certificates avoid any chosen well-order of the copy. -/
def Match (X R F i p : Z) :=
  (∀ a ∈ i, ∃ q ∈ X, lt R q p ∧ pair a q ∈ F) ∧
  (∀ q ∈ X, lt R q p → ∃ a ∈ i, pair a q ∈ F)

def IndexAt (N X R i p : Z) :=
  ∃ F ∈ N, Match X R F i p ∧ ∀ a ∈ i, ∀ q ∈ X, pair a q ∈ F → Match X R F a q

namespace Copy
variable (c : Copy D Y X R e)
include c

theorem earlier (b : j ∈ D) (v : q ∈ X) (t : lt R q (e (mark j))) :
    ∃ k ∈ j, q = e (mark k) := by
  obtain ⟨p,hp,rfl⟩ := c.onto _ v
  obtain ⟨k,_,rfl,l⟩ := to_mark ((c.less hp (mark_in b)).mp t)
  exact ⟨_,l,rfl⟩

theorem index_unique (o : i.IsOrdinal) (b : j ∈ D)
    (h : IndexAt N X R i (e (mark j))) : i = j := by
  induction i using ZFSet.inductionOn generalizing j with
  | _ i ih =>
    obtain ⟨F,f,u,v⟩ := h
    have step (a) (ha : a ∈ i) (k) (hk : k ∈ j) (r : pair a (e (mark k)) ∈ F) : a = k := by
      have t := c.ord.isTransitive _ b hk
      exact ih _ ha (o.mem ha) t ⟨F,f,v _ ha _ (c.maps _ (mark_in t)) r,
        fun _ l => v _ (o.isTransitive _ ha l)⟩
    ext a
    constructor
    · intro ha
      obtain ⟨q,vq,l,r⟩ := u.1 _ ha
      obtain ⟨k,hk,rfl⟩ := c.earlier b vq l
      exact (step _ ha _ hk r).symm ▸ hk
    intro ha
    have t := c.ord.isTransitive _ b ha
    obtain ⟨k,hk,r⟩ := u.2 _ (c.maps _ (mark_in t)) ((c.marks_lt t b).mpr ha)
    exact step _ hk _ ha r ▸ hk

def enum (D : Z) (e : Z → Z) := graphOn D fun i => e (mark i)

theorem enum_mem (m : ModelsZF N) (d : D ∈ N) (y : Y ∈ N) (xv : X ∈ N)
    (f : graphOn (nodes D Y) e ∈ N) : enum D e ∈ N := by
  let pred := fun z => ∃ i ∈ D, ∃ q ∈ X, z = pair i q ∧ ∃ p ∈ nodes D Y,
    p = pair mTag i ∧ pair p q ∈ graphOn (nodes D Y) e
  have eq : enum D e = (prod D X).sep pred := by
    ext z
    constructor
    · intro h
      obtain ⟨i,a,rfl⟩ := mem_graphOn.mp h
      have k := mark_in (Y := Y) a
      have b := c.maps _ k
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,i,a,_,b,rfl,_,k,rfl,
        pair_graphOn.mpr ⟨k,rfl⟩⟩
    intro h
    obtain ⟨_,i,a,q,_,rfl,p,_,rfl,r⟩ := mem_sep.mp h
    exact pair_graphOn.mpr ⟨a,(pair_graphOn.mp r).2⟩
  rw [eq]
  have w : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ i ∈ v (some 0), ∃ q ∈ v (some 1), v none = pair i q ∧
        ∃ p ∈ v (some 2), p = pair (v (some 3)) i ∧ pair p q ∈ v (some 4)) := by firstOrder
  exact w.sep m (m.product d xv) ![D,X,nodes D Y,mTag,graphOn (nodes D Y) e] (by
    intro l; fin_cases l; exact d; exact xv; exact nodes_mem m d y; exact m.empty; exact f)

theorem match_enum (b : j ∈ D) : Match X R (enum D e) j (e (mark j)) := by
  constructor
  · intro a ha
    have t := c.ord.isTransitive _ b ha
    exact ⟨_,c.maps _ (mark_in t),(c.marks_lt t b).mpr ha,pair_graphOn.mpr ⟨t,rfl⟩⟩
  intro q v l
  obtain ⟨k,hk,rfl⟩ := c.earlier b v l
  exact ⟨_,hk,pair_graphOn.mpr ⟨c.ord.isTransitive _ b hk,rfl⟩⟩

theorem index (f : enum D e ∈ N) (b : j ∈ D) : IndexAt N X R j (e (mark j)) := by
  refine ⟨_,f,c.match_enum b,?_⟩
  intro a _ q _ r
  obtain ⟨v,rfl⟩ := pair_graphOn.mp r
  exact c.match_enum v

end Copy
end
end CanonicalContinuum.Tag
