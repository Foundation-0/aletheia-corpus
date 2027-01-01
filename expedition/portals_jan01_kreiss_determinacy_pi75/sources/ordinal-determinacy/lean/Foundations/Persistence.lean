import Foundations.MasterDescent

/-! Theorem 2.25 and the three comparison clauses of the frozen
Persists interface. Only ordinary towers with representations and
fixed images of the old inner ordinal sets enter this argument. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode
variable {S : Z} {N : Z → Expanded}

theorem descent (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (lim : IsSuccLimit δ) (hd : δ.toZFSet ∈ M)
    (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (a : Base M P R) (ht : IsTop P R t) (cl : Total M P R)
    (small : P.rank < δ) (gen : Generic M P R g)
    (u : OrdinaryTower (extension M g) δ) (st : Stable s u)
    (hs : OrdSet (extension M g) S) (common : ∃ T ∈ extension M g, ∀ k, (u.images k).map S = T) :
    S ∈ M := by
  obtain ⟨T,hT,img⟩ := common
  by_contra fresh
  let X := S.rank.toZFSet
  have hx : X ∈ M := old_ordinal a ((a.zf gen).rankOrdinal hs.1)
  have sub : S ⊆ X := by
    intro x h
    have w := Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem h)
    rwa [(hs.2 x h).toZFSet_rank_eq] at w
  obtain ⟨k⟩ := s.system.some_index cnt
  let j := s.images k
  let α := (j.map X).rank
  have ox := isOrdinal_toZFSet S.rank
  have e : j.map X = α.toZFSet := (maps_ordinal j.elem m.1.trans j.trans hx ox).toZFSet_rank_eq.symm
  have ha : α.toZFSet ∈ M := old_ordinal s.base (s.target k (e ▸ j.elem.maps hx))
  obtain ⟨Y,hy,o,ne,ub⟩ := bound_for s m.1 r k ha
  let b := board s m cnt lim hy o ne
  let c : Board M Y δ (extension M g) :=
    ⟨m.1,a.zfc gen m.2,extension_countable cnt g,a.ground gen,
     cl.old a gen,lim,hy,o,ne,u⟩
  obtain ⟨H,hh,cat⟩ := catalog_exists b hd r ha
  have w := reports b c ha cat st hs.1 img
  obtain ⟨σ,hσ,eq⟩ := (eval_extension M g S).mp hs.1
  obtain ⟨τ,hτ,z⟩ := (eval_extension M g T).mp hT
  obtain ⟨p,hp,h⟩ := force_novel a ht gen hx hy hh hσ hτ (by rwa [eq]) (by rwa [eq])
    (by rwa [eq,z])
  exact contradiction b k a ht cl small (gen.cond p hp) hd r hx ox e ha cat ub hσ h

theorem persists (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (lim : IsSuccLimit δ) (hd : δ.toZFSet ∈ M)
    (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (sub : (N M).carrier ⊆ M) (fixed : ∀ S, OrdSet (N M).carrier S → Fixed s S)
    (b : Base M P R) (ht : IsTop P R t) (cl : LiteralClosed M P R)
    (small : P.rank < δ) (gen : Generic M P R g)
    (u : OrdinaryTower (extension M g) δ) (v : RepresentsAll u) :
    Persists s u N := by
  have st := stable m cnt lim hd s r b ht (Total.closed m b cl) small gen u v
  refine ⟨?_,fun _ h => descent m cnt lim hd s r b ht (Total.closed m b cl) small gen u st h,?_⟩
  · intro S hs
    exact image m cnt (b.zfc gen m.2) (extension_countable cnt g) (b.ground gen)
      (b.old (dc_zfc m) cl gen (eval_extension _ _)) (fun _ => old_ordinal b)
      lim hd r st ⟨sub hs.1,hs.2⟩ (fixed S hs)
  intro X hx lt Y hy o _ F hf fn α ha e
  exact representation m cnt lim hd s r b ht cl small gen u v hx lt hy o hf fn ha e

end
end UniversalDet.Foundations.Persist
