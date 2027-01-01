import Foundations.NamedStages
import UniversalDet.ColumnFill

/-! A single internal ordinal bounds the names needed for a set of
outputs. Totalizing their evaluation gives the surjection clause
of Proposition 2.4 without using the identification of the alphabet. -/
namespace UniversalDet.Foundations.Names
noncomputable section
open ZFSet Search.Code Search.Code.Listing Search.Code.Small
variable {J M C F T x X Y : Z} {δ : Ord} {s : OrdinaryTower M δ}

def Query : Forcing.Binary (Fin 2) := fun J v x T =>
  (∀ z ∈ T, OrdinalTest z) ∧ Eval J (v 0) (v 1) T x

theorem query_code : Forcing.Definable Query := by
  intro ι f x t
  unfold Query
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  apply eval_code

def graph (J C F Y X : Z) :=
  (prod Y X).sep fun z => ∃ t ∈ Y, ∃ x ∈ X, z = pair t x ∧ Eval J C F t x

theorem graph_in (j : ModelsZF J) (hc : C ∈ J) (hf : F ∈ J) (hy : Y ∈ J) (hx : X ∈ J) :
    graph J C F Y X ∈ J := by
  have c : Expressible (fun W (v : Option (Fin 4) → Z) =>
      ∃ t ∈ v (some 2), ∃ x ∈ v (some 3), v none = pair t x ∧ Eval W (v (some 0)) (v (some 1)) t x) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply eval_code
  exact c.sep j (j.product hy hx) ![C,F,Y,X] (by
    intro i; fin_cases i; exact hc; exact hf; exact hy; exact hx)

theorem graph_value (h : pair T x ∈ graph J C F Y X) : Eval J C F T x := by
  obtain ⟨_,_,_,_,e,k⟩ := (mem_sep.mp h).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact k

theorem cover (j : ModelsZF J) (hc : C ∈ J) (hf : F ∈ J) (hx : X ∈ J) (ne : X.Nonempty)
    (h : ∀ x ∈ X, Named J C F s x) :
    ∃ Y ∈ J, Alphabet J Y ∧ ∃ f ∈ J, Onto Y X f := by
  obtain ⟨B,hb,w⟩ := Forcing.collection j hx query_code
    (show InModel J ![C,F] by intro i; fin_cases i; exact hc; exact hf)
  let D := B.rank.toZFSet
  let Y := D.powerset ∩ J
  have hd := j.rankOrdinal hb
  have hy : Y ∈ J := j.power _ hd
  have a : ∀ t : Z, t ∈ Y ↔ t ∈ J ∧ t ⊆ D := by
    intro t
    unfold Y
    rw [mem_inter,mem_powerset,and_comm]
  refine ⟨Y,hy,⟨_,hd,a⟩,Columns.total j hy hx ne (graph_in j hc hf hy hx)
    (fun {_ _ _} l k => (graph_value l).unique j (graph_value k)) ?_⟩
  intro x k
  obtain ⟨S,u,e⟩ := h _ k
  obtain ⟨T,t,o,r⟩ := w _ k ⟨_,u.1.1,fun _ l => ordinal_iff.mpr (u.1.2 _ l),e⟩
  have it := j.trans _ hb t
  have q : T ∈ Y := (a _).mpr ⟨it,bound (J := J)
    ⟨it,fun _ l => ordinal_iff.mp (o _ l)⟩ (rank_lt_of_mem t)⟩
  exact ⟨_,q,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨q,k⟩,_,q,_,k,rfl,r⟩⟩

end
end UniversalDet.Foundations.Names

namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M : Z} {δ : Ord} {s : OrdinaryTower M δ}

theorem surjection (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (high : Companion.Abundant M) (large : LargeSections M)
    (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a)
    (fixed : ∀ S, OrdSet M S → GHCode.Canonical M S → Fixed s S) :
    ∀ X ∈ (N M).carrier, ZFSet.Nonempty X → ∃ Y ∈ (N M).carrier,
      Alphabet (N M).carrier Y ∧ ∃ f ∈ (N M).carrier, Onto Y X f := by
  intro X hx ne
  obtain ⟨η,hd,k⟩ := (component_mem m.1).mp hx
  exact Names.cover (union_zf m high large) (sets_mem m.1 hd) (filter_mem m high large hd) hx ne
    (fun _ u => section_names m unb high large ord fixed hd ((component_zf m.1 hd).trans _ k u))

end
end UniversalDet.Foundations.Berkeley
