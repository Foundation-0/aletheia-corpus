import Foundations.SeedOrderValue

/-! Transfer the graph reindexing rule at the pointwise image of
any subset of its domain. The reindexing map need not be onto. -/
namespace UniversalDet.Foundations.SeedOrder
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation
open OrderTest

variable (w : Founded M κ g)

theorem range_values (hi : I ∈ M) (hs : S ∈ M) (he : E ∈ M) (d : IsFunc I S E) (l : A ⊆ I) :
    RangeTest (w.map S) (w.map E) (imageSupport w.map A) (imageSupport w.map (values A S E)) := by
  have m := w.model.1
  have f : IsFunc (w.map I) (w.map S) (w.map E) :=
    ((Expressible.mapping (0 : Fin 3) 1 2).transfer w.elem m.trans w.trans ![I,S,E]
      (by intro i; fin_cases i; exact hi; exact hs; exact he)).mp d
  intro y _
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := mem_range.mp h
    obtain ⟨_,i,e⟩ := (mem_sep.mp x.property).2
    exact ⟨_,mem_range.mpr ⟨⟨_,i⟩,rfl⟩,w.elem.entry m.trans w.trans he e⟩
  rintro ⟨i,k,t⟩
  obtain ⟨u,rfl⟩ := mem_range.mp k
  obtain ⟨x,r,_⟩ := d.2 _ (l u.property)
  have j := (w.elem.mem (m.trans _ hi (l u.property)) hi).mp (l u.property)
  have v : x ∈ values A S E := mem_sep.mpr ⟨(pair_mem_prod.mp (d.1 r)).2,_,u.property,r⟩
  exact mem_range.mpr ⟨⟨_,v⟩,(f.2 _ j).unique (w.elem.entry m.trans w.trans he r) t⟩

theorem reindex_entry (hv : V ∈ M) (hs : S ∈ M) (ht : T ∈ M) (hy : Y ∈ M) (he : E ∈ M)
    (hf : F ∈ M) (k : y ∈ Y) (i : a ∈ w.map V) (j : b ∈ w.map T) (u : r ∈ w.map Y)
    (d : RangeTest (w.map S) (w.map E) a b) (l : pair b r ∈ w.map F) :
    pair a r ∈ w.map (reindex V S T Y E F y) := by
  let D := reindex V S T Y E F y
  have m := w.model.1
  have code : Expressible (fun _ (z : Fin 7 → Z) =>
      ∀ a ∈ z 0, ∀ u ∈ z 3,
        Candidate (z 1) (z 2) (z 4) (z 5) a u → pair a u ∈ z 6) := by
    unfold Candidate RangeTest
    firstOrder
  have t : InModel M ![V,S,T,Y,E,F,D] := by
    intro p; fin_cases p; exact hv; exact hs; exact ht; exact hy; exact he; exact hf
    exact reindex_in m hv hs ht hy he hf k
  have h : ∀ a ∈ V, ∀ u ∈ Y, Candidate S T E F a u → pair a u ∈ D :=
    fun _ z _ e c => reindex_iff.mpr ⟨z,e,.inl c⟩
  exact (code.transfer w.elem m.trans w.trans _ t).mp h _ i _ u ⟨_,j,d,l⟩

abbrev recode (M I S X E F y : Z) :=
  reindex (CountableIn M I) S (CountableIn M S) (insert X X) E F y

theorem recode_constant (hi : I ∈ M) (hs : S ∈ M) (x : X ∈ M) (he : E ∈ M)
    (hf : F ∈ M) (k : y ∈ insert X X) (d : IsFunc I S E) (l : A ⊆ I)
    (i : ∀ {g}, ∀ v : Founded M κ g, imageSupport v.map A ∈ v.map (CountableIn M I))
    (j : ∀ {g}, ∀ v : Founded M κ g,
      imageSupport v.map (values A S E) ∈ v.map (CountableIn M S))
    (h : ConstantOn M κ X F (values A S E) r) :
    ConstantOn M κ X (recode M I S X E F y) A r := by
  intro g v
  have m := v.model.1
  exact ⟨(h v).1,reindex_entry v (countable_in m hi) hs (countable_in m hs) (m.adjoin x x)
    he hf k (i v) (j v) (h v).1 (range_values v hi hs he d l) (h v).2⟩

end
end UniversalDet.Foundations.SeedOrder
