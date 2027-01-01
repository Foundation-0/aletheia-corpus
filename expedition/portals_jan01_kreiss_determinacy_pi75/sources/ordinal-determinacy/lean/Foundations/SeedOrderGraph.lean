import Foundations.SeedOrderFamily

/-! The single ground graph also evaluates at pointwise images of
arbitrary ground subsets, including uncountable ones. -/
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

theorem Graph.map (x : X ∈ M) (h : S ∈ M) (f : Graph M κ U Γ X S F) :
    IsFunc (w.map (CountableIn M S)) (w.map (insert X X)) (w.map F) := by
  have m := w.model.1
  exact ((Expressible.mapping (0 : Fin 3) 1 2).transfer w.elem m.trans w.trans
    ![CountableIn M S,insert X X,F] (by
      intro i; fin_cases i; exact countable_in m h; exact m.adjoin x x; exact f.member)).mp f.func

theorem Graph.family (b : Basis M U Γ) (x : X ∈ M) (h : S ∈ M) (f : Graph M κ U Γ X S F) :
    Family w.target (w.map (conditions M U Γ)) (relation w (conditions M U Γ))
      (filterName (w.map (conditions M U Γ))) (w.map X) (w.map (CountableIn M S)) (w.map F) := by
  let P := conditions M U Γ
  let K := rankIn M κ
  have m := w.model.1
  have i := b.club.member
  have k := m.rank_mem w.card.2.1.1
  have e : Family w.target (w.map P) (w.map (endSteps K P))
      (w.map (filterName P)) (w.map X) (w.map (CountableIn M S)) (w.map F) :=
    ((family_code (0 : Fin 6) 1 2 3 4 5).transfer w.elem m.trans w.trans
      ![P,endSteps K P,filterName P,X,CountableIn M S,F] (by
        intro j; fin_cases j; exact i; exact (step_base m k i).order.order
        exact filterName_mem m i; exact x; exact countable_in m h; exact f.member)).mp f.reads
  have y : w.map (endSteps K P) = relation w P := map_end m w.image k i
  have z : w.map (filterName P) = filterName (w.map P) := map_filter m w.image w.model_target.1 i
  rw [y,z] at e
  exact e

theorem Graph.reading (b : Basis M U Γ) (x : X ∈ M) (s : Support M κ U Γ S)
    (f : Graph M κ U Γ X S F) (h : A ∈ M) (l : A ⊆ S) :
    ∃ a ∈ w.map (insert X X), pair (imageSupport w.map A) a ∈ w.map F ∧
      Reads w.target (w.map (conditions M U Γ)) (relation w (conditions M U Γ))
        (filterName (w.map (conditions M U Γ))) (w.map X) (imageSupport w.map A) a := by
  have i := domain w s h l
  have d := f.map w x s.member
  obtain ⟨a,r,_⟩ := d.2 _ i
  have k := (pair_mem_prod.mp (d.1 r)).2
  exact ⟨_,k,r,f.family w b x s.member _ i _ (w.trans _ (w.elem.maps (w.model.1.adjoin x x)) k) r⟩

theorem Graph.local_value (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M) (o : X.IsOrdinal) (s : Support M κ U Γ S)
    (f : Graph M κ U Γ X S F) (h : A ∈ M) (l : A ⊆ S) :
    ∃ a ∈ w.map (insert X X), pair (imageSupport w.map A) a ∈ w.map F ∧
      Local (extension M g) (rankIn M κ) U Γ X A a := by
  obtain ⟨_,j,r,i⟩ := f.reading w ρ.prepared.basis x s h l
  exact ⟨_,j,r,local_of_read w cnt unb ρ x o s l i⟩

end
end UniversalDet.Foundations.SeedOrder
