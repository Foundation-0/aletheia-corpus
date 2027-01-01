import Foundations.SeedOrderTruth

/-! Choose one support producing exactly the desired ordinal. The graph
on this support has generic-independent values on every ground subset. -/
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

def ConstantOn (M : Z) (κ : Ord) (X F A a : Z) :=
  ∀ {g}, ∀ w : Founded M κ g, a ∈ w.map (insert X X) ∧
    pair (imageSupport w.map A) a ∈ w.map F

theorem Graph.constant (w : Founded M κ g) (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M) (o : X.IsOrdinal) (s : Support M κ U Γ S)
    (f : Graph M κ U Γ X S F) (h : A ∈ M) (l : A ⊆ S)
    (i : Local (extension M g) (rankIn M κ) U Γ X A a) : ConstantOn M κ X F A a := by
  intro G v
  obtain ⟨_,j,r,y⟩ := f.local_value v cnt unb ρ x o s h l
  rw [independent w v cnt unb ρ.prepared.basis x o h i y]
  exact ⟨j,r⟩

theorem Graph.subset_value (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M) (o : X.IsOrdinal) (s : Support M κ U Γ S)
    (f : Graph M κ U Γ X S F) (h : A ∈ M) (l : A ⊆ S) (w : Founded M κ g) :
    ∃ η : Ord, ConstantOn M κ X F A η.toZFSet := by
  obtain ⟨a,_,_,i⟩ := f.local_value w cnt unb ρ x o s h l
  have b := ρ.prepared.basis
  have t := w.forcing.ground w.gen
  have e := (local_old (w.forcing.zf w.gen) (t (w.model.1.rank_mem w.card.2.1.1))
    (t b.levels.member) (t (countable_parts b.count).1) (t x) o i).1
  refine ⟨a.rank,?_⟩
  rw [e.toZFSet_rank_eq]
  exact f.constant w cnt unb ρ x o s h l i

theorem canonical_graph (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (ρ : Rich M κ U Γ J L) (x : X ∈ M) (o : X.IsOrdinal) (l : X ⊆ U)
    (w : Founded M κ g) :
    ∃ S F, Support M κ U Γ S ∧ Graph M κ U Γ X S F ∧ ConstantOn M κ X F S X ∧
      ∀ A ∈ M, A ⊆ S → ∃ η : Ord, ConstantOn M κ X F A η.toZFSet := by
  have b := ρ.prepared.basis
  obtain ⟨S,i,e⟩ := realize w cnt unb ρ.site x o l
  have s := support_of_point w b i
  obtain ⟨F,f⟩ := graph b cnt (w.model.1.rank_mem w.card.2.1.1) x o s
  refine ⟨_,_,s,f,?_,fun _ h k => f.subset_value cnt unb ρ x o s h k w⟩
  have d : (w.target : Set Z).Countable := (extension_countable cnt g).mono (fun _ k => w.internal k)
  have r := (reads_iff (A := imageSupport w.map S) (a := X) (ρ.site.base w) d (w.elem.maps x)).mpr
    ⟨_,⟨i.cond,fun _ z => z,fun _ _ y => y⟩,e.symm⟩
  intro G v
  exact f.constant w cnt unb ρ x o s s.member (fun _ v => v)
    (local_of_read w cnt unb ρ x o s (fun _ v => v) r) v

end
end UniversalDet.Foundations.SeedOrder
