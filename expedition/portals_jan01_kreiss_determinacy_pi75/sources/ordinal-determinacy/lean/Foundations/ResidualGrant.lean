import Foundations.ResidualRealize

/-! The master conclusion for a fixed ground family can be expressed
in a collapse extension using only ground parameters and the filter. -/
namespace UniversalDet.Foundations.Residual
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

def Grant (M : Z) (κ : Ord) (H t S E : Z) :=
  ∃ q ∈ Double.quotient M κ H, relates (relation M κ H) q t ∧
    ∀ D ∈ E, ∃ r ∈ S, r ∈ D ∧ relates (relation M κ H) q r

def Asserts (V H P R T t S E : Z) :=
  ∃ C ∈ V, (∀ r ∈ C, r ∈ P) ∧ (∀ r ∈ P, r ∈ C ↔ Double.Admits P R T H r) ∧
    ∃ q ∈ C, t ∈ C ∧ BelowStar C R q t ∧
      ∀ D ∈ E, ∃ r ∈ S, r ∈ D ∧ r ∈ C ∧ BelowStar C R q r

theorem star (a : q ∈ C) (b : t ∈ C) :
    BelowStar C R q t ↔ relates (sepOrder C (Successor.induced R C)) q t := by
  rw [sepOrder_iff,and_iff_right (And.intro a b)]
  constructor
  · intro k r i l
    obtain ⟨_,u,v,w⟩ := k _ i (Successor.imposed.mp l).1
    exact ⟨_,u,Successor.imposed.mpr ⟨v,u,i⟩,Successor.imposed.mpr ⟨w,u,b⟩⟩
  intro k r i l
  obtain ⟨_,u,v,w⟩ := k _ i (Successor.imposed.mpr ⟨l,i,a⟩)
  exact ⟨_,u,(Successor.imposed.mp v).1,(Successor.imposed.mp w).1⟩

theorem asserts (d : Ground M κ) (h : LevyGeneric M κ H) :
    Asserts (extension M H) H (nodes M κ) (steps M κ) (Double.table M κ) t S E ↔
      Grant M κ H t S E := by
  have b := d.residual_base h
  constructor
  · rintro ⟨C,_,u,v,q,a,j,k,l⟩
    have e : C = Double.quotient M κ H := by
      ext r
      exact ⟨fun x => mem_sep.mpr ⟨u _ x,(v _ (u _ x)).mp x⟩,
        fun x => (v _ (quotient_sub x)).mpr (mem_sep.mp x).2⟩
    subst C
    refine ⟨_,a,(star a j).mp k,?_⟩
    intro D hd
    obtain ⟨_,x,y,z,w⟩ := l _ hd
    exact ⟨_,x,y,(star a z).mp w⟩
  rintro ⟨q,a,k,l⟩
  have j := b.right k
  refine ⟨_,b.order.conditions,fun _ x => quotient_sub x,fun _ x =>
    mem_sep.trans (and_iff_right x),_,a,j,(star a j).mpr k,?_⟩
  intro D hd
  obtain ⟨_,x,y,z⟩ := l _ hd
  exact ⟨_,x,y,b.right z,(star a (b.right z)).mpr z⟩

theorem force_failure (d : Ground M κ) (h : LevyGeneric M κ H) (ht : t ∈ nodes M κ)
    (hs : S ∈ M) (he : E ∈ M) (fail : ¬ Grant M κ H t S E) :
    ∃ x ∈ H, ∀ G, LevyGeneric M κ G → x ∈ G → ¬ Grant M κ G t S E := by
  let B := fun (V H _ : Z) (v : Fin 6 → Z) => ¬ Asserts V H (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  have c : Expressible (fun W (v : Option (Option (Fin 6)) → Z) =>
      B W (v none) (v (some none)) (fun j => v (some (some j)))) := by
    unfold B Asserts Double.Admits BelowStar relates
    firstOrder
  have hv : InModel M ![nodes M κ,steps M κ,Double.table M κ,t,S,E] := by
    intro j; fin_cases j
    exact d.nodes_mem
    exact d.steps_mem
    exact d.table_mem
    exact d.base.point ht
    exact hs
    exact he
  have k := filterName_mem d.model.1 d.collapse.order.conditions
  obtain ⟨x,hx,a⟩ := Persist.pair_truth (F := B) d.collapse (Collapse.top κ) h c k k hv (by
    rw [val_filterName (fun _ l => h.cond _ l : H ⊆ levy κ)]
    exact fun e => fail ((asserts d h).mp e))
  refine ⟨_,hx,?_⟩
  intro G g i l
  have y := a _ g i
  rw [val_filterName (fun _ u => g.cond _ u : G ⊆ levy κ)] at y
  exact y ((asserts d g).mpr l)

end
end UniversalDet.Foundations.Residual
