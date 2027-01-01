import Foundations.PartialsUnion

/-! A club of samples closed downwards on every countable member
which is itself a subset of the ambient set. -/
namespace UniversalDet.Foundations.Partials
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

theorem closed_down (v : ModelsZFC V) (hu : U ∈ V) :
    HoldsClub V U (fun a => ∀ x ∈ a, x ∈ CountableIn V U → x ⊆ a) := by
  let F := filterPairs (prod (prod U U) U) fun p x => p = pair x x
  have h : F ∈ V := by
    apply table_mem v.1 (v.1.product (v.1.product hu hu) hu) ![U]
      (by intro i; fin_cases i; exact hu) _ (fun _ r => r (some none) = pair (r none) (r none))
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  have u : UniqueValues F := fun {_ _ _} l r =>
    (pair_inj.mp ((pair_filterPairs.mp l).2.symm.trans (pair_filterPairs.mp r).2)).1
  have c := family_club v hu (Fixed.empty_count v.1) h u
  refine ⟨_,c,?_⟩
  intro a ha x hx k
  have y := (countable_parts (c.domain ha)).2 hx
  have i := (countable_parts k).1
  exact (mem_sep.mp ha).2.2.2 _ hx _ hx _ (v.1.ordered i i) rfl _ k
    (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨y,y⟩,y⟩,rfl⟩)

def Bounded (M : Z) (κ : Ord) (a : Z) :=
  ∀ x ∈ a, x ∈ rankIn M κ → x ⊆ a

theorem down (w : Founded M κ g) (hu : U ∈ extension M g) (s : rankIn M κ ⊆ U) :
    HoldsClub (extension M g) U (Bounded M κ) := by
  have v := w.forcing.zfc w.gen w.model.2
  apply (closed_down v hu).mono
  intro a _ d x hx t
  exact d _ hx (count_of_lists v.1 (w.forcing.ground w.gen (Preserve.low t))
    (fun _ y => s ((Magidor.cut w.model.1 w.card).trans _ t y)) (Subtower.count_below w t))

theorem points (v : ModelsZFC V) (hu : U ∈ V) (hk : κ.toZFSet ∈ V)
    (s : κ.toZFSet ⊆ U) (lim : IsSuccLimit κ) :
    HoldsClub V U (fun a => ∀ x ∈ a, x ∈ κ.toZFSet → ∃ y ∈ a, y ∈ κ.toZFSet ∧ x ∈ y) := by
  let T : Rule3 (Fin 1) := fun _ v x _ z => x ∈ v 0 → z ∈ v 0 ∧ x ∈ z
  have c : Described3 T := by intro β v x y z; unfold T; firstOrder
  have t := answer_club v hu c (show InModel V (fun _ : Fin 1 => κ.toZFSet) from fun _ => hk)
    (by
      intro x hx y _
      by_cases l : x ∈ κ.toZFSet
      · obtain ⟨α,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
        have j := Ordinal.toZFSet_mem_toZFSet_iff.mpr (lim.succ_lt h)
        exact ⟨_,s j,fun _ => ⟨j,Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ _)⟩⟩
      exact ⟨_,hx,fun a => (l a).elim⟩)
  apply t.mono
  intro a _ r x hx l
  obtain ⟨y,hy,q⟩ := r _ hx _ hx
  exact ⟨_,hy,q l⟩

end
end UniversalDet.Foundations.Partials
