import Foundations.PartialsWalk
import Foundations.ClubMasters

/-! The union of the walk is itself a condition and is a total
master for the sampled dense sets. -/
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

theorem Prepared.master (r : Prepared M κ g a β) (w : Founded M κ g)
    (cnt : (M : Set Z).Countable) (ha : a ∈ CountableIn (extension M g) U)
    (h : H ∈ body M κ g) (x : H ∈ a) :
    ∃ J ∈ body M κ g, LevyGeneric M β J ∧ H ⊆ J ∧
      ∀ Y ∈ a, Y ∈ requests M κ g → ∃ G ∈ a, G ∈ body M κ g ∧ G ∈ Y ∧ G ⊆ J := by
  let V := extension M g
  let P := body M κ g
  let E := a ∩ requests M κ g
  let D := needs M β
  let B := cone P a H
  have m := w.model.1
  have sk := w.card
  have v := w.forcing.zfc w.gen w.model.2
  have b := base w
  have p := b.order.conditions
  have t := trace_count v.1 ha (openSets_in v.1 p b.order.order)
  have e : E ∈ CountableIn V E := count_subset v.1 t (countable_parts t).1
    (fun _ y => y) (fun _ y => y)
  have y := small_levy m sk r.small
  have u : D ∈ rankIn M κ := rankIn_iff.mpr
    ⟨openSets_in m (Preserve.low y) (reverse_order m (Preserve.low y)).order,
      Persist.rank_dense _ _ (sk.2.1.limit m sk.1.le) (rankIn_iff.mp y).2⟩
  have d : D ∈ CountableIn V D := count_of_lists v.1
    (w.forcing.ground w.gen (Preserve.low u)) (fun _ y => y) (Subtower.count_below w u)
  have hb := cone_mem v.1 (countable_parts ha).1 p h
  have z : H ∈ B := mem_sep.mpr ⟨mem_inter.mpr ⟨x,h⟩,fun _ y => y⟩
  obtain ⟨f,hf,l,q⟩ := walk_both v hb ⟨_,z⟩ e d
    ⟨_,Persist.dense_self (revBase m (Preserve.low y))⟩ (fun _ i Y _ => r.step w cnt i Y)
  let F := values omegaZ B (playZ f)
  have j (i) : (f i).val ∈ F :=
    mem_sep.mpr ⟨(f i).property,_,natZ_in_omega i,(at_nat f i).mpr rfl⟩
  have at_index {G} (hG : G ∈ F) : ∃ i, G = (f i).val := by
    obtain ⟨i,hi,t⟩ := (mem_sep.mp hG).2
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨n,((at_nat f n).mp t).symm⟩
  have i := Limit.Packing.low m sk.2.1.1 r.small
  have g' : LevyGeneric M β (⋃₀ F) := by
    apply collected m i
    · intro G hG
      obtain ⟨a,b⟩ := mem_inter.mp (mem_sep.mp (mem_sep.mp hG).1).1
      obtain ⟨α,l,t⟩ := r.short _ a b
      exact ⟨_,l.le,t⟩
    · intro G hG K hK
      obtain ⟨i,rfl⟩ := at_index hG
      obtain ⟨n,rfl⟩ := at_index hK
      exact ⟨_,j (max i n),chain_mono l (le_max_left _ _),chain_mono l (le_max_right _ _)⟩
    intro Y hY
    obtain ⟨n,a⟩ := q _ (mem_union.mpr (.inr hY))
    exact ⟨_,j n,a.2 hY⟩
  have o := inside.mpr ⟨v.1.union _ (values_mem v.1 v.1.omega_mem hb hf),_,r.small,g'⟩
  refine ⟨_,o,g',fun _ y => mem_sUnion.mpr ⟨_,j 0,(mem_sep.mp (f 0).property).2 y⟩,?_⟩
  intro Y ya yy
  have t : Y ∈ E := mem_inter.mpr ⟨ya,yy⟩
  obtain ⟨n,a⟩ := q _ (mem_union.mpr (.inl t))
  obtain ⟨u,c⟩ := mem_inter.mp (mem_sep.mp (f n).property).1
  exact ⟨_,u,c,a.1 t,fun _ y => mem_sUnion.mpr ⟨_,j n,y⟩⟩

end
end UniversalDet.Foundations.Partials
