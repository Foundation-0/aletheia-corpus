import Foundations.OrderScore

/-! Small families and their countable members can all be
addressed simultaneously. -/
namespace UniversalDet.Foundations.OrderTest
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

theorem small_power (m : ModelsZF M) (k : ModelsZF (rankIn M κ)) (hx : X ∈ M)
    (s : SmallSet M (rankIn M κ) X) : SmallSet M (rankIn M κ) (ambient M X) := by
  obtain ⟨I,i,e,h,u,o⟩ := s
  have v := k.power _ i
  rw [Simulation.power_eq i] at v
  have t := m.power _ hx
  let F := filterPairs (prod (ambient M I) (ambient M X)) (RangeTest X e)
  have f : F ∈ M := by
    let r := fun j : Fin 2 => some (some (some j))
    apply Tower.table_mem m (m.product (low v) t) ![X,e] (by intro j; fin_cases j; exact hx; exact h)
      _ (fun _ w => RangeTest (w (r 0)) (w (r 1)) (w (some none)) (w none))
    · unfold RangeTest
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  refine small_list m k t v ⟨_,f,?_,?_⟩
  · intro a b c l r
    obtain ⟨p,w⟩ := pair_filterPairs.mp l
    obtain ⟨q,z⟩ := pair_filterPairs.mp r
    have lb := mem_powerset.mp (mem_inter.mp (pair_mem_prod.mp p).2).1
    have lc := mem_powerset.mp (mem_inter.mp (pair_mem_prod.mp q).2).1
    ext x
    exact ⟨fun g => (z _ (lb g)).mpr ((w _ (lb g)).mp g),
      fun g => (w _ (lc g)).mpr ((z _ (lc g)).mp g)⟩
  intro A l
  let B := I.sep fun j => ∃ x ∈ A, pair j x ∈ e
  have b : B ∈ M := by
    have c : Expressible (fun _ (w : Option (Fin 2) → Z) =>
        ∃ x ∈ w (some 0), pair (w none) x ∈ w (some 1)) := by firstOrder
    exact c.sep m (low i) ![A,e] (by intro j; fin_cases j; exact (mem_inter.mp l).2; exact h)
  have j : B ∈ ambient M I := mem_inter.mpr ⟨mem_powerset.mpr (by unfold B; exact sep_subset),b⟩
  refine ⟨_,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,l⟩,?_⟩⟩
  intro x g
  constructor
  · intro q
    obtain ⟨_,a,r⟩ := o _ g
    exact ⟨_,mem_sep.mpr ⟨a,_,q,r⟩,r⟩
  rintro ⟨_,a,r⟩
  obtain ⟨_,y,z⟩ := (mem_sep.mp a).2
  exact isFunc_unique u z r ▸ y

theorem small_values (m : ModelsZF M) (k : ModelsZF (rankIn M κ))
    (hx : X ∈ M) (hy : Y ∈ M) (hf : F ∈ M) (u : UniqueValues F)
    (s : SmallSet M (rankIn M κ) X) : SmallSet M (rankIn M κ) (values X Y F) := by
  obtain ⟨I,i,e,h,a,b⟩ := s
  have v := values_mem m hx hy hf
  have l : Limit.Packing.Lists M I X := ⟨_,h,isFunc_unique a,b⟩
  exact small_list m k v i (l.chain ⟨_,hf,u,fun _ g => (mem_sep.mp g).2⟩ m (low i) hx v)

end
end UniversalDet.Foundations.OrderTest
