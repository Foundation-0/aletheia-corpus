import Foundations.BlendRead

/-! Smallness uses a surjection from some member of the low rank.
In particular, the set being enumerated may be empty. -/
namespace UniversalDet.Foundations.Blend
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

theorem small_list (m : ModelsZF M) (k : ModelsZF (rankIn M κ)) (hx : X ∈ M)
    (hi : I ∈ rankIn M κ) (e : Limit.Packing.Lists M I X) : SmallSet M (rankIn M κ) X := by
  by_cases n : X.Nonempty
  · obtain ⟨_,h,u,c⟩ := e
    exact ⟨_,hi,UniversalDet.Columns.total m (low hi) hx n h u c⟩
  exact ⟨_,k.empty,_,m.empty,⟨fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩,fun _ h => (n ⟨_,h⟩).elim⟩

theorem small_count (m : ModelsZF M) (k : ModelsZF (rankIn M κ)) (h : X ∈ CountableIn M U) :
    SmallSet M (rankIn M κ) X :=
  small_list m k (countable_parts h).1 k.omega_mem (lists_of_count m h)

theorem small_sub (m : ModelsZF M) (k : ModelsZF (rankIn M κ)) (hx : X ∈ M)
    (s : X ⊆ Y) (t : SmallSet M (rankIn M κ) Y) : SmallSet M (rankIn M κ) X := by
  obtain ⟨_,i,_,f,l,p⟩ := t
  exact small_list m k hx i ⟨_,f,isFunc_unique l,fun _ h => p _ (s h)⟩

theorem small_prod (m : ModelsZF M) (k : ModelsZF (rankIn M κ))
    (hx : X ∈ M) (hy : Y ∈ M) (s : SmallSet M (rankIn M κ) X)
    (t : SmallSet M (rankIn M κ) Y) : SmallSet M (rankIn M κ) (prod X Y) := by
  obtain ⟨A,a,f,hf,l,p⟩ := s
  obtain ⟨B,b,g,hg,r,q⟩ := t
  let F := filterPairs (prod (prod A B) (prod X Y)) fun u v =>
    ∃ i ∈ A, ∃ j ∈ B, ∃ x ∈ X, ∃ y ∈ Y, u = pair i j ∧ v = pair x y ∧
      pair i x ∈ f ∧ pair j y ∈ g
  have h : F ∈ M := by
    let d := fun i : Fin 6 => some (some (some i))
    apply Tower.table_mem m (m.product (m.product (low a) (low b)) (m.product hx hy)) ![A,B,X,Y,f,g]
      (by intro i; fin_cases i; exact low a; exact low b; exact hx; exact hy; exact hf; exact hg) _
      (fun _ v => ∃ i ∈ v (d 0), ∃ j ∈ v (d 1), ∃ x ∈ v (d 2), ∃ y ∈ v (d 3),
        v (some none) = pair i j ∧ v none = pair x y ∧ pair i x ∈ v (d 4) ∧ pair j y ∈ v (d 5))
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  refine small_list m k (m.product hx hy) (k.product a b) ⟨_,h,?_,?_⟩
  · intro i u v d e
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,x,y⟩ := pair_filterPairs.mp d
    obtain ⟨_,_,_,_,_,_,_,_,_,w,rfl,x',y'⟩ := pair_filterPairs.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp w
    exact pair_inj.mpr ⟨isFunc_unique l x x',isFunc_unique r y y'⟩
  intro z hz
  obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp hz
  obtain ⟨_,d,u⟩ := p _ i
  obtain ⟨_,e,v⟩ := q _ j
  have w := pair_mem_prod.mpr ⟨d,e⟩
  exact ⟨_,w,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w,hz⟩,_,d,_,e,_,i,_,j,rfl,rfl,u,v⟩⟩

end
end UniversalDet.Foundations.Blend
