import Cutoffs.Order

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

/-- The product input need not determine a value on invalid codes. -/
theorem by_pairs (m : ModelsZF D) (hi : I ∈ D) (hj : J ∈ D) (hy : Y ∈ D)
    {f : Z → Z → Z} (h : Tm D (fun v : Option Unit → Z => f (v (some ())) (v none)))
    (c : ∀ y ∈ Y, ∃ i ∈ I, ∃ j ∈ J, f i j = y) : Lists D (prod I J) Y := by
  let F := graphOn I (fun i => graphOn J (f i))
  have hf : F ∈ D := graph_mem m hi (Tm.graphOn' m (Tm.const hj) h)
  let read (p : Z) := ⋃₀ Y.sep fun y =>
    ∃ i ∈ I, ∃ j ∈ J, p = pair i j ∧ y = ev (ev F i) j
  apply lists_fn m (m.product hi hj) (f := read) (by unfold read; model)
  intro y a
  obtain ⟨i,b,j,k,rfl⟩ := c _ a
  refine ⟨_,pair_mem_prod.mpr ⟨b,k⟩,singleton_union a ?_⟩
  intro z _
  constructor
  · rintro ⟨l,_,r,_,e,d⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    unfold F at d
    rwa [ev_graph b,ev_graph k] at d
  rintro rfl
  exact ⟨_,b,_,k,rfl,by unfold F; rw [ev_graph b,ev_graph k]⟩

theorem bounded_row (m : ModelsZF D) (hl : L ∈ D) (o : L.IsOrdinal)
    (ha : A ∈ D) (s : A ⊆ L) (ok : K.IsOrdinal)
    (no : ¬ ∃ x ∈ A, At D L A K x) :
    (∃ B, OrderType D A B ∧ B ⊆ K) ∧ ∀ x ∈ A, ∃ i ∈ K, At D L A i x := by
  obtain ⟨B,t,e,h⟩ := enumeration m hl o ha s
  have l := (ok.notMem_iff_subset t.2.1).mp (fun k => no ((e _).mp k))
  refine ⟨⟨B,t,l⟩,fun x a => ?_⟩
  obtain ⟨i,b,c⟩ := h _ a
  exact ⟨_,l b,c⟩

theorem read_rows (m : ModelsZF D) (hl : L ∈ D) (o : L.IsOrdinal) (hi : I ∈ D)
    (hk : K ∈ D) {f : Z → Z} (hf : Fn D f)
    (c : ∀ y ∈ L, ∃ i ∈ I, f i ⊆ L ∧ ∃ j ∈ K, At D L (f i) j y) :
    Lists D (prod I K) L := by
  have hg : pickGraph D L ∈ D := (pick m hl o (A := L) (fun _ h => h)).member
  let r (i j : Z) := ⋃₀ (L.sep fun y => At D L (f i) j y)
  apply by_pairs m hi hk hl (f := r)
  · unfold r At Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  intro y a
  obtain ⟨i,b,s,j,d,t⟩ := c _ a
  refine ⟨_,b,_,d,singleton_union a ?_⟩
  exact fun z _ => ⟨fun u => Listing.value_unique (pick m hl o s) u t,by rintro rfl; exact t⟩

end
end UniversalDet.Cutoffs
