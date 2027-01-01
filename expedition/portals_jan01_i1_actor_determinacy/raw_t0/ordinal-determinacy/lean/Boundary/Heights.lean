import Boundary.Obstruction
import Comparison.UnionGame
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Limit.Packing Forcing
variable {K L H : Z}
local notation "C" => CountableIn

structure OmegaOne (D K : Z) : Prop where
  old : K ∈ D
  ord : K.IsOrdinal
  large : K ∉ C D K
  small : ∀ i ∈ K, i ∈ C D K

theorem first_uncountable (m : ModelsZF D) : ∃ K, OmegaOne D K := by
  obtain ⟨κ,k⟩ := next_exists (γ := Ordinal.omega0) m m.omega_mem
  have o := isOrdinal_toZFSet κ
  refine ⟨_,k.mem,o,fun h => k.large (lists_of_count h m),?_⟩
  intro i a
  obtain ⟨b,t,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
  exact count_of_lists m (m.trans _ k.mem a) (o.subset_of_mem a) (k.small b t)

theorem OmegaOne.unique (h : OmegaOne D K) (k : OmegaOne D L) : K = L := by
  rcases h.ord.mem_trichotomous k.ord with a|a|a
  · exact (h.large (mem_sep.mpr ⟨mem_powers.mpr ⟨h.old,fun _ t => t⟩,
      (mem_sep.mp (k.small _ a)).2⟩)).elim
  · exact a
  · exact (k.large (mem_sep.mpr ⟨mem_powers.mpr ⟨k.old,fun _ t => t⟩,
      (mem_sep.mp (h.small _ a)).2⟩)).elim

theorem OmegaOne.next (k : OmegaOne D K) (m : ModelsZF D) (a : i ∈ K) :
    insert i i ∈ K := by
  have t := adjoin_countable m k.old (k.small i a) a
  have o := isOrdinal_succ (k.ord.mem a)
  by_contra no
  exact k.large (subset_count m t k.old ((o.notMem_iff_subset k.ord).mp no) (fun _ z => z))

theorem union_ord (h : ∀ x ∈ X, x.IsOrdinal) : (⋃₀ X).IsOrdinal := by
  apply Listing.ordinal_iff.mp
  intro a ha b hb
  obtain ⟨c,hc,t⟩ := mem_sUnion.mp ha
  exact ⟨mem_sUnion.mpr ⟨_,hc,(h _ hc).mem_trans hb t⟩,
    fun _ k => ((h _ hc).mem t).mem_trans k hb⟩

theorem OmegaOne.bounded (k : OmegaOne D K) (m : ModelsZF D) (dc : DC D)
    (h : s ∈ C D K) : ⋃₀ s ∈ K := by
  have sK := (countable_parts h).2
  have o := union_ord (X := s) (fun _ a => k.ord.mem (sK a))
  have t := union_small m dc k.old (s := s)
    (subset_count m h (countable_parts h).1 (fun _ e => e) (fun _ e => k.small _ (sK e)))
  by_contra no
  exact k.large (subset_count m t k.old ((o.notMem_iff_subset k.ord).mp no) (fun _ e => e))

def height (K s : Z) := ⋃₀ (s ∩ K)

theorem OmegaOne.height_map (k : OmegaOne D K) (m : ModelsZF D) (dc : DC D)
    (h : s ∈ C D X) : height K s ∈ K :=
  k.bounded m dc (trace_small m k.old h)

theorem height_free (m : ModelsZF D) (dc : DC D) (k : OmegaOne D K) (le : K ⊆ X)
    (v : FineMeasure D X V) : ¬ ConstantOn V (height K) := by
  rintro ⟨y,h⟩
  obtain ⟨s,a,rfl⟩ := h.get v.measure
  have t := k.next m (k.height_map m dc a)
  obtain ⟨b,_,e,hb⟩ := (h.and v.measure (AE.of_sep (v.fine _ (le t)))).get v.measure
  have j : height K s ∈ height K b := mem_sUnion.mpr
    ⟨_,mem_inter.mpr ⟨hb,t⟩,mem_insert _ _⟩
  exact mem_irrefl _ (e ▸ j)

theorem high_incompatible (m : ModelsZF D) (dc : DC D) (k : OmegaOne D K) (le : K ⊆ X)
    (u : FineMeasure D X U) (hl : L ∈ D) (ol : L.IsOrdinal)
    (high : bound D (C D X) K ⊆ L) (v : FineMeasure D L V) :
    ¬ Internal D (C D X) (C D L) U V := by
  have a := k.old
  exact fun h => obstruction m u.measure k.old k.ord
    (π := height K) (graph_mem m (dom u.measure) (by unfold height; model))
    (fun _ => k.height_map m dc) (height_free m dc k le u) hl ol high v (diagram_test m h)

theorem point_project (m : ModelsZF D) (hx : X ∈ D)
    (hu : A ∈ quasi D X) (hy : Y ∈ D) (s : X ⊆ Y) :
    (C D Y).sep (fun H => H ∩ X ∈ A) ∈ quasi D Y := by
  obtain ⟨p,W,hw,t,b,K,hk,h⟩ := quasi_iff.mp hu
  have ha := (mem_powers.mp p).1
  have old : (C D Y).sep (fun H => H ∩ X ∈ A) ∈ D := by
    apply Rel.sep m (countable_in m hy)
    model
  apply Prepare.large m hy (mem_powers.mpr ⟨old,sep_subset⟩)
  refine ⟨_,hw,_,hk,?_⟩
  intro B _ _ c H hh r d
  apply mem_sep.mpr
  rw [trace_restrict s]
  have a := h _ (trace_small m hw hh)
    (fun _ z => mem_inter.mpr ⟨r z,(countable_parts hk).2 z⟩) (d.restrict t c)
  rw [trace_restrict b] at a
  exact ⟨trace_small m hy hh,a⟩

theorem projects (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (s : X ⊆ Y) :
    Projects D (C D X) (C D Y) (quasi D X) (quasi D Y) (fun t => t ∩ X) := by
  have u := (quasi_ultra m dc ta hx).measure
  have v := (quasi_ultra m dc ta hy).measure
  have h : Fn D (fun t => t ∩ X) := by model
  have maps := fun (t : Z) (a : t ∈ C D Y) => trace_small m hx a
  refine ⟨graph_mem m (dom v) h,maps,Eq.symm (agree m u
    (push_measure m v (dom u) h (AE.of_all v maps)) ?_)⟩
  intro A a
  exact (push_iff (u.onAlgebra a)).mpr (AE.of_sep (point_project m hx a hy s))

theorem canonical_iff (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (s : X ⊆ Y) :
    Internal D (C D X) (C D Y) (quasi D X) (quasi D Y) ↔
    Disintegrates D (C D X) (C D Y) (quasi D X) (quasi D Y) (fun t => t ∩ X) :=
  disintegration_iff m hx hy s (quasi_ultra m dc ta hx) (quasi_ultra m dc ta hy)


end
end UniversalDet.Boundary

