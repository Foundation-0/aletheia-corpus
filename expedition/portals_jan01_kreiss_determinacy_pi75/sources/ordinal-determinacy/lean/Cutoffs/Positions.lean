import Cutoffs.Read
import Intrinsic.Basic

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

open Intrinsic

theorem positions (m : ModelsZF D) (u : IsMeasure D I U) (hl : L ∈ D) (o : L.IsOrdinal)
    (k : OmegaOne D K) (w : Intrinsic.Witness D I U L F)
    (small : ∀ x ∈ L, AE U fun i => ev F i ∩ x ∈ CountableIn D L) :
    (AE U fun i => ∃ B, OrderType D (ev F i) B ∧ B ⊆ K) ∧
      (L.Nonempty → ImageOf D (prod I K) L) := by
  let test (i : Z) := (ev F i).sep (At D L (ev F i) K)
  have hg : pickGraph D L ∈ D := (pick m hl o (A := L) (fun _ h => h)).member
  have hf := w.internal
  have hk := k.old
  have ht : Fn D test := by
    unfold test At Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  have r (i : Z) (a : i ∈ I) := mem_powers.mp (value w.fn a)
  have no : ¬ AE U (fun i => ∃ x ∈ ev F i, At D L (ev F i) K x) := by
    intro large
    have map (i : Z) (a : i ∈ I) : test i ∈ powers D L :=
      mem_powers.mpr ⟨ht.val (m.trans _ (dom u) a),fun _ t => (r i a).2 (mem_sep.mp t).1⟩
    obtain ⟨x,a,e⟩ := w.hit _ (graph_mem m (dom u) ht) (graph_fn map)
      (fun i b => by rw [ev_graph b]; exact sep_subset)
      (large.mono u fun i b ⟨y,c,d⟩ => by rw [ev_graph b]; exact ⟨y,mem_sep.mpr ⟨c,d⟩⟩)
    obtain ⟨i,b,c,d⟩ := (e.and u (small _ a)).get u
    rw [ev_graph b] at c
    have t := previous m hl o (r _ b).2 (mem_sep.mp c).2
    exact k.large (count_of_lists m hk (fun _ l => l)
      ((lists_of_count d m).chain (t.lists m hk (countable_parts d).1) m
        m.omega_mem (countable_parts d).1 hk))
  have p : Pred D (fun i => ∃ x ∈ ev F i, At D L (ev F i) K x) := by
    unfold At Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  have good := AE.other no m u p
  refine ⟨good.mono u fun i a d => (bounded_row m hl o (r _ a).1 (r _ a).2 k.ord d).1,?_⟩
  intro ne
  apply total m (m.product (dom u) hk) hl ne
  apply read_rows m hl o (dom u) hk (f := ev F) (by model)
  intro y a
  obtain ⟨i,b,c,d⟩ := ((w.cover _ a).and u good).get u
  exact ⟨_,b,(r _ b).2,(bounded_row m hl o (r _ b).1 (r _ b).2 k.ord d).2 y c⟩

end
end UniversalDet.Cutoffs
