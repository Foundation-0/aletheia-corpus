import Cutoffs.Positions
import Intrinsic.Calculus

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

open Intrinsic

def preSection (A E s : Z) := A.sep fun x => ev E x ∈ s

theorem initialhit (m : ModelsZF D) (hb : B ∈ D) (v : FineMeasure D B U)
    (ha : A ∈ D) (s : A ⊆ L) (w : Intrinsic.Witness D (CountableIn D B) U L F)
    {E : Z} (he : E ∈ D) (e : Injects A B E) :
    AE U fun i => ev F i ∩ A = preSection A E i := by
  let T := im A (ev E)
  have ht : T ∈ D := im_mem m ha (by model)
  have t : T ⊆ B := by
    intro y a
    obtain ⟨x,k,rfl⟩ := im_iff.mp a
    exact e.1 _ k
  let g (y : Z) := ⋃₀ (A.sep fun x => ev E x = y)
  have hg : Fn D g := by unfold g; model
  have eq (x : Z) (a : x ∈ A) : g (ev E x) = x :=
    singleton_union a fun z b => ⟨e.2 z b x a,by rintro rfl; rfl⟩
  have fn : Onto T A (graphOn T g) := by
    refine ⟨graph_fn ?_,?_⟩
    · intro y b
      obtain ⟨x,a,rfl⟩ := im_iff.mp b
      rwa [eq x a]
    intro x a
    have r : ev E x ∈ T := im_iff.mpr ⟨_,a,rfl⟩
    exact ⟨_,r,pair_graphOn.mpr ⟨r,(eq x a).symm⟩⟩
  have q := ((Intrinsic.identity m hb v).subset m v.measure ht t).image m v.measure ht ha
    (graph_mem m ht hg) fn
  apply ((w.subset m v.measure ha s).unique q m v.measure).mono v.measure
  intro i a h
  simp only [ev_graph a,id] at h
  rw [h]
  ext x
  rw [im_iff,preSection,mem_sep]
  constructor
  · rintro ⟨y,b,rfl⟩
    obtain ⟨c,d⟩ := mem_inter.mp b
    rw [ev_graph d]
    obtain ⟨z,k,rfl⟩ := im_iff.mp d
    rw [eq _ k]
    exact ⟨k,c⟩
  rintro ⟨k,d⟩
  have r : ev E x ∈ T := im_iff.mpr ⟨_,k,rfl⟩
  exact ⟨_,mem_inter.mpr ⟨d,r⟩,(ev_graph r).trans (eq _ k)⟩

theorem next_positions (m : ModelsZF D) (hb : β.toZFSet ∈ D)
    (n : Next D β ν) (v : FineMeasure D β.toZFSet U)
    (k : OmegaOne D K) (h : Intrinsic.R D (CountableIn D β.toZFSet) U ν.toZFSet) :
    ImageOf D (prod (CountableIn D β.toZFSet) K) ν.toZFSet := by
  obtain ⟨F,w⟩ := h
  have o := isOrdinal_toZFSet ν
  refine (positions m v.measure n.mem o k w ?_).2
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (n.above m hb)⟩
  intro x a
  obtain ⟨η,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
  have hx := m.trans _ n.mem a
  obtain ⟨E,he,e⟩ := invert m hb (isOrdinal_toZFSet _) hx (n.small _ b)
  apply (initialhit m hb v hx (o.subset_of_mem a) w he e).mono v.measure
  intro i c d
  have hi := (countable_parts c).1
  have old : ev F i ∩ η.toZFSet ∈ D := d.symm ▸ Rel.sep m hx (by model)
  have emb : Emb D (ev F i ∩ η.toZFSet) i := by
    refine ⟨E,he,fun y r => (mem_sep.mp (show y ∈ preSection η.toZFSet E i from d ▸ r)).2,fun _ r _ t =>
      e.2 _ (mem_inter.mp r).2 _ (mem_inter.mp t).2⟩
  exact count_of_lists m old (fun _ t => (w.parts c).2 (mem_inter.mp t).1)
    ((lists_of_count c m).chain (emb.lists m old hi) m m.omega_mem hi old)

end
end UniversalDet.Cutoffs
