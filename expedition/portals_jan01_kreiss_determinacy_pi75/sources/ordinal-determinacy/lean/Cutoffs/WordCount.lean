import Cutoffs.Cutoff

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

local notation "C" => CountableIn

theorem hit_image (m : ModelsZF D) (hx : X ∈ D) (u : FineMeasure D X U)
    (hy : Y ∈ D) (h : ImageOf D X Y) : Intrinsic.R D (C D X) U Y := by
  obtain ⟨F,hf,f⟩ := image_onto.mp h
  exact (Intrinsic.R.self m hx u).image m u.measure hx hy hf f

theorem image_section (m : ModelsZF D) (hx : X ∈ D) (u : FineMeasure D X U)
    (w : Intrinsic.Witness D (C D X) U L F) (ha : A ∈ D) (sub : A ⊆ L)
    (hg : G ∈ D) (g : Onto X A G) :
    AE U fun s => ev F s ∩ A = im s (ev G) := by
  have q := (Intrinsic.identity m hx u).image m u.measure hx ha hg g
  apply ((w.subset m u.measure ha sub).unique q m u.measure).mono u.measure
  intro s a t
  simpa only [ev_graph a,id] using t

theorem no_cutoff (m : ModelsZF D) (hx : X ∈ D) (u : FineMeasure D X U)
    (h : Two X) (c : ImageOf D X (sequences D X)) (k : Cutoff D X K) :
    ¬ Intrinsic.R D (C D X) U K := by
  rintro ⟨F,w⟩
  obtain ⟨L,l⟩ := first_uncountable m
  have r := ImageOf.comp m hx c (position_codes m hx h l)
  apply k.2.2.2.1
  apply ImageOf.comp m hx r
  refine (positions m u.measure k.1 k.2.1 l w ?_).2 k.2.2.1
  intro A a
  have b := m.trans _ k.1 a
  have s := k.2.1.subset_of_mem a
  by_cases ne : A.Nonempty
  · obtain ⟨G,hg,g⟩ := image_onto.mp (k.2.2.2.2 A a ne)
    apply (image_section m hx u w b s hg g).mono u.measure
    intro t ht e
    rw [e]
    have z := im_count m ht (f := ev G) (by model)
    exact subset_count m z (countable_parts z).1 (fun _ a => a)
      (fun _ p => by obtain ⟨_,d,rfl⟩ := im_iff.mp p; exact s (value g.1 ((countable_parts ht).2 d)))
  apply AE.of_all u.measure
  intro i _
  have q : ev F i ∩ A = ∅ := by
    ext z
    exact iff_of_false (fun e => ne ⟨_,(mem_inter.mp e).2⟩) (notMem_empty _)
  rw [q]
  exact empty_small m

theorem wordcount (m : ModelsZF D) (hx : X ∈ D) (u : FineMeasure D X U)
    (h : Two X) (c : ImageOf D X (sequences D X)) (k : Cutoff D X K)
    (hl : L ∈ D) (o : L.IsOrdinal) (ne : L.Nonempty) :
    Intrinsic.R D (C D X) U L ↔ L ∈ K := by
  refine ⟨fun r => ?_,fun a => hit_image m hx u hl ((k.image m hx o ne).mpr a)⟩
  by_contra n
  exact no_cutoff m hx u h c k
    (r.subset m u.measure k.1 ((o.notMem_iff_subset k.2.1).mp n))

end
end UniversalDet.Cutoffs
