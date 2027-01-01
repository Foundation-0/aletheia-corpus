import Cutoffs.Codes

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

/-- First positive ordinal missed by the internal surjections from X. -/
def Cutoff (D X K : Z) :=
  K ∈ D ∧ K.IsOrdinal ∧ K.Nonempty ∧ ¬ ImageOf D X K ∧
    ∀ i ∈ K, i.Nonempty → ImageOf D X i

theorem cutoff_exists (m : ModelsZF D) (hx : X ∈ D) : ∃! K, Cutoff D X K := by
  obtain ⟨b,hb,k⟩ := larger m hx
  have ne : b.toZFSet.Nonempty := by
    by_contra bad
    exact k ⟨∅,m.empty,fun _ _ _ h => (notMem_empty _ h).elim,fun x a => (bad ⟨x,a⟩).elim⟩
  obtain ⟨K,⟨hk,ok,e,no⟩,least⟩ := ZFSet.mem_wf.has_min
    {a : Z | a ∈ D ∧ a.IsOrdinal ∧ a.Nonempty ∧ ¬ ImageOf D X a}
    ⟨_,hb,isOrdinal_toZFSet _,ne,fun h => k h.lists⟩
  have q : ∀ i ∈ K, i.Nonempty → ImageOf D X i :=
    fun i a n => Classical.byContradiction fun bad => least i ⟨m.trans _ hk a,ok.mem a,n,bad⟩ a
  refine ⟨_,⟨hk,ok,e,no,q⟩,?_⟩
  rintro L ⟨_,ol,n,w,v⟩
  rcases ol.mem_trichotomous ok with a|a|a
  · exact (w (q _ a n)).elim
  · exact a
  · exact (no (v _ a e)).elim

theorem cutoff_ord (m : ModelsZF D) (hx : X ∈ D) : ∃! δ : Ord, Cutoff D X δ.toZFSet := by
  obtain ⟨K,k,u⟩ := cutoff_exists m hx
  exact ⟨K.rank,by change Cutoff D X K.rank.toZFSet; rwa [k.2.1.toZFSet_rank_eq],fun _ h =>
    Ordinal.toZFSet_injective ((u _ h).trans k.2.1.toZFSet_rank_eq.symm)⟩

theorem Cutoff.image (k : Cutoff D X K) (m : ModelsZF D) (hx : X ∈ D)
    (o : L.IsOrdinal) (ne : L.Nonempty) : ImageOf D X L ↔ L ∈ K := by
  refine ⟨fun h => ?_,fun l => k.2.2.2.2 _ l ne⟩
  by_contra t
  exact k.2.2.2.1 (total m hx k.1 k.2.2.1
    (h.lists.adjust (fun _ a => a) ((o.notMem_iff_subset k.2.1).mp t)))

theorem Cutoff.initial (k : Cutoff D X δ.toZFSet) (m : ModelsZF D) (hx : X ∈ D) :
    CardinalIn D δ := by
  refine ⟨k.1,?_⟩
  rintro η lt ⟨F,hf,f,s⟩
  have a := Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
  obtain ⟨x,b⟩ := k.2.2.1
  obtain ⟨i,c,_⟩ := s x b
  exact k.2.2.2.1 (ImageOf.comp m hx (k.2.2.2.2 _ a ⟨i,c⟩)
    (image_onto.mpr ⟨F,hf,f,s⟩))

theorem Cutoff.above (k : Cutoff D X K) (m : ModelsZF D) (hx : X ∈ D)
    (h : Two X) (w : ImageOf D X (sequences D X)) (one : OmegaOne D L) : L ∈ K :=
  (k.image m hx one.ord ⟨_,zero_in m one⟩).mp (ImageOf.comp m hx w (ordinal_codes m hx h one))

theorem Cutoff.big (k : Cutoff D X δ.toZFSet) (m : ModelsZF D) (hx : X ∈ D)
    (h : Two X) (w : ImageOf D X (sequences D X)) : Ordinal.omega0 < δ := by
  obtain ⟨L,one⟩ := first_uncountable m
  have t := k.above m hx h w one
  have e : omegaZ ∈ L := by
    by_contra a
    exact one.large (count_of_lists m one.old (fun _ b => b)
      ((Lists.idle m m.omega_mem).adjust (fun _ b => b)
        (((isOrdinal_toZFSet _).notMem_iff_subset one.ord).mp a)))
  exact Ordinal.toZFSet_mem_toZFSet_iff.mp (k.2.1.mem_trans e t)

theorem binary_cutoff (m : ModelsZF D) (t : Theta D K) :
    Cutoff D (sequences D (2 : Ord).toZFSet) K := by
  refine ⟨t.1,t.2.1,t.2.2.1,fun h =>
    t.2.2.2.1 (ImageOf.comp m (cantor_mem m) (binary_inverse m) h),?_⟩
  intro i a b
  exact ImageOf.comp m (sequences_in m (two_mem m))
    (binary m (two_mem m) (ordinal_two le_rfl)) (t.2.2.2.2 i a b)

end
end UniversalDet.Cutoffs
