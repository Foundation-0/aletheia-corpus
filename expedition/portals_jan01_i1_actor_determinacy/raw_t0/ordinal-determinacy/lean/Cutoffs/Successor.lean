import Cutoffs.RangeCode
import Cutoffs.Measurable

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

theorem ordinal_range (m : ModelsZF D) (hb : β.toZFSet ∈ D) (big : Ordinal.omega0 ≤ β)
    (c : UncountableCofinality D β.toZFSet) (h : NoSmallWords D β.toZFSet)
    (hf : F ∈ D) (f : IsFunc (sequences D β.toZFSet) Y F)
    (ord : ∀ s ∈ sequences D β.toZFSet, (ev F s).IsOrdinal) :
    Emb D (values D F β.toZFSet) β.toZFSet := by
  let L := values D F β.toZFSet
  have t := m.rankOrdinal (values_mem m hf hb)
  apply range_injection m hb big c h t (isOrdinal_toZFSet _) hf
  refine ⟨?_,f.2⟩
  intro z k
  obtain ⟨s,a,x,_,rfl⟩ := mem_prod.mp (f.1 k)
  rw [← ev_eq (isFunc_iff.mp f).2.1 k]
  refine pair_mem_prod.mpr ⟨a,?_⟩
  have p : ev F s ∈ L := im_iff.mpr ⟨s,a,rfl⟩
  exact (ord s a).toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem p)

theorem lift_ordinal (m : ModelsZF D) (hb : B ∈ D) (o : B.IsOrdinal)
    (h : ImageOf D B A) : ImageOf D (sequences D B) (sequences D A) := by
  obtain ⟨F,hf,f,s⟩ := h
  have w := m.omega_mem
  let q (x : Z) := graphOn omegaZ fun n => ev F (ev x n)
  have hq : Fn D q := by unfold q; model
  have map (x : Z) (a : x ∈ sequences D B) : q x ∈ sequences D A :=
    word.mpr ⟨hq.val (word.mp a).1,graph_fn fun _ k => value f (value (word.mp a).2 k)⟩
  apply image_fn m (sequences_in m hb) hq map
  intro r a
  obtain ⟨hr,g⟩ := word.mp a
  let p (n : Z) := firstIn (B.sep fun x => ev F x = ev r n)
  have hp : Fn D p := by unfold p firstIn; model
  have read (n : Z) (k : n ∈ omegaZ) : p n ∈ B ∧ ev F (p n) = ev r n := by
    obtain ⟨x,b,e⟩ := s _ (value g k)
    exact mem_sep.mp (first o (A := B.sep fun x => ev F x = ev r n)
      sep_subset ⟨_,mem_sep.mpr ⟨b,e⟩⟩).1
  have e := word.mpr ⟨graph_mem m w hp,graph_fn fun _ k => (read _ k).1⟩
  refine ⟨_,e,graph_ext (word.mp (map _ e)).2 g ?_⟩
  intro i k
  unfold q
  rw [ev_graph k,ev_graph k,(read _ k).2]

theorem cutoff_small (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (w : ImageOf D X (sequences D X)) (k : Cutoff D X K) : NoSmallWords D K := by
  intro A a b h
  exact k.2.2.2.1 (ImageOf.comp m hx
    (ImageOf.comp m hx w (lift_words m dc hx (k.2.2.2.2 _ a b))) h)

theorem successor_small (m : ModelsZF D) (hb : β.toZFSet ∈ D) (n : Next D β ν)
    (no : ¬ ImageOf D (sequences D β.toZFSet) ν.toZFSet) : NoSmallWords D ν.toZFSet := by
  intro A a b h
  obtain ⟨η,j,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
  have t := total m hb (m.trans _ n.mem a) b (n.small η j)
  exact no (ImageOf.comp m (sequences_in m hb) (lift_ordinal m hb (isOrdinal_toZFSet _) t) h)

theorem next_iff (m : ModelsZF D) (hb : β.toZFSet ∈ D) :
    Next D β ν ↔ CardinalIn D ν ∧ β < ν ∧ ∀ τ : Ord, CardinalIn D τ → β < τ → ν ≤ τ := by
  refine ⟨fun n => ⟨n.initial m hb,n.above m hb,fun _ => upper m n⟩,?_⟩
  rintro ⟨c,b,k⟩
  obtain ⟨η,n⟩ := next_exists m hb
  have eq := le_antisymm (k η (n.initial m hb) (n.above m hb)) (upper m n c b)
  exact eq.symm ▸ n

end
end UniversalDet.Cutoffs
