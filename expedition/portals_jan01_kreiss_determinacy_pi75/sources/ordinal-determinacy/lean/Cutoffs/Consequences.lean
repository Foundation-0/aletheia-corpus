import Cutoffs.Induction
import Cutoffs.Principal

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

local notation "C" => CountableIn

theorem graph_covercount (m : ModelsZF D) (card : CardinalIn D β) (inf : Ordinal.omega0 ≤ β)
    (n : Next D β ν) (u : IsMeasure D β.toZFSet U)
    (hf : F ∈ D) (f : IsFunc β.toZFSet (powers D ν.toZFSet) F)
    (all : ∀ y ∈ ν.toZFSet, AE U fun i => y ∈ ev F i)
    (small : ∀ x ∈ ν.toZFSet, AE U fun i => ∃ j ∈ β.toZFSet, Emb D (ev F i ∩ x) j) :
    False :=
  covercount m card inf n u (f := ev F) (by model) (fun _ a => (mem_powers.mp (value f a)).2)
    all small

theorem bounded_iff :
    UncountableCofinality D B ↔ ∀ s ∈ sequences D B, ∃ a ∈ B, s ∈ sequences D a := by
  refine ⟨fun h _ => word_bound h,?_⟩
  intro h F hf f
  obtain ⟨a,b,c⟩ := h _ (word.mpr ⟨hf,f⟩)
  exact ⟨a,b,fun _ t => value (word.mp c).2 t⟩

theorem hit_next (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (c : CardinalIn D β) (big : Ordinal.omega0 < β) (n : Next D β ν)
    (r : Intrinsic.R D (C D β.toZFSet) (quasi D β.toZFSet) ν.toZFSet) :
    ImageOf D (sequences D β.toZFSet) ν.toZFSet :=
  nextcount m c big n (quasi_ultra m dc ta c.1) r

theorem word_hit (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (h : Two X) (c : ImageOf D X (sequences D X)) (k : Cutoff D X K)
    (hl : L ∈ D) (o : L.IsOrdinal) (ne : L.Nonempty) :
    Intrinsic.R D (C D X) (quasi D X) L ↔ L ∈ K :=
  wordcount m hx (quasi_ultra m dc ta hx) h c k hl o ne

theorem projection (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hb : β.toZFSet ∈ D) (ht : τ.toZFSet ∈ D) (lt : β < τ) :
    Boundary.Projects D (C D β.toZFSet) (C D τ.toZFSet)
      (quasi D β.toZFSet) (quasi D τ.toZFSet) (fun s => s ∩ β.toZFSet) :=
  Boundary.projects m dc ta hb ht (sub lt.le)

theorem theta_exclusion (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (k : Theta D K) (i : Z) (hi : i ∈ omegaZ) :
    ∃ β : Ord, SuccessorGraph D K.rank i β ∧ CardinalIn D β ∧
      (∀ ν : Ord, Next D β ν → ¬ ImageOf D (sequences D β.toZFSet) ν.toZFSet) ∧
      ∀ τ : Ord, CardinalIn D τ → β < τ → Excluded D β τ := by
  have t : Theta D K.rank.toZFSet := by rwa [k.2.1.toZFSet_rank_eq]
  obtain ⟨β,b,_⟩ := finite_index m t.1 hi
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  have r := (successor_graph m t.1 n).mpr b
  obtain ⟨c,_,_,_,s⟩ := finite_arithmetic m dc (sequences_in m (two_mem m))
    (two_words m (two_mem m) (ordinal_two le_rfl)) (arrays m (two_mem m))
    (binary_cutoff m t) n r
  exact ⟨β,b,c,s,fun _ => finite_theta m dc ta t n r⟩

end
end UniversalDet.Cutoffs
