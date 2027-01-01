import Boundary.Common
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {K L : Z}
open Limit.Packing

theorem ImageOf.lists (h : ImageOf D X Y) : Lists D X Y := by
  obtain ⟨F,hf,f,s⟩ := h
  refine ⟨_,hf,(isFunc_iff.mp f).2.1,?_⟩
  intro y a
  obtain ⟨x,b,rfl⟩ := s _ a
  exact ⟨_,b,entry f b⟩

def Theta (D K : Z) :=
  K ∈ D ∧ K.IsOrdinal ∧ K.Nonempty ∧ ¬ ImageOf D (Cantor D) K ∧
    ∀ i ∈ K, i.Nonempty → ImageOf D (Cantor D) i

theorem theta_exists (m : ModelsZF D) : ∃! K, Theta D K := by
  obtain ⟨b,hb,k⟩ := larger m (cantor_mem m)
  have ne : b.toZFSet.Nonempty := by
    by_contra bad
    exact k ⟨∅,m.empty,fun _ _ _ h => (notMem_empty _ h).elim,fun x a => (bad ⟨x,a⟩).elim⟩
  obtain ⟨K,⟨hk,ok,e,no⟩,least⟩ := ZFSet.mem_wf.has_min
    {a : Z | a ∈ D ∧ a.IsOrdinal ∧ a.Nonempty ∧ ¬ ImageOf D (Cantor D) a}
    ⟨_,hb,isOrdinal_toZFSet _,ne,fun h => k h.lists⟩
  have q : ∀ i ∈ K, i.Nonempty → ImageOf D (Cantor D) i :=
    fun i a n => Classical.byContradiction fun bad => least i ⟨m.trans _ hk a,ok.mem a,n,bad⟩ a
  refine ⟨_,⟨hk,ok,e,no,q⟩,?_⟩
  rintro L ⟨_,ol,n,w,v⟩
  rcases ol.mem_trichotomous ok with a|a|a
  · exact (w (q _ a n)).elim
  · exact a
  · exact (no (v _ a e)).elim

theorem closed_below (m : ModelsZF D) (u : IsMeasure D I U)
    (h : ClosedUnder D I U (Cantor D)) (k : Theta D K) (l : L ∈ K) :
    ClosedUnder D I U L := by
  by_cases n : L.Nonempty
  · exact h.image m u (cantor_mem m) (m.trans _ k.1 l) (k.2.2.2.2 _ l n)
  intro F hf _
  exact AE.closed (.of_all u fun _ _ x a => (n ⟨x,a⟩).elim) m u
    (by have b := m.trans _ k.1 l; model)

theorem below_theta (cat : CategoryUnion) (pet : CategoryDifference)
    (code : OracleCoding) (mt : MartinTheorem) (m : ModelsZF D) (ad : AD D)
    (k : Theta D K) (l : I ∈ K) (u : IsMeasure D I U) (np : ¬ Principal D I U) :
    ¬ Square D I (degrees D) U (martin D) :=
  real_image_failure cat pet code mt m ad (.ordinal m (dom u) (k.2.1.mem l))
    u (k.2.2.2.2 _ l u.domain) np

theorem fine_below (cat : CategoryUnion) (pet : CategoryDifference)
    (m : ModelsZF D) (ad : AD D) (k : Theta D K) (l : I ∈ K)
    (u : IsMeasure D I U) (np : ¬ Principal D I U) (v : FineMeasure D (Cantor D) V) :
    ¬ Square D I (CountableIn D (Cantor D)) U V := by
  intro h
  have c := fine_criterion cat pet m ad (.ordinal m (dom u) (k.2.1.mem l)) u v
  exact np ((c.2.1.mp (c.1.mp h)).principal m u (cantor_mem m) (k.2.2.2.2 _ l u.domain))


end
end UniversalDet.Boundary

