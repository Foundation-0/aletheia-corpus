import UniversalDet.HODBasic
import UniversalDet.SupremumGame

/-! The ω-club filter restricted to the power set of κ computed by HOD.
The unrestricted filter is definable in W but can contain non-OD sets. -/
namespace UniversalDet.HOD
noncomputable section
open ZFSet OrdinalDefinition Construction Omega
variable {W D S T F I : Z} {κ μ : Ord}

def algebra (W : Z) (κ : Ord) := cut W (subsets W κ)
def measure (W : Z) (κ : Ord) := cut W (traceSet W κ)

theorem mem_algebra (w : Witness D W) (b : Big W κ) :
    S ∈ algebra W κ ↔ S ⊆ κ.toZFSet ∧ S ∈ HOD W := by
  rw [algebra,cut,mem_sep,mem_subsets,equivalence w]
  exact ⟨fun h => ⟨h.1.1,of_subset w.world.1.1 b h.1.1 h.2⟩,
    fun h => ⟨⟨h.1,(od h.2).1⟩,od h.2⟩⟩

theorem mem_measure (w : Witness D W) (b : Big W κ) :
    S ∈ measure W κ ↔ S ⊆ κ.toZFSet ∧ S ∈ HOD W ∧ Trace W κ S := by
  rw [measure,cut,mem_sep,mem_traceSet,mem_subsets,equivalence w]
  exact ⟨fun h => ⟨h.1.1.1,of_subset w.world.1.1 b h.1.1.1 h.2,h.1.2⟩,
    fun h => ⟨⟨⟨h.1,(od h.2.1).1⟩,h.2.2⟩,od h.2.1⟩⟩

theorem algebra_mem (w : Witness D W) (b : Big W κ) : algebra W κ ∈ HOD W := by
  have m := w.world.1.1
  apply of_family m b (cut_od m (subsets_od m b))
  intro S h
  exact ⟨((mem_algebra w b).mp h).1,od ((mem_algebra w b).mp h).2⟩

theorem measure_mem (w : Witness D W) (b : Big W κ) : measure W κ ∈ HOD W := by
  have m := w.world.1.1
  apply of_family m b (cut_od m (traceSet_od m b))
  intro S h
  exact ⟨((mem_measure w b).mp h).1,od ((mem_measure w b).mp h).2.1⟩

theorem descent (w : Witness D W) (b : Big W κ) (s : S ⊆ κ.toZFSet)
    (h : S ∈ HOD W) : S ∈ D := by
  apply Forcing.capture w.world.1.1 w.sub w.ordinals _ (w.ordinals _ b.card.1) s (od h)
  obtain ⟨U,G,P,R,_,u,cuts,rfl⟩ := w.presentation
  exact u.reflect cuts

theorem diff (m : ModelsZF W) (b : Big W κ) (h : S ∈ HOD W) :
    κ.toZFSet \ S ∈ HOD W := by
  have a := ordinal b.card.1 (isOrdinal_toZFSet _)
  apply of_subset m b (fun _ e => (mem_sdiff.mp e).1)
  apply write (F := fun _ K B _ _ z => z ∈ K ∧ z ∉ B) m _ a (od h) a a
    (m.difference b.card.1 (od h).1)
  · exact fun _ _ => mem_sdiff
  intro ι i j k l r
  firstOrder

theorem inter (m : ModelsZF W) (b : Big W κ) (s : S ⊆ κ.toZFSet)
    (h : S ∈ HOD W) (t : T ∈ HOD W) : S ∩ T ∈ HOD W := by
  apply of_subset m b (fun _ e => s (mem_inter.mp e).1)
  apply write (F := fun _ A B _ _ z => z ∈ A ∧ z ∈ B) m _ (od h) (od t) (od h) (od h)
    (m.intersection (od h).1 (od t).1)
  · exact fun _ _ => mem_inter
  intro ι i j k l r
  firstOrder

theorem either (w : Witness D W) (b : Big W κ) (s : S ⊆ κ.toZFSet) (h : S ∈ HOD W) :
    S ∈ measure W κ ↔ κ.toZFSet \ S ∉ measure W κ := by
  rw [mem_measure w b,mem_measure w b]
  constructor
  · exact fun a k => a.2.2.disjoint k.2.2 w.world.1 b (fun _ e t => (mem_sdiff.mp t).2 e)
  intro k
  have g := Supremum.decide w.world.1 w.ground w.sub w.plays w.games b
    (w.ordinals _ b.card.1) (descent w b s h)
  exact ⟨s,h,g.resolve_right fun t =>
    k ⟨fun _ e => (mem_sdiff.mp e).1,diff w.world.1.1 b h,t⟩⟩

theorem family (w : Witness D W) (b : Big W κ) (hi : I ∈ W) (hf : F ∈ HOD W)
    (fn : IsFunc I (measure W κ) F) : Family W κ I F := by
  have sub : measure W κ ⊆ subsets W κ := by
    intro S h
    obtain ⟨s,k,_⟩ := (mem_measure w b).mp h
    exact mem_subsets.mpr ⟨s,(od k).1⟩
  refine ⟨hi,(od hf).1,Companion.widen sub fn,?_⟩
  exact fun _ _ _ p => ((mem_measure w b).mp (pair_mem_prod.mp (fn.1 p)).2).2.2

theorem big (m : ModelsZF W) (b : Big W κ) : Big (HOD W) κ := by
  refine ⟨⟨of_subset m b (fun _ h => h) (ordinal b.card.1 (isOrdinal_toZFSet _)),?_⟩,
    b.uncountable,fun i h f hf => b.reg i h f (od hf).1⟩
  rintro i h ⟨f,hf,k⟩
  exact b.card.2 i h ⟨f,(od hf).1,k⟩

end
end UniversalDet.HOD
