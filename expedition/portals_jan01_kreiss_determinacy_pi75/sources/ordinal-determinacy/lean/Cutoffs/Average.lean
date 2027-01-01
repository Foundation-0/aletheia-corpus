import Cutoffs.Sections
import Cutoffs.Cover
import Intrinsic.RowMarginal

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

open Intrinsic
local notation "C" => CountableIn

def averaged (D L F i : Z) := L.sep fun y => AE (quasi D i) fun s => y ∈ ev F s

theorem averaged_fn (m : ModelsZF D) (hl : L ∈ D) (hf : F ∈ D) :
    Fn D (averaged D L F) := by
  unfold averaged
  uniform

theorem marginal (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D B U) (hit : Intrinsic.Witness D B U B (graphOn B id))
    {p : Z → Prop} (h : AE (quasi D B) p) :
    AE U fun i => AE (quasi D i) p := by
  obtain ⟨A,a,c⟩ := h
  have k := ((canonical_rows m dc ta u (dom u) hit A
    ((quasi_ultra m dc ta (dom u)).measure.onAlgebra a))).mpr a
  apply k.mono u
  intro i b l
  rw [ev_graph b] at l
  exact l.mono (quasi_ultra m dc ta (m.trans _ (dom u) b)).measure fun _ _ => c _

theorem averaged_hit (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D B U) (hit : Intrinsic.Witness D B U B (graphOn B id))
    (w : Intrinsic.Witness D (C D B) (quasi D B) L F) (a : y ∈ L) :
    AE U fun i => y ∈ averaged D L F i :=
  (marginal m dc ta u hit (w.cover y a)).mono u fun _ _ t => mem_sep.mpr ⟨a,t⟩

theorem averaged_initial (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (u : IsMeasure D B U) (hit : Intrinsic.Witness D B U B (graphOn B id))
    (w : Intrinsic.Witness D (C D B) (quasi D B) L F)
    (ha : A ∈ D) (sub : A ⊆ L) {E : Z} (he : E ∈ D) (e : Injects A B E) :
    AE U fun i => averaged D L F i ∩ A = preSection A E i := by
  have b := dom u
  have p := initialhit m b (quasi_ultra m dc ta b) ha sub w he e
  apply (marginal m dc ta u hit p).mono u
  intro i hi k
  have q := quasi_ultra m dc ta (m.trans _ b hi)
  ext y
  rw [mem_inter,averaged,mem_sep,preSection,mem_sep]
  constructor
  · rintro ⟨⟨_,d⟩,a⟩
    obtain ⟨s,t,l,g⟩ := (k.and q.measure d).get q.measure
    have z : y ∈ preSection A E s := l ▸ mem_inter.mpr ⟨g,a⟩
    exact ⟨a,(countable_parts t).2 (mem_sep.mp z).2⟩
  rintro ⟨a,d⟩
  refine ⟨⟨sub a,?_⟩,a⟩
  apply (k.and q.measure (.of_mem (q.fine _ d))).mono q.measure
  intro s _ t
  have z : y ∈ preSection A E s := mem_sep.mpr ⟨a,(mem_sep.mp t.2).2⟩
  rw [← t.1] at z
  exact (mem_inter.mp z).1

theorem average_obstruction (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (card : CardinalIn D β) (inf : Ordinal.omega0 ≤ β) (n : Next D β ν)
    (u : IsMeasure D β.toZFSet U)
    (hit : Intrinsic.Witness D β.toZFSet U β.toZFSet (graphOn β.toZFSet id)) :
    ¬ Intrinsic.R D (C D β.toZFSet) (quasi D β.toZFSet) ν.toZFSet := by
  rintro ⟨F,w⟩
  apply covercount m card inf n u (averaged_fn m n.mem w.internal)
    (fun _ _ => sep_subset) (fun _ => averaged_hit m dc ta u hit w)
  intro x a
  obtain ⟨η,k,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
  have hx := m.trans _ n.mem a
  obtain ⟨E,he,e⟩ := invert m card.1 (isOrdinal_toZFSet _) hx (n.small _ k)
  apply (averaged_initial m dc ta u hit w hx ((isOrdinal_toZFSet ν).subset_of_mem a)
    he e).mono u
  intro i b d
  rw [d]
  exact ⟨i,b,E,he,fun _ t => (mem_sep.mp t).2,fun _ t _ r => e.2 _ (mem_sep.mp t).1 _ (mem_sep.mp r).1⟩

end
end UniversalDet.Cutoffs
