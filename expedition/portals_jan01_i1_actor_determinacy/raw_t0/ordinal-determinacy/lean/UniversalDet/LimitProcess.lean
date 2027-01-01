import UniversalDet.LimitRecurrence

/-!
# A single class function with its actual graphs in the model

The external function merely reads the unique first-order value
at each internal ordinal. All initial graphs belong to the carrier.
-/
namespace UniversalDet.Recurrence
noncomputable section
open ZFSet Iteration
variable {R : Rule} {M z i I H x : Z}

open Classical in
def process (R : Rule) (M z i : Z) : Z :=
  if h : ∃ y ∈ M, Value R M z i y then h.choose else ∅

theorem process_spec (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M) :
    process R M z I ∈ M ∧ Value R M z I (process R M z I) := by
  have h := (value_exists_unique c m hz o hi).exists
  rw [process,dite_eq_left h]
  exact h.choose_spec

theorem value_iff (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M) (hx : x ∈ M) :
    Value R M z I x ↔ x = process R M z I := by
  obtain ⟨hy,t⟩ := process_spec c m hz o hi
  exact ⟨fun k => k.unique m o hx hy t,fun k => k.symm ▸ t⟩

theorem History.graph (h : History R M z I H) (c : Code R) (m : ModelsZF M)
    (hz : z ∈ M) (o : I.IsOrdinal) (hi : I ∈ M) (hh : H ∈ M) :
    H = graphOn I (process R M z) := by
  have val (i x : Z) (p : pair i x ∈ H) : x = process R M z i :=
    (value_iff c m hz (o.mem (h.entry_dom p)) (m.trans _ hi (h.entry_dom p))
      (h.entry_in m p)).mp (h.value m o hi hh p)
  obtain ⟨_,_,fn⟩ := h.function
  ext p
  constructor
  · intro hp
    obtain ⟨i,a,x,_,rfl⟩ := mem_prod.mp (fn.1 hp)
    exact pair_graphOn.mpr ⟨a,val _ _ hp⟩
  · intro hp
    obtain ⟨i,a,rfl⟩ := mem_graphOn.mp hp
    obtain ⟨x,_,q⟩ := h.entry m a
    rwa [← val i x q]

theorem graph (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M) : graphOn I (process R M z) ∈ M ∧
      History R M z I (graphOn I (process R M z)) := by
  obtain ⟨_,hh,h⟩ := exists_history c m hz o hi
  rw [← h.graph c m hz o hi hh]
  exact ⟨hh,h⟩

theorem history_iff (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M) (hh : H ∈ M) :
    History R M z I H ↔ H = graphOn I (process R M z) :=
  ⟨fun h => h.graph c m hz o hi hh,fun e => e.symm ▸ (graph c m hz o hi).2⟩

theorem process_default (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M) :
    Default R M z I (graphOn I (process R M z)) (process R M z I) := by
  obtain ⟨_,hh,h,d⟩ := (process_spec c m hz o hi).2
  rwa [← h.graph c m hz o hi hh]

theorem process_step (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M)
    (h : ∃! y, y ∈ M ∧ R M z I (graphOn I (process R M z)) y) :
    R M z I (graphOn I (process R M z)) (process R M z I) :=
  step_of_unique (process_default c m hz o hi) h

theorem process_eq (c : Code R) (m : ModelsZF M) (hz : z ∈ M)
    (o : I.IsOrdinal) (hi : I ∈ M) (hx : x ∈ M)
    (h : Single R M z I (graphOn I (process R M z)) x) :
    process R M z I = x :=
  default_unique (process_spec c m hz o hi).1 hx (process_default c m hz o hi) (.inl h)

theorem process_map {N : Z} {π : Z → Z} {S : Z → Prop}
    (c : Code R) (m : ModelsZF M) (n : ModelsZF N) (e : Elementary S M N π)
    (hz : z ∈ M) (o : I.IsOrdinal) (hi : I ∈ M) (p : (π I).IsOrdinal) :
    π (process R M z I) = process R N (π z) (π I) := by
  obtain ⟨a,b⟩ := process_spec c m hz o hi
  apply (value_iff c n (e.maps hz) p (e.maps hi) (e.maps a)).mp
  have v : InModel M ![z,I,process R M z I] := by
    intro j; fin_cases j; exact hz; exact hi; exact a
  exact ((value_code c 0 1 2).transfer e m.trans n.trans _ v).mp b

end
end UniversalDet.Recurrence
