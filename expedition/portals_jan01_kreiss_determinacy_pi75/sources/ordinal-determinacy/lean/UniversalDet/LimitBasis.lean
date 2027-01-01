import UniversalDet.LimitProcess
import UniversalDet.SeedSupply
import UniversalDet.LimitClosed

/-!
# Transferring first-order laws from countable grounds

A single elementary hull of a higher rank names the whole ground,
the five tables of seed witnesses and all requested parameters. Its
internal collapsed ground again has DC and the full seed supply.
Only first-order laws and the named parameters are transferred.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing

structure Basis (D : Z) : Prop where
  model : ModelsZF D
  dc : DC D
  supply : Seed.Supply D

variable {D E M N : Z} {π : Z → Z} {α : Type} {S : Z → Prop}

theorem Map.finite [Fintype α] {P : Z → (α → Z) → Prop} (m : Map D E π)
    (code : Expressible P) {v : α → Z} (hv : InModel D v) :
    P D v ↔ P E (π ∘ v) := by
  obtain ⟨p,h⟩ := code
  exact (h D m.left _ v hv).symm.trans ((Iteration.finite_transfer m.elem p hv).trans
    (h E m.right _ _ (fun i => m.elem.maps (hv i))))

theorem Basis.tables (b : Basis E) :
    ∃ a : Set Z, a.Countable ∧ ∀ {M N D : Z} {π : Z → Z}, Map M N π →
      D ∈ M → π D = E → (∀ x ∈ a, Named M π x) → Basis D := by
  obtain ⟨a,h,k⟩ := Seed.tables b.model b.supply
  refine ⟨a,h,?_⟩
  intro M N D π m hd eq names
  exact ⟨m.zf hd (eq.symm ▸ b.model),(m.dependent hd).mpr (eq.symm ▸ b.dc),
    k m hd eq names⟩

theorem Basis.named (b : Basis E) {a : Set Z} (cnt : a.Countable) :
    ∃ D π, Map D E π ∧ Basis D ∧ ∀ x ∈ a, x ∈ E → Named D π x := by
  obtain ⟨c,h,t⟩ := b.tables
  obtain ⟨M,N,π,m,_,names,_⟩ :=
    high_separating ((h.union cnt).insert E) (fun _ _ => False)
  obtain ⟨D,hd,eq⟩ := names _ (Or.inl rfl)
  have base := t m hd eq (fun x hx => names _ (Or.inr (Or.inl hx)))
  refine ⟨D,π,?_,base,?_⟩
  · rw [← eq]
    exact Seed.inner_map m hd (eq.symm ▸ b.model)
  · intro x hx he
    exact Seed.named_value m hd (eq.symm ▸ he) (names _ (Or.inr (Or.inr hx)))

theorem Basis.params [Countable α] (b : Basis E) {v : α → Z} (hv : InModel E v) :
    ∃ D π w, Map D E π ∧ Basis D ∧ InModel D w ∧ π ∘ w = v := by
  obtain ⟨D,π,m,d,q⟩ := b.named (Set.countable_range v)
  have h (i : α) := q (v i) (Set.mem_range_self i) (hv i)
  unfold Named at h
  choose w hw eq using h
  exact ⟨D,π,w,m,d,hw,funext eq⟩

theorem Basis.law [Fintype α] {P : Z → (α → Z) → Prop} (b : Basis E)
    (code : Expressible P)
    (law : ∀ D, Basis D → (D : Set Z).Countable → ∀ v, InModel D v → P D v)
    {v : α → Z} (hv : InModel E v) : P E v := by
  obtain ⟨D,π,w,m,d,hw,rfl⟩ := b.params hv
  exact (m.finite code hw).mp (law D d m.count w hw)

theorem Basis.holds [Fintype α] (b : Basis E) (p : Form α)
    (law : ∀ D, Basis D → (D : Set Z).Countable → ∀ v, InModel D v → Holds D p v)
    {v : α → Z} (hv : InModel E v) : Holds E p v := by
  obtain ⟨D,π,w,m,d,hw,rfl⟩ := b.params hv
  exact (Iteration.finite_transfer m.elem p hw).mp (law D d m.count w hw)

theorem history_map {r : Recurrence.Rule} {z I : Z}
    (code : Recurrence.Code r) (d : ModelsZF D) (e : ModelsZF E)
    (m : Map D E π) (hz : z ∈ D) (hi : I ∈ D) (o : I.IsOrdinal) :
    π (graphOn I (Recurrence.process r D z)) =
      graphOn (π I) (Recurrence.process r E (π z)) := by
  obtain ⟨hg,h⟩ := Recurrence.graph code d hz o hi
  have v : InModel D ![z,I,graphOn I (Recurrence.process r D z)] := by
    intro k; fin_cases k; exact hz; exact hi; exact hg
  exact (Recurrence.history_iff code e (m.elem.maps hz) ((m.ordinal hi).mp o) (m.elem.maps hi)
    (m.elem.maps hg)).mp ((m.finite (Recurrence.history_code code 0 1 2) v).mp h)

end
end UniversalDet.Limit
