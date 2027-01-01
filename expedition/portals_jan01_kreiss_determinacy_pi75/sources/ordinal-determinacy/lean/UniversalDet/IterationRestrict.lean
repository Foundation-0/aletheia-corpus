import UniversalDet.IterationCheck

/-! Relativization to a specified rank and transfer of ordinalhood
for any elementary embedding with an additional predicate. -/
namespace UniversalDet.Iteration
open ZFSet
noncomputable section

variable {M N X x : Z} {S : Z → Prop} {j : Z → Z}

theorem ordinal_iff (x : Z) : x.IsOrdinal ↔
    ∀ u ∈ x, ∀ v ∈ u, v ∈ x ∧ ∀ w ∈ v, w ∈ u := by
  constructor
  · intro h u hu v hv
    exact ⟨h.isTransitive _ hu hv,fun _ hw => h.mem_trans' hw hv hu⟩
  · intro h
    exact ⟨fun u hu v hv => (h u hu v hv).1,fun {w v u} hw hv hu => (h u hu v hv).2 w hw⟩

theorem maps_ordinal (e : Elementary S M N j) (hm : M.IsTransitive)
    (hn : N.IsTransitive) (hx : x ∈ M) (h : x.IsOrdinal) : (j x).IsOrdinal := by
  have k : Expressible (fun _ (r : Fin 1 → Z) =>
      ∀ u ∈ r 0, ∀ v ∈ u, v ∈ r 0 ∧ ∀ w ∈ v, w ∈ u) := by firstOrder
  exact (ordinal_iff _).mpr ((k.transfer e hm hn (fun _ => x) (fun _ => hx)).mp
    ((ordinal_iff _).mp h))

/-- Restriction to an element as a substructure. The predicate of
the ambient embedding need not be definable in the smaller carrier. -/
theorem restriction (e : Elementary S M N j) (hm : M.IsTransitive)
    (hn : N.IsTransitive) (hx : X ∈ M) :
    Elementary (fun _ => False) X (j X) j := by
  constructor
  · intro t ht
    exact (e.mem (hm _ hx ht) hx).mp ht
  intro n φ v hv
  have hvm : InModel M v := fun i => hm _ hx (hv i)
  let ψ := Limit.relativize none some φ
  have h := finite_transfer e ψ (Limit.in_bind hx hvm)
  have left := Limit.sat_relativize_pred S (hm _ hx) φ none some (bindVar X v) rfl
  have right := Limit.sat_relativize_pred S (hn _ (e.maps hx)) φ none some
    (j ∘ bindVar X v) rfl
  exact left.symm.trans (h.trans right)

end
end UniversalDet.Iteration
