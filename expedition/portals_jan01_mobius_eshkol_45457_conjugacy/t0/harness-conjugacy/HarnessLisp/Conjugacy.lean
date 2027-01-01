import HarnessLisp.UniversalIso

/-! The effective part of Theorem 1 with both numberings held fixed.
    No reference machine appears in the statement. -/
namespace HarnessLisp.Conjugacy
open UniversalHarness DataInternal Unmarked Recovery

variable {H K : System}

theorem matching (a : DataModel.Format H) (b : DataModel.Format K)
    (ha : Computed a.run ∧ Covers a.run ∧ Binds a.run)
    (hb : Computed b.run ∧ Covers b.run ∧ Binds b.run) :
    Nonempty (DataIso.Match a.run b.run) :=
  DataIso.unique (DataPad.pad ((UniversalIso.conditions ha.1).mp ha.2))
    (DataPad.pad ((UniversalIso.conditions hb.1).mp hb.2))

theorem effective (a : DataModel.Format H) (b : DataModel.Format K)
    (ha : Computed a.run ∧ Covers a.run ∧ Binds a.run)
    (hb : Computed b.run ∧ Covers b.run ∧ Binds b.run) :
    ∃ f : Iso H K,
      DataFlow.Total (fun z => b.val (f.toHom.code (a.obj z))) ∧
      DataFlow.Total (fun z => a.val (f.invHom.code (b.obj z))) ∧
      (∀ s, b.put (f.toHom.state s) = a.put s) := by
  obtain ⟨q⟩ := matching a b ha hb
  refine ⟨DataModel.toIso a b q, ?_, ?_, ?_⟩
  · simpa only [DataModel.toIso, a.val_obj, b.val_obj] using q.encode
  · simpa only [DataModel.toIso, a.val_obj, b.val_obj] using q.decode
  · exact fun s => b.put_get (a.put s)

end HarnessLisp.Conjugacy
