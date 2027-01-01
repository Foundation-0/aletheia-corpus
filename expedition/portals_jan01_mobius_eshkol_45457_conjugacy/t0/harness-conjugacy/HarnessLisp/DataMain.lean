import HarnessLisp.DataModel
import HarnessLisp.DataCompile
import HarnessLisp.DataField
import HarnessLisp.FlowEval

/-! A single-machine criterion for the unmodified software reference.
    The general theorem and the definition of Sufficient do not import
    RichTree's instruction set. The reference enters at this point. -/
namespace HarnessLisp.DataMain
open DataFlow DataModel RichTree RichTree.X Unmarked Recovery

def tree : DataModel.Format T where
  val x := x
  obj x := x
  put s := s
  get s := s
  obj_val _ := rfl
  val_obj _ := rfl
  get_put _ := rfl
  put_get _ := rfl
  empty := rfl

theorem effective : Effective tree.run :=
  ⟨_,.base FlowEval.evaluator,fun s p x y t => (FlowEval.exact_run p s x y t).symm⟩

theorem universal : DataWrap.Hosts tree.run DataField.field := by
  intro F h
  obtain ⟨c,k⟩ := DataCompile.compile h
  exact DataField.specialize k

theorem complete : Complete tree.run := ⟨effective,DataField.field,universal⟩

theorem reference : Sufficient T := ⟨tree,complete⟩

variable {M : System}

/-- The direct implication does not first assume agreement on a single
    experiment. Both maps on the serialized data are total programs. -/
theorem effective_iso (a : DataModel.Format M) (h : Complete a.run) :
    ∃ u : Iso M T, Total (fun z => u.toHom.code (a.obj z)) ∧
      Total (fun z => a.val (u.invHom.code z)) ∧ (∀ s, u.toHom.state s = a.put s) := by
  obtain ⟨q⟩ := DataIso.unique h complete
  refine ⟨toIso a tree q,?_,?_,fun _ => rfl⟩
  · change Total (fun z => q.code (a.val (a.obj z)))
    simp only [a.val_obj]
    exact q.encode
  · change Total (fun z => a.val (a.obj (q.undo z)))
    simp only [a.val_obj]
    exact q.decode

theorem necessity (h : Sufficient M) : Nonempty (Iso M T) :=
  DataModel.categorical h reference

theorem characterization : Sufficient M ↔ Nonempty (Iso M T) :=
  DataModel.iff_iso reference

end HarnessLisp.DataMain
