import HarnessLisp.UniversalSymmetry

/-! A many-to-one change of program addressing can be absorbed by
    a genuine bijection acting on *all* data. This illustrates why
    direct isomorphism is stronger than an ordinary translating map,
    yet cannot determine literal code layout. -/
namespace HarnessLisp.UniversalRedundancy
open DataFlow DataCriterion RichTree RichTree.X Unmarked Recovery

def machine (index : X → X) : System where
  X := X
  S := X
  start := nil
  run s p := T.run s (index p)
  det := T.det

def serial (f : X → X) : DataModel.Format (machine f) where
  val x := x
  obj x := x
  put s := s
  get s := s
  obj_val _ := rfl
  val_obj _ := rfl
  get_put _ := rfl
  put_get _ := rfl
  empty := rfl

theorem acceptable {f g : X → X} (hf : Total f) (hg : Total g) (right : ∀ x, f (g x) = x) :
    Acceptable (serial f).run := by
  obtain ⟨⟨E,k,e⟩,u,t,h⟩ := UniversalIso.acceptable_T
  constructor
  · have m := Total.pair (Total.fst.comp hf) .snd
    refine ⟨_,.comp (.total m) k,fun s p x y v => ?_⟩
    change DataMain.tree.run s (f p) x y v ↔ _
    rw [e]
    simp only [Action,l,r,exists_eq_left']
  · refine ⟨_,t.comp hg,fun P w => ?_⟩
    obtain ⟨a,q⟩ := h _ w
    refine ⟨a,fun s p x y v => ?_⟩
    change DataMain.tree.run s (f (g (u (cell a p)))) x y v ↔ _
    rw [right]
    exact q ..

theorem absorbed {f g : X → X} (hf : Total f) (hg : Total g) (right : ∀ x, f (g x) = x) :
    ∃ u : Iso (machine f) T, Total (fun z => u.toHom.code z) ∧
      Total (fun z => u.invHom.code z) ∧ ∀ s, u.toHom.state s = s :=
  DataMain.effective_iso (serial f) (DataPad.pad (acceptable hf hg right))

/-- Discard the right half of *every* nonempty program before
    executing it. As an argument or return value it stays intact. -/
theorem discard : UniversalHarness.Complete (machine l) ∧
    ¬ Function.Injective l ∧ ¬ (machine l).run nil save save save save ∧
    T.run nil save save save save := by
  obtain ⟨u,_⟩ := absorbed Total.fst (Total.pair .copy (.lit nil)) (fun _ => rfl)
  refine ⟨UniversalIso.invariant u UniversalIso.reference,?_,?_,Use.save⟩
  · intro inj
    have h : nil = cell nil nil := inj rfl
    cases h
  · intro h
    change Use nil .cons save save save at h
    cases h

/-- The left-child evaluator keeps the initial state on this call.
    Fixing the code of `save` would force the reference evaluator to do the same. -/
theorem moves_save (i : Iso (machine l) T) : i.toHom.code save ≠ save := by
  intro fixed
  have h : (machine l).run nil save save (cell save nil) nil := Use.cons
  have h' := i.toHom.run h
  have base : i.toHom.state nil = nil := i.toHom.start
  rw [base, fixed] at h'
  exact X.noConfusion (T.det h' (show T.run nil save save save save from Use.save)).2

end HarnessLisp.UniversalRedundancy
