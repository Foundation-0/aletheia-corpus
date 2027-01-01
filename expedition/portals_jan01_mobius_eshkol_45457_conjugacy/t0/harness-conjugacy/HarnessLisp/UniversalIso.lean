import HarnessLisp.UniformHarness
import HarnessLisp.DataInternal
import HarnessLisp.DataPad
import HarnessLisp.DataMain

/-! Single-system classification with explicit program specialization. -/
namespace HarnessLisp.UniversalIso
open UniversalHarness Unmarked DataInternal RichTree RichTree.X Recovery

variable {R : DataFlow.Run} {M N : System}

theorem computed : Computed DataMain.tree.run :=
  ⟨FlowEval.evaluator,fun s p x y t => (FlowEval.exact_run p s x y t).symm⟩

theorem acceptable_T : DataCriterion.Acceptable DataMain.tree.run :=
  DataCriterion.erase DataMain.complete

/-- The single language of recursive circuits already covers the
    intermediate data operations used in the routing construction.
    Compilation to the concrete reference and re-interpretation by
    a circuit provide a witnessed normal form for each transformer. -/
theorem normal {F} (p : DataFlow.Program F) :
    ∃ (b : Flow.C) (a : X), ∀ s x y t,
      Flow.Executes b a s x y t ↔ F (cell s x) (cell y t) := by
  obtain ⟨a,k⟩ := full acceptable_T.2 _ p
  exact ⟨FlowEval.evaluator,a,fun s x y t => (FlowEval.exact_run a s x y t).trans (k ..)⟩

theorem full_of_covers (h : Covers R) : Full R := by
  intro F f
  obtain ⟨b,a,g⟩ := normal f
  obtain ⟨p,w⟩ := h b a
  exact ⟨p,fun s x y t => (w ..).trans (g ..)⟩

theorem covers (h : DataCriterion.Universal R) : Covers R := by
  obtain ⟨make,_,k⟩ := h
  intro b a
  obtain ⟨m,g⟩ := k _ (.base b)
  exact ⟨make (cell m a),fun s x y t => g ..⟩

theorem conditions (h : Computed R) :
    (Covers R ∧ Binds R) ↔ DataCriterion.Acceptable R :=
  ⟨fun k => acceptable h (full_of_covers k.1) k.2,fun k => ⟨covers k.2,binds k⟩⟩

theorem uniform : (Computed R ∧ Covers R ∧ Binds R) ↔ Uniform R := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨_,u,t,q⟩ := (conditions h).mp k
    refine ⟨h,u,t,fun b => ?_⟩
    obtain ⟨m,e⟩ := q _ (.base b)
    exact ⟨m,fun a s x y t => e ..⟩
  · rintro ⟨h,make,t,k⟩
    have c : Covers R := by
      intro b a
      obtain ⟨m,e⟩ := k b
      exact ⟨make (cell m a),e a⟩
    obtain ⟨m,g⟩ := k FlowEval.evaluator
    have compiled := DataMain.universal
    have spec : DataCriterion.Specializes R
        (fun z => make (cell m (DataField.field.pack (DataFlow.l z) (DataFlow.r z)))) := by
      intro H p
      obtain ⟨a,rules⟩ := compiled H p
      refine ⟨a,fun s d x y v => ?_⟩
      exact (g _ s x y v).trans ((FlowEval.exact_run _ _ _ _ _).trans (rules s d x y v))
    have u := (DataFlow.Total.pair (.lit m) DataField.field.make).comp t
    exact ⟨h,c,binds ⟨effective h,_,u,spec⟩⟩

theorem reference : Complete T :=
  ⟨DataMain.tree,computed,(conditions computed).mpr acceptable_T⟩

theorem strengthen (h : Complete M) : DataModel.Sufficient M := by
  obtain ⟨a,g,k⟩ := h
  exact ⟨a,DataPad.pad ((conditions g).mp k)⟩

theorem invariant (f : Iso M N) (h : Complete N) : Complete M := by
  obtain ⟨a,k⟩ := h
  exact ⟨DataModel.pull f a,(DataModel.pull_run f a).symm ▸ k⟩

theorem categorical (m : Complete M) (n : Complete N) : Nonempty (Iso M N) :=
  DataModel.categorical (strengthen m) (strengthen n)

/-- Every complete Harness is isomorphic to the reference software
    Lisp machine. The original unmarked system is preserved in full. -/
theorem necessity (h : Complete M) : Nonempty (Iso M T) := categorical h reference

theorem characterization : Complete M ↔ Nonempty (Iso M T) :=
  ⟨necessity,fun ⟨f⟩ => invariant f reference⟩

theorem no_roles : Programmable M ↔ Complete M := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,uniform.mpr h⟩
  · rintro ⟨a,h⟩
    exact ⟨a,uniform.mp h⟩

theorem programmable_iff : Programmable M ↔ Nonempty (Iso M T) :=
  no_roles.trans characterization

theorem effective_iso (a : DataModel.Format M) (h : Computed a.run)
    (c : Covers a.run) (b : Binds a.run) :
    ∃ f : Iso M T, DataFlow.Total (fun z => f.toHom.code (a.obj z)) ∧
      DataFlow.Total (fun z => a.val (f.invHom.code z)) ∧ (∀ s, f.toHom.state s = a.put s) :=
  DataMain.effective_iso a (DataPad.pad ((conditions h).mp ⟨c,b⟩))

end HarnessLisp.UniversalIso
