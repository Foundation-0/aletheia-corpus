import HarnessLisp.DataCriterion

/-! A single-machine formulation with internal partial evaluation.
    Only the independent language of first-order computations is used.
    In particular the running program need not be a syntax tree in
    the machine's native representation. -/
namespace HarnessLisp.DataInternal
open Unmarked DataFlow RichTree RichTree.X

/-- Every partial state transformer in the data language can be run.
    The choice of code need not be uniform in the transformer. -/
def Full (R : Run) :=
  ∀ F, Program F → ∃ p, ∀ s x y t, R s p x y t ↔ F (cell s x) (cell y t)

def Sufficient (M : System) :=
  ∃ a : DataModel.Format M, Computed a.run ∧ Full a.run ∧ Binds a.run

variable {R : Run}

theorem effective (h : Computed R) : Effective R := by
  obtain ⟨b,e⟩ := h
  exact ⟨_,.base b,e⟩

theorem extraction (h : Computed R) (k : Binds R) :
    ∃ bind, Total bind ∧ ∀ p a s x y t,
      R s (bind (cell p a)) x y t ↔ R s p (cell a x) y t := by
  obtain ⟨b,e⟩ := h
  obtain ⟨q,g⟩ := k
  let value p a := Classical.choose (g p a)
  let last p a := Classical.choose (Classical.choose_spec (g p a))
  have ok p a : R nil q (cell p a) (value p a) (last p a) ∧
      ∀ s x y t, R s (value p a) x y t ↔ R s p (cell a x) y t :=
    Classical.choose_spec (Classical.choose_spec (g p a))
  have code : Total (fun z => cell (value (l z) (r z)) (last (l z) (r z))) :=
    .circuit b (.pair (.lit q) (.pair (.lit nil) (.pair .fst .snd)))
      (fun z => (e ..).mp (ok (l z) (r z)).1)
  exact ⟨_,code.comp .fst,fun p a => (ok p a).2⟩

/-- A parameterized data computation can receive its parameter
    as part of its ordinary argument, then specialize internally. -/
theorem acceptable (h : Computed R) (full : Full R) (k : Binds R) :
    DataCriterion.Acceptable R := by
  obtain ⟨bind,b,law⟩ := extraction h k
  refine ⟨effective h,_,b,?_⟩
  intro F f
  have route := Total.pair (Total.snd.comp .fst) (.pair .fst (.comp .snd .snd))
  obtain ⟨p,rule⟩ := full _ (Program.comp (.total route) f)
  refine ⟨p,fun s z x y t => ?_⟩
  rw [law,rule]
  simp only [l,r,exists_eq_left',Action]

theorem full (h : DataCriterion.Universal R) : Full R := by
  obtain ⟨u,_,spec⟩ := h
  intro F f
  obtain ⟨k,m⟩ := spec _ (Program.comp (.total .snd) f)
  refine ⟨u (cell k nil),fun s x y t => ?_⟩
  rw [m]
  simp only [Action,r,exists_eq_left']

/-- Any effective, uniformly programmable evaluator can itself
    construct an internal parameter binder. -/
theorem binds (h : DataCriterion.Acceptable R) : Binds R := by
  have f := full h.2
  obtain ⟨⟨F,b,e⟩,u,t,k⟩ := h
  have route := Total.pair (Total.fst.comp .fst)
    (.pair (.comp .snd .fst) (.pair (.comp .fst .snd) (.comp .snd .snd)))
  obtain ⟨m,rules⟩ := k _ (.comp (.total route) b)
  have make := (Total.pair (.lit m) .snd).comp t
  obtain ⟨q,ok⟩ := f _ (.total (.pair make .fst))
  refine ⟨q,fun p a => ⟨u (cell m (cell p a)),nil,(ok ..).mpr rfl,?_⟩⟩
  intro s x y w
  rw [rules,e]
  simp only [Action,l,r,exists_eq_left']

end HarnessLisp.DataInternal
