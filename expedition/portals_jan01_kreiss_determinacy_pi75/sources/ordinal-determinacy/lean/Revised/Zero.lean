import Expanded.Outer

/-! Realization of the zero Mitchell rank, then multiplicity at
that rank in the very same restoration and with the same tests
that apply to every realized trace and rank. -/
namespace UniversalDet.Revised.Zero
noncomputable section
open ZFSet Forcing Iteration Search.Code TA Boundary MitchellChoice
open MitchellChoice.Descent Cutoffs Integration Expanded
variable {D K W G I T A U : Z} {Ω : Cardinal.{0}} {κ : Ord}

/-- If there is a normal measure on I, there is one of Mitchell rank
zero. All ranks are taken in W. -/
theorem least (w : ModelsZFC W) (hi : I ∈ W) (o : I.IsOrdinal)
    (h : ∃ U, OrdNormal W I U) :
    ∃ V, OrdNormal W I V ∧ AtRank W I V ∅ ∧
      ¬ ∃ U, OrdNormal W I U ∧ Mitchell W I U V := by
  obtain ⟨U,u⟩ := h
  obtain ⟨r,_,_,a⟩ := Descent.existence w hi o u
  obtain ⟨b,⟨V,v,y⟩,low⟩ := ZFSet.mem_wf.has_min
    {t : Z | ∃ X, OrdNormal W I X ∧ AtRank W I X t} ⟨r,U,u,a⟩
  have no : ¬∃ X, OrdNormal W I X ∧ Mitchell W I X V := by
    rintro ⟨X,x,l⟩
    obtain ⟨c,_,_,p⟩ := Descent.existence w hi o x
    exact low c ⟨X,x,p⟩ (Descent.increase w.1 hi o x v p y l)
  have e : b = ∅ := by
    ext x
    rw [Descent.recursion w.1 hi o v y]
    exact iff_of_false (fun ⟨X,hX,p,_⟩ => no ⟨X,hX,p⟩) (notMem_empty _)
  exact ⟨V,v,e ▸ y,no⟩

theorem realized (w : ModelsZFC W) (h : Measurable W κ) :
    ∃ U, OrdNormal W κ.toZFSet U ∧ AtRank W κ.toZFSet U ∅ := by
  obtain ⟨U,u,e,_⟩ := least w h.2.1.1 (isOrdinal_toZFSet _) (Normalize.normal w h)
  exact ⟨U,u,e⟩

/-- An actual internal injection from the W power set of I. Its
values all have the specified trace in D and rank zero in W. -/
def Multiplicity (D W I T : Z) :=
  let B := Descent.family W I (powers D I) T ∅
  Expanded.Trace D I T ∧ B ∈ W ∧
    (∀ U, U ∈ B ↔ OrdNormal W I U ∧ U ∩ powers D I = T ∧ AtRank W I U ∅) ∧
    (∀ U ∈ B, ∀ V ∈ B, ¬ Mitchell W I U V ∧ (U ≠ V → ¬ Boundary.Square W I I U V)) ∧
    ∃ f ∈ W, IsFunc (powers W I) B f ∧ Bounds.Injects (powers W I) B f

theorem multiplicity (u : Fiber D W I A T ∅) : Multiplicity D W I T := by
  obtain ⟨tr,_,_,d,_,mem,anti,patterns,_⟩ := u
  obtain ⟨f,hf,fn,inj,_⟩ := patterns.2
  exact ⟨tr,d.1,mem,anti,_,hf,fn,inj⟩

/-- Keep the pattern witnesses together. The final existential
picks just one trace realizing rank zero. It imposes no requirement
on the inner Mitchell rank of this trace. -/
def At (a : Actual D W G) (κ : Ord) :=
  let I := κ.toZFSet
  WellOrdered (OrdNormal D I) (Mitchell D I) ∧
    ∃ i ≤ κ, ∃ M g, ∃ A ∈ W, IsFunc I (powers W I) A ∧ Tests a κ i M g A ∧
      Named.OneSequence W I A ∧ AllFamilies D M W I A ∧ Full D W I A ∧
      (∀ T α, Realized D W I T α → Three D W I A T α κ) ∧
      ∃ T ∈ D, Realized D W I T ∅ ∧ Three D W I A T ∅ κ ∧ Multiplicity D W I T

theorem from_outside {a : Actual D W G} (w : ModelsZFC W) (x : Outside a)
    (h : Measurable W κ) : At a κ := by
  obtain ⟨U,u,r⟩ := realized w h
  obtain ⟨i,l,M,g,A,hA,seq,t,one,all,full,e⟩ := x.tests _ h
  have z : Realized D W κ.toZFSet (U ∩ powers D κ.toZFSet) ∅ := ⟨U,u,rfl,r⟩
  have c := e _ _ z
  exact ⟨(x.each _ h).1.1,i,l,M,g,A,hA,seq,t,one,all,full,e,_,c.2.1.1,z,c,
    multiplicity (full.1 _ _ z)⟩

/-- The rank-zero consequence of Theorem G at every measurable
cardinal of this particular W. -/
theorem each (j : Joint Ω D K W) (a : Actual D W G) (κ : Ord) (h : Measurable W κ) :
    At a κ :=
  from_outside j.zfc (outside j a) h

/-- The exterior rank-zero family is a full fiber, including all
normal measures of the specified trace at that rank. -/
theorem at_zero (j : Joint Ω D K W) (a : Actual D W G) (h : Measurable W κ) :
    ∃ T ∈ D, Realized D W κ.toZFSet T ∅ ∧ Multiplicity D W κ.toZFSet T := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,T,t,u,_,r⟩ := each j a κ h
  exact ⟨T,t,u,r⟩

example (w : ModelsZFC W) (h : Measurable W κ) :
    ∃ U, OrdNormal W κ.toZFSet U ∧ AtRank W κ.toZFSet U (0 : Ord).toZFSet := by
  simpa using realized w h

example (j : Joint Ω D K W) (a : Actual D W G) (κ : Ord) (h : Measurable W κ) :
    let I := κ.toZFSet
    WellOrdered (OrdNormal D I) (Mitchell D I) ∧
      ∃ i ≤ κ, ∃ M g, ∃ A ∈ W, IsFunc I (powers W I) A ∧ Tests a κ i M g A ∧
        Named.OneSequence W I A ∧ AllFamilies D M W I A ∧ Full D W I A ∧
        (∀ T α, Realized D W I T α → Three D W I A T α κ) ∧
        ∃ T ∈ D, Realized D W I T ∅ ∧ Three D W I A T ∅ κ ∧ Multiplicity D W I T :=
  each j a κ h

example (j : Joint Ω D K W) (a : Actual D W G) (h : Measurable W κ) :
    let I := κ.toZFSet
    ∃ T ∈ D,
      (∃ U, OrdNormal W I U ∧ U ∩ powers D I = T ∧ AtRank W I U ∅) ∧
      let B := Descent.family W I (powers D I) T ∅
      Expanded.Trace D I T ∧ B ∈ W ∧
        (∀ U, U ∈ B ↔ OrdNormal W I U ∧ U ∩ powers D I = T ∧ AtRank W I U ∅) ∧
        (∀ U ∈ B, ∀ V ∈ B, ¬ Mitchell W I U V ∧ (U ≠ V → ¬ Boundary.Square W I I U V)) ∧
        ∃ f ∈ W, IsFunc (powers W I) B f ∧ Bounds.Injects (powers W I) B f :=
  at_zero j a h

end
end UniversalDet.Revised.Zero
