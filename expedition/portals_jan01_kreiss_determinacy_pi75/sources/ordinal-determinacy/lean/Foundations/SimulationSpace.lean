import Foundations.SimulationSound

/-! A fixed pair of internal power sets contains every finite assignment
and every truth table on the domain. -/
namespace UniversalDet.Foundations.Simulation
noncomputable section
open ZFSet OrdinalDefinition
variable {M D X W p A : Z} {n : ℕ}

def Space (M X : Z) := (prod omegaZ X).powerset ∩ M

def Capacity (M D X : Z) :=
  X ∈ D ∧ omegaZ ∈ D ∧ Space M X ∈ D ∧ (Space M X).powerset ∩ M ∈ D

theorem space (hp : p ∈ M) (u : IsFunc (natZ n) X p) : p ∈ Space M X := by
  refine mem_inter.mpr ⟨mem_powerset.mpr ?_,hp⟩
  intro z hz
  obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (u.1 hz)
  obtain ⟨k,_,rfl⟩ := natZ_cases hi
  exact pair_mem_prod.mpr ⟨natZ_in_omega k,hy⟩

theorem complete (m : ModelsZF M) (t : W.IsTransitive) (h : W ⊆ M)
    (hd : D ∈ M) (hs : Space M D ∈ W) (sub : X ⊆ D) : Complete W X := by
  have hem : (∅ : Z) ∈ Space M D :=
    mem_inter.mpr ⟨mem_powerset.mpr (fun _ k => (notMem_empty _ k).elim),m.empty⟩
  refine ⟨t _ hs hem,?_⟩
  intro n p hp u a ha
  have big : IsFunc (natZ n) D p := by
    apply isFunc_iff.mpr
    refine ⟨?_,(isFunc_iff.mp u).2.1,?_⟩
    · intro z hz
      obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (u.1 hz)
      exact pair_mem_prod.mpr ⟨hi,sub hy⟩
    intro i hi
    obtain ⟨y,hy,k⟩ := (isFunc_iff.mp u).2.2 _ hi
    exact ⟨_,sub hy,k⟩
  exact t _ hs (space (m.adjoin (m.ordered (natZ_mem m n) (m.trans _ hd (sub ha))) (h hp)) (extend big (sub ha)))

abbrev Rule := Z → Z → Z → Z → Prop
def op (R : Rule) : Operation := fun W n X B C A => Table W n X A (R X B C)

def RuleCode (R : Rule) := ∀ {ι : Type} (x b c p : ι),
  Expressible (fun _ v => R (v x) (v b) (v c) (v p))

theorem op_code {R : Rule} (code : RuleCode R) : Code (op R) := by
  intro ι i x b c a
  unfold op Table
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply code

theorem table_in {B C : Z} {R : Rule} (m : ModelsZF M) (d : D.IsTransitive)
    (cap : Capacity M D X) (sub : D ⊆ M)
    (code : RuleCode R) (hb : B ∈ M) (hc : C ∈ M) (n : ℕ) :
    ∃ A ∈ D, op R M (natZ n) X B C A := by
  let P := (Space M X).sep (IsFunc (natZ n) X)
  have hx := sub cap.1
  have hi := natZ_mem m n
  have hp : P ∈ M := (Expressible.mapping (α := Option (Fin 2)) (some 0) (some 1) none).sep
    m (sub cap.2.2.1) ![natZ n,X] (by intro i; fin_cases i; exact hi; exact hx)
  let A := P.sep (R X B C)
  have ha : A ∈ M := (code (ι := Option (Fin 3)) (some 0) (some 1) (some 2) none).sep
    m hp ![X,B,C] (by intro i; fin_cases i; exact hx; exact hb; exact hc)
  refine ⟨A,d _ cap.2.2.2 (mem_inter.mpr ⟨mem_powerset.mpr ?_,ha⟩),?_⟩
  · exact fun _ k => (mem_sep.mp (mem_sep.mp k).1).1
  intro p k
  exact ⟨fun h => ⟨(mem_sep.mp (mem_sep.mp h).1).2,(mem_sep.mp h).2⟩,
    fun h => mem_sep.mpr ⟨mem_sep.mpr ⟨space k h.1,h.1⟩,h.2⟩⟩

end
end UniversalDet.Foundations.Simulation
