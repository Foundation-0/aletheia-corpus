import Foundations.FixedPair

/-! A finite list of operations suffices to construct each element
of a section. Each instruction requires uniqueness of its output
inside the interpreting transitive model. -/
namespace UniversalDet.Foundations.Names
noncomputable section
open ZFSet Search.Code OrdinalDefinition Construct Join
variable {ι : Type}

def testOp : Operation := fun M n X i F y => tag M n X i F y

def extractOp : Operation := fun M X A p i y =>
  ∀ z ∈ M, z ∈ y ↔ z ∈ X ∧ Extract A p i z

def baseOp : Operation := fun M C _ _ _ y => Berkeley.Base M C y

def stageOp : Operation := fun M X F i _ y => Layer M X F i y

theorem code_test : Code testOp := by intro ι i j k l y; unfold testOp tag Table; firstOrder

theorem code_extract : Code extractOp := by
  intro ι i j k l y
  unfold extractOp Extract
  firstOrder

theorem code_base_op : Code baseOp := fun i _ _ _ y => Berkeley.code_base i y

theorem code_stage_op : Code stageOp := fun i j k _ y => layer_code i j k y

def action (u : Z) : Operation := fun M a b c d y =>
  (Numeral 0 u ∧ addOp M a b c d y) ∨
  (Numeral 1 u ∧ eqOp M a b c d y) ∨
  (Numeral 2 u ∧ memOp M a b c d y) ∨
  (Numeral 3 u ∧ negOp M a b c d y) ∨
  (Numeral 4 u ∧ bothOp M a b c d y) ∨
  (Numeral 5 u ∧ someOp M a b c d y) ∨
  (Numeral 6 u ∧ testOp M a b c d y) ∨
  (Numeral 7 u ∧ extractOp M a b c d y) ∨
  (Numeral 8 u ∧ baseOp M a b c d y) ∨
  (Numeral 9 u ∧ stageOp M a b c d y)

theorem action_code (u a b c d y : ι) :
    Expressible (fun W v => action (v u) W (v a) (v b) (v c) (v d) (v y)) := by
  unfold action
  apply Expressible.disj ((numeral_code 0 u).conj (code_add a b c d y))
  apply Expressible.disj ((numeral_code 1 u).conj (code_eq a b c d y))
  apply Expressible.disj ((numeral_code 2 u).conj (code_mem a b c d y))
  apply Expressible.disj ((numeral_code 3 u).conj (code_neg a b c d y))
  apply Expressible.disj ((numeral_code 4 u).conj (code_both a b c d y))
  apply Expressible.disj ((numeral_code 5 u).conj (code_some a b c d y))
  apply Expressible.disj ((numeral_code 6 u).conj (code_test a b c d y))
  apply Expressible.disj ((numeral_code 7 u).conj (code_extract a b c d y))
  apply Expressible.disj ((numeral_code 8 u).conj (code_base_op a b c d y))
  exact (numeral_code _ _).conj (code_stage_op _ _ _ _ _)

theorem only_action (u a b c d y : ι) :
    Expressible (fun W v => only (action (v u)) W (v a) (v b) (v c) (v d) (v y)) := by
  unfold only
  apply Expressible.conj (action_code _ _ _ _ _ _)
  apply Expressible.univ
  apply Expressible.impl (action_code _ _ _ _ _ _)
  firstOrder

theorem act_addOp : action (natZ 0) = addOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

theorem act_eqOp : action (natZ 1) = eqOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

theorem act_memOp : action (natZ 2) = memOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

theorem act_negOp : action (natZ 3) = negOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

theorem act_bothOp : action (natZ 4) = bothOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

theorem act_someOp : action (natZ 5) = someOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

theorem act_testOp : action (natZ 6) = testOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

theorem act_extractOp : action (natZ 7) = extractOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

theorem act_baseOp : action (natZ 8) = baseOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

theorem act_stageOp : action (natZ 9) = stageOp := by
  funext M a b c d y
  simp [action,numeral_iff,natZ_inj]

end
end UniversalDet.Foundations.Names
