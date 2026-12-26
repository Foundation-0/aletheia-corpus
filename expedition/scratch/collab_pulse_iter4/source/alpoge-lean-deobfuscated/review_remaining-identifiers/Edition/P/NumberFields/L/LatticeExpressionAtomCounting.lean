/- Reading edition
Lists the atoms of a lattice expression and bounds their number. With
Q = 100 m³ these counts control the signed digits, the number and
parameters of the rules, and the list of vertices needed to cover them.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.I.InfiniteDepthScalingLawAssembly
import P.Arithmetic.A.AtomCountsForLiftedRuleExpressionsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount one_le_atomCount)

namespace ExpressionAtomBound

private theorem length_le_sum_map_of_one_le {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := length_le_sum_map_of_one_le f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private def atomList {α : Type} : LatticeExpression α → List α
  | .atom a => [a]
  | .sup x y => atomList x ++ atomList y
  | .inf x y => atomList x ++ atomList y

private theorem indeterminate_values_length {α : Type} (x : LatticeExpression α) : (atomList x).length = atomCount x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [atomList, atomCount, ih, ih']
  | inf x y ih ih' => simp [atomList, atomCount, ih, ih']

private theorem forall_atoms_of_forall_values {α : Type} (q : α → Prop) (x : LatticeExpression α) :
    (∀ a ∈ atomList x, q a) → x.everyAtom q := by
  induction x with
  | atom a => intro h; exact h a (by simp [atomList])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [atomList, ha]),
      ih' fun a ha => h a (by simp [atomList, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [atomList, ha]),
      ih' fun a ha => h a (by simp [atomList, ha])⟩

end ExpressionAtomBound

open ExpressionAtomBound in
theorem expression_atom_bound_holds : auxiliaryLawsStatement := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hMLeQ : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hKLe : T.k ≤ K.Q := h.k.trans hMLeQ
  have hRulesLen : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => atomCount (r.K T.o)).sum :=
          length_le_sum_map_of_one_le _ _ fun r _ => one_le_atomCount _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have hSpec := (E.InfiniteDepthScaling.infinite_depth_scaling_laws.cmFieldPropertiesProof T s m h).2.1
  set vertexList : List T.V := ((E.LiftedConstraints.cmFieldPropertiesProof T s).flatMap fun x => (atomList x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with hComapSpec
  have hlen : vertexList.length ≤ K.Q := by
    have h1 : ((E.LiftedConstraints.cmFieldPropertiesProof T s).flatMap fun x => (atomList x).map fun i => i.y.1).length ≤
        35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.LiftedConstraints.cmFieldPropertiesProof T s).map fun x => ((atomList x).map fun i => i.y.1).length).sum
          = ((E.LiftedConstraints.cmFieldPropertiesProof T s).map atomCount).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, indeterminate_values_length]
        _ ≤ 35 * m ^ 3 := hSpec
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [hComapSpec, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans hMLeQ, fun r hr => ?_,
    vertexList, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (ArithmeticCore.G.SignedDigitExpansion T.dep) ≤ Fintype.card T.ι * T.n :=
          E.LiftedConstraints.card_signed_digit_expansion_le T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact hRulesLen.trans hMLeQ
  · have hRule := h.wf.rule r hr
    have hK := hRule.2.1
    unfold ArithmeticCore.Rule2.K at hK
    rw [LatticeExpression.everyAtom_supList] at hK
    have hc : (ArithmeticCore.Constraint.c r.ω r.γ : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k := ((LatticeExpression.everyAtom_atom _ _).1 hK.1).1
    have hS : (ArithmeticCore.Constraint.t r.z r.T r.θ : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k := by
      have h1 := hRule.1
      unfold ArithmeticCore.Rule2.S at h1
      exact (LatticeExpression.everyAtom_atom _ _).1 h1
    simp only [ArithmeticCore.Constraint.withinBounds] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hRuleAtF := hRule.2.2 f hf
    have ht : (ArithmeticCore.Constraint.t T.o {f.ϖ} (f.g + r.θ) : ArithmeticCore.Constraint T.ι T.V).withinBounds T.k :=
      (E.LiftedConstraints.rule_K_atomCount_and_piece_bounds2 T h.wf r hr).2 f hf |>.2
    simp only [ArithmeticCore.Constraint.withinBounds] at ht
    have hN : 0 < s.N := s.N_pos
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hKLe
      linarith [hS.2.1, ht.2.2]
    refine ⟨hRuleAtF.1, mul_nonneg hRuleAtF.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hRuleAtF.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine forall_atoms_of_forall_values _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
