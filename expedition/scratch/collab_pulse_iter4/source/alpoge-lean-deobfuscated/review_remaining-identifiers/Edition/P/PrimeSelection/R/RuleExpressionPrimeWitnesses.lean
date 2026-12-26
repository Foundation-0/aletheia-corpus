/- Reading edition
Collect the finitely many expressions in the rules. The same prime p approximates them
all, so a common error bound transfers each weighted inequality to the residue model.
-/

import P.PrimeSelection.L.LiftBoundReductionStatements
import P.PrimeSelection.P.PrimeSelectionWithLatticeApproximation
import P.ExplicitBounds.N.NormalizedRulePieceHeight
import P.ExplicitBounds.R.RuleRelationApproximation
import P.ExplicitBounds.R.RealizationCostEstimates
import P.ExplicitBounds.E.ExplicitCombinedErrorEstimate

noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory E
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem sum_map_le_add_length_mul {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem le_sum_of_mem2 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (le_sum_of_mem2 l x hx).trans (Nat.le_add_left _ _)

private theorem sum_map_nat_mono {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sum_map_nat_mono c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem sum_flatMap_le_sum_map {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sum_flatMap_le_sum_map g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem sum_map_mul_right2 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

def ruleExpressions (T : RuleSystem) (vertexWeight : T.V → ℝ) (s : InfiniteDepthScaling) : List (LatticeExpression (LiftedConstraints.TaggedStageDatum T)) := T.rules.flatMap fun r =>
  LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) :: (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false f.P, LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T : RuleSystem} {vertexWeight : T.V → ℝ} {s : InfiniteDepthScaling} {m : ℕ}

theorem rule_atom_within_bounds (h : LiftedConstraints.satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ vertexWeight r.z ∧ vertexWeight r.z ≤ T.k) {r : SelectionRule T.ι T.V}
    (hr : r ∈ T.rules) : (Constraint.t r.z r.T (vertexWeight r.z) : Constraint T.ι T.V).withinBounds T.k :=
  ⟨(show (Constraint.t r.z r.T r.θ : Constraint T.ι T.V).withinBounds T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem rule_expressions_bounds_and_mem (h : LiftedConstraints.satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ vertexWeight r.z ∧ vertexWeight r.z ≤ T.k) :
    (∀ x ∈ ruleExpressions T vertexWeight s, x.everyAtom (LiftedConstraints.TaggedStageDatum.withinBounds T m) ∧ atomCount x ≤ 35 * m ^ 3) ∧
    ((ruleExpressions T vertexWeight s).map atomCount).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ∈ ruleExpressions T vertexWeight s ∧
      (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false (r.K T.o)) ∈ ruleExpressions T vertexWeight s ∧
      ∀ f ∈ r.pl, (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false f.P) ∈ ruleExpressions T vertexWeight s ∧
        (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ ruleExpressions T vertexWeight s := by
  have hk : T.k ≤ m := h.k
  have hDiagonalAtomsBounded : ∀ r ∈ T.rules, (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)).everyAtom (LiftedConstraints.TaggedStageDatum.withinBounds T m) := fun r hr =>
    (ArithBounds.LatticeRealization.true_lift_t_atoms_valid T s m (standing_assumptions_of_compatible h) r.z r.T _ (rule_atom_within_bounds h hl hr)).mono fun _ ha => ha.1
  have hKAtomsBounded : ∀ r ∈ T.rules, (LiftedConstraints.up T s false (r.K T.o)).everyAtom (LiftedConstraints.TaggedStageDatum.withinBounds T m) := fun r hr =>
    (ArithBounds.LatticeRealization.false_lift_atoms_valid T s m (standing_assumptions_of_compatible h) _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hFactorAtomsBounded : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (LiftedConstraints.up T s false f.P).everyAtom (LiftedConstraints.TaggedStageDatum.withinBounds T m) := fun r hr f hf =>
    (ArithBounds.LatticeRealization.false_lift_atoms_valid T s m (standing_assumptions_of_compatible h) _ ((ArithBounds.LatticeRealization.rule_K_atomCount_and_piece_bounds T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hThetaAtomsBounded : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (LiftedConstraints.up T s true (.atom (.t r.z {f.ϖ} r.θ))).everyAtom (LiftedConstraints.TaggedStageDatum.withinBounds T m) := fun r hr f hf =>
    (ArithBounds.LatticeRealization.true_lift_t_atoms_valid T s m (standing_assumptions_of_compatible h) r.z {f.ϖ} r.θ ((ArithBounds.LatticeRealization.rule_bounds_of_valid T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hExprAtomsBounded : ∀ x ∈ ruleExpressions T vertexWeight s, x.everyAtom (LiftedConstraints.TaggedStageDatum.withinBounds T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hDiagonalAtomsBounded r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hDiagonalAtomsBounded r hr, hKAtomsBounded r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hDiagonalAtomsBounded r hr, hFactorAtomsBounded r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hDiagonalAtomsBounded r hr, hThetaAtomsBounded r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hUpAtomCountLe : ∀ (b : Bool) x, atomCount (LiftedConstraints.up T s b x) ≤ c * atomCount x := fun b x => ArithBounds.LatticeRealization.atomCount_lifted_expression_le T s m (standing_assumptions_of_compatible h) b x
  have hRuleAtomSumLe : ∀ r ∈ T.rules,
      ((LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) :: (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false f.P, LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          atomCount).sum ≤ c * (3 * atomCount (r.K T.o)) := by
    intro r hr
    have hS1 : atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)) ≤ c := by simpa [ruleThresholdAtom, atomCount] using hUpAtomCountLe true (ruleThresholdAtom vertexWeight r)
    have hK := hUpAtomCountLe false (r.K T.o)
    have hPiecesAtomSumLe : ((r.pl.flatMap fun f =>
        [LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false f.P, LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          atomCount).sum ≤ (r.pl.map fun f => c * (atomCount f.P + 1 + 1 + 1)).sum := by
      refine sum_flatMap_le_sum_map _ _ _ r.pl fun f _ => ?_
      have h1 := hUpAtomCountLe false f.P
      have h2 : atomCount (LiftedConstraints.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [atomCount] using hUpAtomCountLe true (.atom (.t r.z {f.ϖ} r.θ))
      show atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)) + atomCount (LiftedConstraints.up T s false f.P) +
        (atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)) + atomCount (LiftedConstraints.up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have hAtomCount2 := (ArithBounds.LatticeRealization.rule_K_atomCount_and_piece_bounds T h.wf r hr).1
    have htwo : (r.pl.map fun f => atomCount f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (atomCount f.P + 1)).sum :=
      sum_map_nat_mono _ _ r.pl fun f _ => by
        have := AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.one_le_atomCount f.P
        omega
    rw [List.sum_map_mul_left] at hPiecesAtomSumLe htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * atomCount (r.K T.o) = c + c * (r.pl.map fun f => atomCount f.P + 1).sum := by rw [hAtomCount2]; ring
    have e0 : atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false (r.K T.o)) =
        atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)) + atomCount (LiftedConstraints.up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have hSumAtomCountLe : ((ruleExpressions T vertexWeight s).map atomCount).sum ≤ 35 * m ^ 3 := by
    have h1 := sum_flatMap_le_sum_map _ atomCount (fun r => c * (3 * atomCount (r.K T.o))) T.rules hRuleAtomSumLe
    have h2 : (T.rules.map fun r => c * (3 * atomCount (r.K T.o))).sum = c * 3 * (T.rules.map fun r => atomCount (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((ruleExpressions T vertexWeight s).map atomCount).sum ≤ c * 3 * (T.rules.map fun r => atomCount (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hExprAtomsBounded x hx, (le_sum_of_mem2 _ _ (List.mem_map_of_mem hx)).trans hSumAtomCountLe⟩, hSumAtomCountLe, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) :: (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s false f.P, LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r) ⊓ LiftedConstraints.up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ ruleExpressions T vertexWeight s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

section
variable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : LiftedConstraints.LatticeModel2 T s m dp w ε)

theorem pieceDiscrepancy_le_piece_rel (hH : LiftedConstraints.satisfiesStageHypotheses T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : SelectionRule T.ι T.V} (hr : r ∈ T.rules)
    {f : RulePiece T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.pieceDiscrepancy r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (ValuedLattice.rel S (L.ev T false f.P) +
      ValuedLattice.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set thetaEval := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hFactors⟩ := ArithBounds.LatticeRealization.rule_K_atomCount_and_piece_bounds T hH.wf r hr
  obtain ⟨hWithinBounds, hAtomBound⟩ := hFactors f hf
  have hAtomCountLe : atomCount f.P ≤ T.k := ((ArithBounds.LatticeRealization.rule_bounds_of_valid T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hUpFactorBounds := ArithBounds.LatticeRealization.false_lift_atoms_valid T s m (standing_assumptions_of_compatible hH) f.P hWithinBounds
  have hUpShiftedAtomBounds := ArithBounds.LatticeRealization.false_lift_atoms_valid T s m (standing_assumptions_of_compatible hH) (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hAtomBound, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have hAtomCount2 : atomCount (LiftedConstraints.up T s false f.P) + atomCount (LiftedConstraints.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := ArithBounds.LatticeRealization.atomCount_lifted_expression_le T s m (standing_assumptions_of_compatible hH) false f.P
    have h2 := ArithBounds.LatticeRealization.atomCount_lifted_expression_le T s m (standing_assumptions_of_compatible hH) false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : atomCount (LatticeExpression.atom (Constraint.t T.o {f.ϖ} (f.g + r.θ)) : LatticeExpression (Constraint T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * atomCount f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hAtomCountLe.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * atomCount f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.pieceDiscrepancy_triangle r hr f hf S (P ⊓ O) K
  have e2 := L.rel_bound r hr f hf (P ⊓ O) K
  have hInfLeK : P ⊓ O ≤ K := (ArithBounds.LatticeRealization.rule_terms_le_eval_up_K T s L.val r).2 f hf
  rw [show ValuedLattice.rel (P ⊓ O) K = 0 by simp [ValuedLattice.rel, inf_eq_left.mpr hInfLeK], mul_zero] at e2
  have hFactorPairEstimate := L.inf_bound r hr f hf (LiftedConstraints.up T s false f.P) (LiftedConstraints.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have hAuxOEstimate := L.pieceDiscrepancy_triangle r hr f hf S thetaEval O
  have hPEstimate := L.rel_bound r hr f hf S P
  have hAuxEstimate := L.rel_bound r hr f hf S thetaEval
  have hPieceDiscrepancyLe : L.pieceDiscrepancy r f thetaEval O ≤ 7 * w * ε :=
    (toAlmostSuperadditive L).cost_tagged_atom_le (standing_assumptions_of_compatible hH) hε hw r hr f hf
  have hIoLe : L.io P O ≤ 3 * w * ε := (toAlmostSuperadditive L).pair_error_le_three_mul_width_mul_eps hε none _ _ hUpFactorBounds hUpShiftedAtomBounds hAtomCount2
  change L.pieceDiscrepancy r f S (P ⊓ O) ≤ L.pieceDiscrepancy r f S P + L.pieceDiscrepancy r f S O + L.io P O at hFactorPairEstimate
  change L.io P O ≤ 3 * w * ε at hIoLe
  change L.pieceDiscrepancy r f S K ≤ c * (ValuedLattice.rel S P + ValuedLattice.rel S thetaEval) + 10 * w * ε
  rw [mul_add]
  linarith

theorem weighted_rule_rel_le_sum (hH : LiftedConstraints.satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ vertexWeight r.z ∧ vertexWeight r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : SelectionRule T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false f.P) +
        ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, hRuleBound, -, -, hlen, -⟩ := ArithBounds.LatticeRealization.rule_bounds_of_valid T hH.wf T.k le_rfl r hr
  have hN := s.N_pos
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.hOneLeMulN
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hOneLeM : 1 ≤ m := by exact_mod_cast hm1
  have hKLeM := hH.k
  have hDiagonalAtomConditions : (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)).everyAtom (fun a => LiftedConstraints.TaggedStageDatum.withinBounds T m a ∧ LiftedConstraints.TaggedStageDatum.supportedAtVertex T (some r.z) a) :=
    ArithBounds.LatticeRealization.true_lift_t_atoms_valid T s m (standing_assumptions_of_compatible hH) r.z r.T _ (rule_atom_within_bounds hH hl hr)
  have hKAtomConditions : (LiftedConstraints.up T s false (r.K T.o)).everyAtom (fun a => LiftedConstraints.TaggedStageDatum.withinBounds T m a ∧ LiftedConstraints.TaggedStageDatum.supportedAtVertex T none a) :=
    ArithBounds.LatticeRealization.false_lift_atoms_valid T s m (standing_assumptions_of_compatible hH) (r.K T.o) (hH.wf.rule r hr).2.1
  have hDiagonalAtomCountLe : atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)) ≤ 7 * m ^ 2 := by
    have h1 : atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)) ≤ 7 * m ^ 2 * atomCount (ruleThresholdAtom vertexWeight r) :=
      ArithBounds.LatticeRealization.atomCount_lifted_expression_le T s m (standing_assumptions_of_compatible hH) true (ruleThresholdAtom vertexWeight r)
    simpa [ruleThresholdAtom, atomCount] using h1
  have hKAtomCountLe : atomCount (LiftedConstraints.up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := ArithBounds.LatticeRealization.atomCount_lifted_expression_le T s m (standing_assumptions_of_compatible hH) false (r.K T.o)
    have h2 : atomCount (r.K T.o) ≤ m := hRuleBound.trans hKLeM
    calc atomCount (LiftedConstraints.up T s false (r.K T.o)) ≤ 7 * m ^ 2 * atomCount (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hSqLeCube : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hOneLeM (by norm_num)
  have hAtomCount2 : atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)) + atomCount (LiftedConstraints.up T s false (r.K T.o)) ≤ w := by omega
  have hEvalSupInf : ((LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)).eval L.val ⊔ (LiftedConstraints.up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.InfiniteDepthScaling.weightCutTest T.dep s r.ω r.γ) ≤ (LiftedConstraints.up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.InfiniteDepthScaling.M T.dep s : LatticeExpression (LiftedConstraints.TaggedStageDatum T)).eval L.val ⊓ L.val (G.InfiniteDepthScaling.weightCutTest T.dep s r.ω r.γ)) ⊔
        (G.InfiniteDepthScaling.baseLatticeExpr T.dep s : LatticeExpression (LiftedConstraints.TaggedStageDatum T)).eval L.val ≤ (LiftedConstraints.up T s false (r.K T.o)).eval L.val :=
      (ArithBounds.LatticeRealization.rule_terms_le_eval_up_K T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (ArithBounds.LatticeRealization.eval_up_le_eval_M T s L.val true (ruleThresholdAtom vertexWeight r)) (ArithBounds.LatticeRealization.eval_up_le_eval_M T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hWeightedSumDiff : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.pieceDiscrepancy r f (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (ruleThresholdAtom vertexWeight r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.liouville2 r hr _ _ (hDiagonalAtomConditions.mono fun _ h => h.1) (hKAtomConditions.mono fun _ h => h.1) (hDiagonalAtomConditions.mono fun _ h => h.2)
      (hKAtomConditions.mono fun _ h => h.2) hAtomCount2
      (fun β => (ArithBounds.LatticeRealization.eval_up_le_eval_M T s L.val true (ruleThresholdAtom vertexWeight r)).trans (ArithBounds.LatticeRealization.eval_M_le_single_t T s L.val β)) hEvalSupInf
  have hTS : -((3 * (atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (ruleThresholdAtom vertexWeight r)) :=
    (toAlmostSuperadditive L).slope_eval_lower_bound (some r.z) _ hDiagonalAtomConditions ((Nat.le_add_right _ _).trans hAtomCount2)
  have hTK : -((3 * (atomCount (LiftedConstraints.up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    (toAlmostSuperadditive L).slope_eval_lower_bound none _ hKAtomConditions ((Nat.le_add_left _ _).trans hAtomCount2)
  have hCastAtomCountSumLe : (atomCount (LiftedConstraints.up T s true (ruleThresholdAtom vertexWeight r)) : ℝ) + atomCount (LiftedConstraints.up T s false (r.K T.o)) ≤ w := by exact_mod_cast hAtomCount2
  have hNegPsiSumLe : -L.Ψ (some r.z) (L.ev T true (ruleThresholdAtom vertexWeight r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hCastAtomCountSumLe hε
    nlinarith
  have hSumPieceDiscrepancyLe : (r.pl.map fun f => L.pieceDiscrepancy r f (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false f.P) +
        ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sum_map_le_add_length_mul r.pl (fun f => L.pieceDiscrepancy r f (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false f.P) +
        ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := pieceDiscrepancy_le_piece_rel L hH hε hw hr hf (L.ev T true (ruleThresholdAtom vertexWeight r))
        linarith
    rwa [sum_map_mul_right2] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sum_map_mul_right2 _ _ _
  rw [hC] at hWeightedSumDiff
  have hCastLengthLeM : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans hKLeM
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hLengthMulErrorLe : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hCastLengthLeM hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have hCancelN : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, hCancelN]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

theorem abs_rel_sub_rel_le {𝒲 : List (LatticeExpression (LiftedConstraints.TaggedStageDatum T))} (hε : 0 ≤ ε) (hw : ∀ x ∈ 𝒲, atomCount x ≤ w) {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} (ζ : GrowthScaleModels.PrimePowerCombination W T.n) (σ : ℝ)
    (E : G.PairedCoordinateIndex T.dep → PrimeCoordinates.SampleDomain → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (hLiftBound5 : L.approximatesStageValues T 𝒲 ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : LatticeExpression (Constraint T.ι T.V)) (h₁ : LiftedConstraints.up T s b u ∈ 𝒲) (h₂ : (LiftedConstraints.up T s b u ⊓ LiftedConstraints.up T s b' u') ∈ 𝒲) :
    |ValuedLattice.rel (L.ev T b u) (L.ev T b' u') - ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' u) (G.evalConstraintExpr s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have hAtomCount2 : ∀ x ∈ 𝒲, (atomCount x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (hLiftBound5 _ h₁) (hAtomCount2 _ h₁)
  have e₂ := le_trans (hLiftBound5 _ h₂) (hAtomCount2 _ h₂)
  rw [ArithBounds.LatticeRealization.evalExpr_eq_eval_mapped_lift T s p W ζ σ E y' hy b u, ArithBounds.LatticeRealization.evalExpr_eq_eval_mapped_lift T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (ArithBounds.abs_rel_sub_le (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
end

theorem prime_witness_of_rule_approximation {Q : ℕ} {J : ℝ} (hH : LiftedConstraints.satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ vertexWeight r.z ∧ vertexWeight r.z ≤ T.k)
    (hJNonneg : 0 ≤ J) (hF : primeLatticeApproximation T s m Q J (ruleExpressions T vertexWeight s)) : goodPrimeLift T vertexWeight s m Q J := by
  have hT := hH.wf
  intro M hM hAvoidanceHeight
  obtain ⟨q, hq, hqAvoidsM, hqUpper, approximateAdmissibleCoordinates⟩ := hF M hM hAvoidanceHeight
  have hJPos : 0 < J := ArithBounds.pos_of_prime_le hq hJNonneg hqUpper
  refine ⟨q, hq, hqAvoidsM, hqUpper, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := approximateAdmissibleCoordinates y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hZetaAdmissible, hU, hMLeSigma, hSigmaCubeLeP, hStageApprox⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, hNotDvdProduct, hZetaAdmissible, hU, hMLeSigma, hSigmaCubeLeP, fun y' hy' => ?_⟩
  have h0 := ArithBounds.LatticeRealization.liftCongr_zero_at_origin T _ J q y e p y' hT hV hy'
  obtain ⟨hExprBounds, -, hmem⟩ := rule_expressions_bounds_and_mem hH hl
  have key := abs_rel_sub_rel_le L (by positivity) (fun x hx => (hExprBounds x hx).2) ζ σ E y' h0 (hStageApprox y' hy')
  have hNormalizedFactorHeights := ArithBounds.LatticeRealization.rule_piece_normalized_height_bounds T _ J q y e hT hJPos hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have hRuleRelIneq := weighted_rule_rel_le_sum L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, hRuleAuxBound, hRuleParamBound, hlen, hPieceBounds⟩ := ArithBounds.LatticeRealization.rule_bounds_of_valid T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ∧ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have hFactorEstimate := hNormalizedFactorHeights r hr f hf
    have h2' := hPieceBounds f hf
    refine ⟨mul_nonneg hFactorEstimate.1 h2'.1, ?_⟩
    have := mul_le_mul hFactorEstimate.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨hSumLower, hC⟩ := ArithBounds.list_sum_bounds r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := ArithBounds.weighted_ineq_transfer r.pl (fun f => ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J * f.g)
    (fun f => ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false f.P))
    (fun f => ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' (ruleThresholdAtom vertexWeight r)) (G.evalConstraintExpr s ζ E σ y' f.P))
    (fun f => ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' (ruleThresholdAtom vertexWeight r)) (G.evalConstraintExpr s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ValuedLattice.rel (L.ev T true (ruleThresholdAtom vertexWeight r)) (L.ev T false (r.K T.o)))
    (ValuedLattice.rel (G.evalConstraintExpr s ζ E σ y' (ruleThresholdAtom vertexWeight r)) (G.evalConstraintExpr s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) hRuleRelIneq
  have he := ArithBounds.LatticeRealization.combined_error_le_inv_m T.k m _ r.γ s.N hk hH.k hH.hOneLeMulN hSumLower hC hRuleAuxBound hRuleParamBound
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

theorem prime_witness_of_canonical_scale {A : ArithmeticModel} {d : DegreeTheory A} {S : ArithBounds.PrimeFrameData d T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : ArithBounds.PrimeFrameApproximation.CanonicalScaleConditions S b C J t (100 * m ^ 3)) (hH : LiftedConstraints.satisfiesStageHypotheses T s m) (hl : ∀ r ∈ T.rules, 0 ≤ vertexWeight r.z ∧ vertexWeight r.z ≤ T.k)
    (hJNonneg : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : goodPrimeLift T vertexWeight s m Q J :=
  have ok := rule_expressions_bounds_and_mem hH hl
  prime_witness_of_rule_approximation hH hl hJNonneg (prime_approx_of_canonical_scale pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)

end ArithmeticCore.PrimeBounds
