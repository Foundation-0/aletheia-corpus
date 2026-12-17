/- Reading edition
Under StandingAssumptions, 0 ≤ ε, and 14m³ ≤ w, bounds AlmostSuperadditive.localDist
by 7wε on scaled atoms and from r.S to r.K T.o by two weighted rel terms plus 10wε.
-/

import P.ExplicitBounds.L.LiftedStageAtomValidity
import P.ExplicitBounds.L.LiftedRuleLatticeInequalities
import P.ExplicitBounds.R.RuleExpressionListBounds
import P.ExplicitBounds.L.LiftedConstraintAtomCounts
import P.ExplicitBounds.E.ExpressionSlopeAndPairBounds

noncomputable section

namespace ArithBounds.LatticeRealization
open AuxiliaryTheory ArithmeticCore
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

variable {T : ArithmeticCore.RuleSystem} {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem rel_eq_zero_of_le2 {𝔏 : Type} [Lattice 𝔏] [ValuedLattice 𝔏] {a b : 𝔏} (hab : a ≤ b) :
    ValuedLattice.rel a b = 0 := by
  simp [ValuedLattice.rel, inf_eq_left.mpr hab]

private theorem AlmostSuperadditive.cost_nonpos_of_le (L : AlmostSuperadditive T s m dp w ε)
    {r : ArithmeticCore.SelectionRule T.ι T.V} (hr : r ∈ T.rules) {f : ArithmeticCore.RulePiece T.ι T.V} (hf : f ∈
        r.pl)
    {S S' : L.carrier} (h : S ≤ S') : L.localDist r f S S' ≤ 0 := by
  simpa [rel_eq_zero_of_le2 h] using L.localDist_le_rel r hr f hf S S'

private theorem StandingAssumptions.one_le_m2 (h : StandingAssumptions T s m) : 1 ≤ m := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h1 := h.one_le_m_mul_N
  norm_num [h0] at h1

theorem AlmostSuperadditive.cost_tagged_atom_le (L : AlmostSuperadditive T s m dp w ε) (h : StandingAssumptions T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : ArithmeticCore.SelectionRule T.ι T.V) (hr : r ∈ T.rules)
    (f : ArithmeticCore.RulePiece T.ι T.V) (hf : f ∈ r.pl) :
    L.localDist r f (L.evalScaled T true (.atom (.t r.z {f.ϖ} r.θ)))
      (L.evalScaled T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w *
          ε := by
  have hm := h.one_le_m2
  have hwGe : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : LatticeExpression (StageAtom T) := G.InfiniteDepthScaling.M T.dep s
  set O : LatticeExpression (StageAtom T) := G.InfiniteDepthScaling.baseLatticeExpr T.dep s
  set Y : LatticeExpression (StageAtom T) := .atom (G.InfiniteDepthScaling.translatedWeightTest T.dep s ((r.z,
      true) : TaggedVertex T) {f.ϖ}
      r.θ)
  set Y' : LatticeExpression (StageAtom T) := .atom (G.InfiniteDepthScaling.translatedWeightTest T.dep s (0 :
      TaggedVertex T) {f.ϖ} (f.g +
      r.θ))
  have hValidY : ((M ⊓ Y) ⊔ O).everyAtom
      (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T (some r.z) a) :=
    true_lift_t_atoms_valid T s m h r.z {f.ϖ} r.θ
      ((rule_bounds_of_valid T h.valid2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hValidNone : ((M ⊓ Y') ⊔ O).everyAtom
      (fun a => StageAtom.IsBounded2 T m a ∧ StageAtom.matchesSlot T none a) :=
    false_lift_atoms_valid T s m h (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
      ⟨((rule_K_atomCount_and_piece_bounds T h.valid2 r hr).2 f hf).2, h.valid2.zero⟩
  have hCountY : atomCount (M ⊓ Y) + atomCount O ≤ 7 * m ^ 2 * 1 :=
    atomCount_lifted_expression_le T s m h true (.atom (.t r.z {f.ϖ} r.θ))
  have hCountNone : atomCount M + atomCount Y' + atomCount O ≤ 7 * m ^ 2 * 1 :=
    atomCount_lifted_expression_le T s m h false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  have hDistY := L.pair_error_le_three_mul_width_mul_eps hε (some r.z) (M ⊓ Y) O hValidY.1 hValidY.2 (by omega)
  have hDistNone := L.pair_error_le_three_mul_width_mul_eps hε none M Y' hValidNone.1.1 hValidNone.1.2 (by omega)
  have hLocalDist : L.localDist r f (Y.eval L.value) (Y'.eval L.value) ≤ ε :=
    L.compat5 r hr f hf
  have split := L.localDist_sup_left r hr f hf (M ⊓ Y) O
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have meet := L.localDist_inf_right r hr f hf M Y' (M.eval L.value ⊓ Y.eval L.value)
  have hTriangle2 := L.triangle2 r hr f hf (M.eval L.value ⊓ Y.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value) (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have hTriangleY := L.triangle2 r hr f hf (M.eval L.value ⊓ Y.eval L.value) (Y.eval L.value)
    (Y'.eval L.value)
  have h1 := L.cost_nonpos_of_le hr hf (le_sup_right (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h2 := L.cost_nonpos_of_le hr hf (le_sup_left (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h3 := L.cost_nonpos_of_le hr hf
    (inf_le_left (a := M.eval L.value) (b := Y.eval L.value))
  have h4 := L.cost_nonpos_of_le hr hf
    (inf_le_right (a := M.eval L.value) (b := Y.eval L.value))
  simp only [LatticeExpression.eval_inf] at hDistY split
  have hEpsLe : ε ≤ w * ε := by nlinarith
  change L.localDist r f (M.eval L.value ⊓ Y.eval L.value ⊔ O.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value) ≤ 7 * w * ε
  linarith

theorem AlmostSuperadditive.cost_rule_split_le (L : AlmostSuperadditive T s m dp w ε) (h : StandingAssumptions T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : ArithmeticCore.SelectionRule T.ι T.V) (hr : r ∈ T.rules)
    (f : ArithmeticCore.RulePiece T.ι T.V) (hf : f ∈ r.pl) :
    L.localDist r f (L.evalScaled T true r.S) (L.evalScaled T false (r.K T.o)) ≤
      dp r.z f.ϖ * (f.g * s.N) * (ValuedLattice.rel (L.evalScaled T true r.S) (L.evalScaled
          T false f.P) +
        ValuedLattice.rel (L.evalScaled T true r.S) (L.evalScaled T true (.atom (.t r.z
            {f.ϖ} r.θ)))) +
        10 * w * ε := by
  set S := L.evalScaled T true r.S
  set K := L.evalScaled T false (r.K T.o)
  set P := L.evalScaled T false f.P
  set O := L.evalScaled T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set t := L.evalScaled T true (.atom (.t r.z {f.ϖ} r.θ))
  have hm := h.one_le_m2
  obtain ⟨hPiecePBound, hShiftedAtomBound⟩ := (rule_K_atomCount_and_piece_bounds T h.valid2 r hr).2 f hf
  have hAtomCount : atomCount f.P ≤ T.k :=
    ((rule_bounds_of_valid T h.valid2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hP := false_lift_atoms_valid T s m h f.P hPiecePBound
  have hO := false_lift_atoms_valid T s m h (.atom (.t T.o {f.ϖ} (f.g +
      r.θ)))
    ⟨hShiftedAtomBound, h.valid2.zero⟩
  have hCountLe : atomCount (scaleTagged T s false f.P) +
      atomCount (scaleTagged T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w :=
              by
    have h1 := atomCount_lifted_expression_le T s m h false f.P
    have h2 := atomCount_lifted_expression_le T s m h false (.atom (.t T.o {f.ϖ} (f.g +
        r.θ)))
    have h3 : 7 * m ^ 2 * atomCount f.P ≤ 7 * m ^ 2 * m :=
      Nat.mul_le_mul_left _ (hAtomCount.trans h.k_le_m)
    have h4 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    simp only [atomCount] at h2
    nlinarith
  have hMinLe : P ⊓ O ≤ K := (rule_terms_le_eval_up_K T s L.value r).2 f hf
  have e1 := L.triangle2 r hr f hf S (P ⊓ O) K
  have e2 := L.localDist_le_rel r hr f hf (P ⊓ O) K
  rw [rel_eq_zero_of_le2 hMinLe, mul_zero] at e2
  have hBound := L.localDist_inf_right r hr f hf (scaleTagged T s false f.P)
    (scaleTagged T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have hTriangle := L.triangle2 r hr f hf S t O
  have hRelBoundP := L.localDist_le_rel r hr f hf S P
  have hRelBoundT := L.localDist_le_rel r hr f hf S t
  have hAux := L.cost_tagged_atom_le h hε hw r hr f hf
  have hDistBound := L.pair_error_le_three_mul_width_mul_eps hε none _ _ hP hO hCountLe
  change L.localDist r f S (P ⊓ O) ≤ L.localDist r f S P + L.localDist r f S O +
    L.joinMeetDefect P O at hBound
  change L.joinMeetDefect P O ≤ 3 * w * ε at hDistBound
  rw [mul_add]
  linarith

end ArithBounds.LatticeRealization
