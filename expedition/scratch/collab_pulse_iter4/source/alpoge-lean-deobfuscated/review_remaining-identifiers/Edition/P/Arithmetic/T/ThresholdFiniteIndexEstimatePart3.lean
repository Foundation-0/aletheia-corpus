/- Reading edition
Combines support and atom count estimates with lattice model inequalities to bound the
finite index between lifted threshold constraints by 7wε.
-/

import P.Arithmetic.L.LiftedRuleRealizationCriteriaPart2

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

variable {T : ArithmeticCore.RuleSystem} {s : InfiniteDepthScaling} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem LatticeModel2.finite_index_nonpos_of_le2 (L : LatticeModel2 T s m dp w ε) {r : ArithmeticCore.Rule2 T.ι T.V} (hr : r ∈ T.rules)
    {f : ArithmeticCore.RulePiece T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.finiteIndex r f S S' ≤ 0 := by
  have h0 : ValuedLattice.rel S S' = 0 := by simp [ValuedLattice.rel, inf_eq_left.mpr h]
  simpa [h0] using L.rel_bound r hr f hf S S'

theorem derive_threshold_finite_index_bound : deriveThresholdFiniteIndexBound := by
  intro hWindowEst _ hMain hInvariant hAtomBound hStep31 hChainData T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.hOneLeMulN2
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have hwGe : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : LatticeExpression (FieldInequalityAt T) := G.InfiniteDepthScaling.M T.dep s (V := CoordinateFamily T)
  set O : LatticeExpression (FieldInequalityAt T) := G.InfiniteDepthScaling.CoordPolynomial T.dep s (V := CoordinateFamily T)
  set Y : LatticeExpression (FieldInequalityAt T) := .atom (G.InfiniteDepthScaling.slotSubsetStageDatum T.dep s ((r.z, true) : CoordinateFamily T) {f.ϖ} r.θ)
  set Y' : LatticeExpression (FieldInequalityAt T) := .atom (G.InfiniteDepthScaling.slotSubsetStageDatum T.dep s (0 : CoordinateFamily T) {f.ϖ} (f.g + r.θ))
  have hEveryAtomSome : ((M ⊓ Y) ⊔ O).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T (some r.z) a) :=
    hMain T s m hH r.z {f.ϖ} r.θ ((hChainData T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hEveryAtomNone : ((M ⊓ Y') ⊔ O).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T none a) :=
    hInvariant T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((hStep31 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : atomCount (M ⊓ Y) + atomCount O ≤ w := by
    have h : atomCount (M ⊓ Y) + atomCount O ≤ 7 * m ^ 2 * 1 := hAtomBound T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have hAtomSumLe : atomCount M + atomCount Y' ≤ w := by
    have h : atomCount M + atomCount Y' + atomCount O ≤ 7 * m ^ 2 * 1 :=
      hAtomBound T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have hEstSome := hWindowEst T s m dp w ε L hε (some r.z) (M ⊓ Y) O hEveryAtomSome.1 hEveryAtomSome.2 sZ
  have hEstNone := hWindowEst T s m dp w ε L hε none M Y' hEveryAtomNone.1.1 hEveryAtomNone.1.2 hAtomSumLe
  have con : L.finiteIndex r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.supMono r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.inf_bound r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have hTriangleMY := L.finiteIndex_triangle r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have hTriangleYY := L.finiteIndex_triangle r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.finite_index_nonpos_of_le2 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.finite_index_nonpos_of_le2 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.finite_index_nonpos_of_le2 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.finite_index_nonpos_of_le2 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [LatticeExpression.eval_inf, LatticeExpression.eval_sup] at hEstSome hEstNone split meet
  have hEpsLe : ε ≤ w * ε := by nlinarith
  show L.finiteIndex r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

end ArithmeticCore.E.LiftedConstraints
