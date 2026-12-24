/- Reading edition
Relates size predicates for rationals, matrices, data and lifts to explicit height bounds,
and compares iterates of the growth function with iterates of the ninety-nine fold
composition.
-/

import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.E.EffectiveLieDataAndRepresentationBounds
import P.SpecialPoints.L.LocalApproximationCoreStatements
import P.PureShimura.E.EffectiveBoundAssemblyForExtensionData
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.WeightedTensor
open PureShimura2 Polynomial
variable {R : ℕ}
theorem polynomial_bound_of_rat_bound {q : ℚ} (h : (Condition q).p R) : flagWeightsSatisfy R q := by
  have d : 1 ≤ R := q.den_pos.trans_le h.2
  refine ⟨C (q.den : ℤ) * X - C q.num, fun e => ?_, ?_, fun i => ?_, ?_⟩
  · have := congrArg (coeff · 1) e
    simp only [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, coeff_zero] at this
    exact q.den_ne_zero (by exact_mod_cast this)
  · exact le_trans (by compute_degree) d
  · have a : (q.num.natAbs : ℤ) ≤ R := Nat.cast_le.2 h.1
    have b : (q.den : ℤ) ≤ R := Nat.cast_le.2 h.2
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp [Rat.den_mul_eq_num]
theorem rat_bound_of_polynomial_bound {q : ℚ} (h : flagWeightsSatisfy R q) : (Condition q).p R := ⟨by have := (PureShimura2.CommutantLifting.heightAtMost_of_weights h).1; show q.num.natAbs ≤ R; omega, (PureShimura2.CommutantLifting.heightAtMost_of_weights h).2⟩
theorem matrix_bound_iff_entries_height {σ τ : Type} {A : Matrix σ τ ℚ} : (Condition A).p R ↔ ReducedFourVertexData R A := ⟨fun h i j => polynomial_bound_of_rat_bound (h i j), fun h i j => rat_bound_of_polynomial_bound (h i j)⟩
theorem datum_bound_iff {D : Datum2} : (Condition D).p R ↔ isBoundedDatum D R := ⟨fun ⟨_, l, a, b, c⟩ => ⟨a.trans l, ⟨b.1.trans l, fun i j k => (b.2 i j k).trans (by exact_mod_cast l)⟩,
  (pointwiseTest _).mono c l⟩, fun h => ⟨R, le_rfl, h⟩⟩
theorem vector_bound_iff_bounded_coords {n : ℕ} {y : Vec2 n ℝ} : (pointwiseTest y).p R ↔ hasBoundedCoords ℝ R y := ⟨fun h j => h j.1, fun h i => h (i, ())⟩
theorem alg_bound_mono {K : Type} [CommRing K] {x : K} {R' : ℕ} (h : flagWeightsSatisfy R x) (l : R ≤ R') : flagWeightsSatisfy R' x := (pointwiseTest fun _ : Unit => x).mono (fun _ => h) l ()
theorem datum_presentation_bound_iff {D : Datum2} : (extendedDatumBound D).p R ↔ LatticeExpressionJoinBound.hasBoundedFullSymmetricFrame R D := ⟨fun ⟨s, _, l, J, m, E, r, A, P, a, b, c, d, e, f⟩ => ⟨datum_bound_iff.1 s, J, m, E, r, A, P, a, b, c, d,
  e.trans (IntermediateField.adjoin.mono _ _ _ fun _ h => ⟨h.1, alg_bound_mono h.2 l⟩), fun i => ⟨(pointwiseTest _).mono (f i).1 l, (pointwiseTest _).mono (f i).2 l⟩⟩,
  fun h => ⟨datum_bound_iff.2 h.1, R, le_rfl, h.2⟩⟩
theorem bound_of_bounded_point_and_matrix_pair {D : Datum2} {y t} (h : LatticeExpressionJoinBound.boundedPointAndMatrixPair R D y t) : (transport2 D y t).p R := ⟨datum_presentation_bound_iff.2 h.2.1, h.2.2.1, fun i => matrix_bound_iff_entries_height.2 (h.2.2.2 i)⟩
theorem subdatum_block_of_bounded {D H : Datum2} {t φ c} (h : LatticeExpressionJoinBound.boundedSubdatumEmbedding R D t H φ c) : (scaledOrbitSet H φ c).p R := ⟨datum_bound_iff.2 h.2.1, matrix_bound_iff_entries_height.2 h.2.2.1, h.2.2.2⟩
section
variable {D : Datum2} {m k : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a e : SquareMatrix m ℚ} {y : Vec2 D.n ℝ} {φ : Matrix (Fin D.n) (Fin k) ℚ}
theorem lift_block_of_bounded (h : LatticeExpressionJoinBound.boundedPolynomialMatrixLift R ρ ψ a y φ e) : (extendedMatrixBound ρ ψ a φ e).p R := ⟨matrix_bound_iff_entries_height.2 h.2.1, R, le_rfl, h.2.2⟩
theorem bounded_lift_of_block (u : SubdataAndModularForms.DualityCondition ρ ψ a y φ e) (h : (extendedMatrixBound ρ ψ a φ e).p R) : LatticeExpressionJoinBound.boundedPolynomialMatrixLift R ρ ψ a y φ e := let ⟨s, _, l, Ψ, p, q⟩ := h
  ⟨u, matrix_bound_iff_entries_height.1 s, Ψ, fun i j => ⟨(p i j).1.trans l, fun μ => alg_bound_mono ((p i j).2 μ) l⟩, q⟩
end
theorem coord_step_of_bounded {D : Datum2} {y t} (h : LatticeExpressionJoinBound.CoordStepRel R D y t) : SubdataAndModularForms.CoordStepRel D y t ∧ (extendedPointMatrixBound D y t).p R := let ⟨m, ρ, ψ, a, z, e, d, s, u⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.1⟩, bound_of_bounded_point_and_matrix_pair d.2, R, le_rfl, m, ρ, ψ, a, z, e, d.1, ⟨bound_of_bounded_point_and_matrix_pair d.2, s.1, fun i => matrix_bound_iff_entries_height.2 (s.2.1 i), matrix_bound_iff_entries_height.2 s.2.2.1,
    matrix_bound_iff_entries_height.2 s.2.2.2.1, fun p => s.2.2.2.2.1 p.1 p.2, fun i => matrix_bound_iff_entries_height.2 (s.2.2.2.2.2 i)⟩, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := u i
      ⟨H, φ, c, y', t', h1.1, h2.1, ⟨bound_of_bounded_point_and_matrix_pair h2, subdatum_block_of_bounded h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, hComp10, hComp11⟩ := v j
        ⟨H', φ', c', e', g1.1, g2, hComp10, hComp11.1, subdatum_block_of_bounded g1, lift_block_of_bounded hComp11⟩⟩⟩
theorem bounded_datum_of_block {D : Datum2} (h : (Condition D).p R) : TorusRealizesGoodSet.BoxRow R D := ⟨(datum_bound_iff.1 h).2.1.1, fun i j k => by
  simpa [ad, Pi.single_apply] using (datum_bound_iff.1 h).2.1.2 i j k⟩
abbrev degree_scaleCols_le {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : Sc := ⟨F, g.mono, fun R => (Setup6.ack_iterate_mono_index (j := 1) (by decide)).trans (g.le R)⟩
theorem iterate_ninety_nine_eq_pow_iterate (F : ℕ → ℕ) (i : ℕ) : hxPolar^[i] F = F^[99 ^ i] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem iterate_le_ninety_nine_iter {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {h i : ℕ} (l : 7 * h ≤ i) (R : ℕ) : @PortIndex (degree_scaleCols_le g) (affineLineGrading h) R ≤ hxPolar^[i] F R := by
  rw [iterate_ninety_nine_eq_pow_iterate]
  exact @monotone_A (degree_scaleCols_le g) _ _ _ _ ((Nat.pow_le_pow_left (show 10 ^ 12 ≤ 99 ^ 7 by norm_num) h).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by decide) l))) le_rfl
variable [Sc]
theorem ground_relation_ninefold_iterate : MonotoneWithAckermannLowerBound (PortIndex 9) := ⟨fun _ _ => monotone_A le_rfl, aLeM 9⟩
theorem ninety_nine_iter_eq_891 (R : ℕ) : hxPolar (PortIndex 9) R = PortIndex 891 R := (congrFun (Function.iterate_mul Sc.F 9 99) R).symm
end PureShimuraBounds2.WeightedTensor
