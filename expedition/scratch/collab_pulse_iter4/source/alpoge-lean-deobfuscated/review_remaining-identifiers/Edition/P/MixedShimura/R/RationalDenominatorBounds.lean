/- Reading edition
Develops a predicate for rational matrices with common denominator D, proving closure
under negation, transpose, subtraction and rescaling, and bounding denominators of
unipotent symplectic lifts.
-/

import P.MixedShimura.D.DenominatorAndLowFixingLemmas
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n : Type} {D : ℕ} {α β : Matrix m n ℚ}
theorem lower_iff_exists_int_entries : Lower2 D α ↔ 0 < D ∧ ∀ i j, ∃ z : ℤ, (z : ℚ) = D * α i j :=
  ⟨fun ⟨a, A, e⟩ => ⟨a, fun i j => ⟨A i j, congrFun (congrFun e i) j⟩⟩, fun ⟨a, h⟩ => by
    choose A e using h
    exact ⟨a, of A, Matrix.ext e⟩⟩
theorem Lower2.neg2 (h : Lower2 D α) : Lower2 D (-α) := lower_iff_exists_int_entries.2 ⟨h.1, fun i j => ((lower_iff_exists_int_entries.1 h).2 i j).elim fun z e =>
  ⟨-z, by simp [e]⟩⟩
theorem Lower2.translateWitt (h : Lower2 D α) : Lower2 D αᵀ := lower_iff_exists_int_entries.2 ⟨h.1, fun i j => (lower_iff_exists_int_entries.1 h).2 j i⟩
theorem Lower2.sub2 (h : Lower2 D α) (h' : Lower2 D β) : Lower2 D (α - β) := lower_iff_exists_int_entries.2 ⟨h.1, fun i j => ((lower_iff_exists_int_entries.1 h).2 i j).elim fun z e =>
  ((lower_iff_exists_int_entries.1 h').2 i j).elim fun z' e' => ⟨z - z', by simp [e, e', mul_sub]⟩⟩
theorem Lower2.inv_nat_smul (h : Lower2 D α) {q : ℕ} (q0 : 0 < q) : Lower2 (q * D) ((q : ℚ)⁻¹ • α) :=
  ⟨Nat.mul_pos q0 h.1, h.2.imp fun A e => by
    rw [e, smul_smul, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 q0.ne'), one_mul]⟩
theorem Lower2.of_dvd2 (h : Lower2 D α) {D' : ℕ} (p : 0 < D') (d : D ∣ D') : Lower2 D' α := by
  obtain ⟨c, rfl⟩ := d
  exact h.up (Nat.pos_of_mul_pos_left p)
theorem denom_zero2 (h : 0 < D) : Lower2 D (0 : Matrix m n ℚ) := lower_iff_exists_int_entries.2 ⟨h, fun _ _ => ⟨0, by simp⟩⟩
theorem denom_one [DecidableEq n] (h : 0 < D) : Lower2 D (1 : Matrix n n ℚ) :=
  lower_iff_exists_int_entries.2 ⟨h, fun i j => ⟨if i = j then D else 0, by simp [one_apply]⟩⟩
end
theorem denom_J : Lower2 1 (J (Fin g) ℚ) := map_J (Fin g) (Int.castRingHom ℚ) ▸ Lower2.int _
theorem denom_unipotent_lift {D : ℕ} {γ : MatrixFamily g ℚ} {b : MixedShimura2.IsPowerProductForm g r ℚ} {c : ReducedFourVertexData r ℚ} (h1 : Lower2 D γ) (h2 : Lower2 D b) (h3 : Lower2 D c) :
    Lower2 (2 * D * D) (jacobiBlockMatrix γ b c) := by
  have p : 0 < 2 * D * D := by have := h1.1; positivity
  have a1 := (lower_iff_exists_int_entries.1 (h1.of_dvd2 p (dvd_mul_left _ _))).2
  have a2 := (lower_iff_exists_int_entries.1 (h2.of_dvd2 p (dvd_mul_left _ _))).2
  have a3 := (lower_iff_exists_int_entries.1 (((h2.translateWitt.mul denom_J).mul h1).neg2.of_dvd2 p ⟨2, by ring⟩)).2
  have hMulLeftLe := (lower_iff_exists_int_entries.1 ((h3.of_dvd2 p (dvd_mul_left _ _)).sub2 ((((h2.translateWitt.mul denom_J).mul h2).inv_nat_smul two_pos).of_dvd2 p ⟨1, by ring⟩))).2
  have hPolynomialCondition := (lower_iff_exists_int_entries.1 (denom_one (n := Fin r) p)).2
  refine lower_iff_exists_int_entries.2 ⟨p, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (e3 g r).surjective x
  obtain ⟨y, rfl⟩ := (e3 g r).surjective y
  rw [jacobiBlockMatrix, blocks_reindex_apply]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [a1 x y, ⟨0, by simp⟩, a2 x y, a3 x y, hPolynomialCondition x y, hMulLeftLe x y, ⟨0, by simp⟩, ⟨0, by simp⟩, hPolynomialCondition x y]

section
variable (E : Ext) {γ : MatrixFamily g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : MixedShimura2.IsPowerProductForm g r ℚ) {c : ReducedFourVertexData r ℚ} (hc : c.IsSymm)
include E hγ hc
theorem group_condition_of_symplectic_and_symm : IsLowFixingSymplectic (jacobiBlockMatrix γ b c) := (((E.zero_add_shift_eq_mixed_add_zero.2.1 g r).1 ℚ).1 _).2 ⟨γ, hγ, b, c, hc, rfl⟩
theorem group_action_mem_and_coordinates {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : rationalSymplecticAction (jacobiBlockMatrix γ b c) T ∈ siegelBlockMatrices g r ∧
    tau2 (rationalSymplecticAction (jacobiBlockMatrix γ b c) T) = rationalSymplecticAction γ (tau2 T) ∧ lowerUnit (rationalSymplecticAction (jacobiBlockMatrix γ b c) T) = toR γ * lowerUnit T + realMatrix b ∧
    hSignSq (rationalSymplecticAction (jacobiBlockMatrix γ b c) T) = hSignSq T + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * lowerUnit T)) := by
  obtain ⟨m1, -, hFamilyWitness, -⟩ := E.zero_add_shift_eq_mixed_add_zero
  obtain ⟨e, s, -⟩ := (hFamilyWitness g r).1 T hT
  have x := ((hFamilyWitness g r).2.1 (tau2 T) hT.2 (lowerUnit T) _ s).2.2.2.2 γ hγ b c hc
  rw [e] at x
  obtain ⟨a1, a2, a3, hMulLeftLe, -⟩ := (hFamilyWitness g r).2.1 _ (((E.fr.hL2 g).2.2.2 γ hγ).2 (tau2 T) hT.2).1 (toR γ * lowerUnit T + realMatrix b) _
    (s.add (((hc.map (Rat.cast : ℚ → ℝ)).add (((m1 g r).1 ℝ 0 0 0 0 0 (realMatrix b) (toR γ * lowerUnit T) 0 0).2.2.2.1.smul
      (2 : ℝ)⁻¹)).map ofReal))
  rw [x]
  exact ⟨a1, a2, a3, hMulLeftLe⟩
theorem conjugate_lie_block (t : ℚ) {a : MatrixFamily g ℚ} (ha : IsInfinitesimallySymplectic a) (v : MixedShimura2.IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ) :
    jacobiBlockMatrix γ b c * toSubmodule2 t a v S * (jacobiBlockMatrix γ b c)⁻¹ = toSubmodule2 t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
      (S + scaledBoxBudget b (γ * v) - (2 : ℚ)⁻¹ • scaledBoxBudget b (γ * a * γ⁻¹ * b) + (2 * t) • c) := by
  rw [(((E.zero_add_shift_eq_mixed_add_zero.2.1 g r).1 ℚ).2.2 γ hγ b c).2.2 t a v S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (group_condition_of_symplectic_and_symm E hγ b hc).1)]
end
end MixedShimura2.PointedDifferentialAlgebra
