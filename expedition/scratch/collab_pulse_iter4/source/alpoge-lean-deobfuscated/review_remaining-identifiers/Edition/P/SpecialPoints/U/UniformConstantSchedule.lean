/- Reading edition
Extracts named numeric constants from existential hypotheses of core statements and
supplies elementary power-tower inequalities and determinant bounds used to make all
estimates uniform.
-/

import P.SpecialPoints.U.UniformConstantBoundHypotheses
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.M.ModelDescentAndMainBoundAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.UniformConstantBounds
open PureShimura2 Setup6 Matrix
open PureShimura2.Top (IsVariableOrZero boundedSubspaceWithPrime)
open Siegel2 (SymplecticIndex)
open scoped IntermediateField
section
variable (S : Scheme2) (D : Datum2) (U₀ : RationalSubspace D.n) (g : ℕ)
def reductionConst (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := rowSchedule fun h : Siegel2.TraceBoundedConjugatesInSet ∧ 0 < c => PureShimura2.R.haStep h.1 κ h.2
def PermutationStatement := rowSchedule fun h : False => HasPermutationExpansion.count2 h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def expansionDegreeConst (M : ℕ) := rowSchedule fun h : False => HasPermutationExpansion.exists_field_ext_bound_of_finite_orbit (g := g) (M := M) (c := 1) (𝒯 := ∅) h.elim h.elim h.elim h.elim h.elim
def expansionAuxConst := rowSchedule fun h : False => HasPermutationExpansion.exists_bounded_ext_with_level_three h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def expansionDenomConst := rowSchedule fun h : False => HasPermutationExpansion.den h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def expansionGrowthConst := rowSchedule fun h : False => HasPermutationExpansion.projector_eq_frame_formula h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim
  h.elim h.elim h.elim g
def binaryPolyConst := rowSchedule fun h : BinaryPolynomial2.ModPSpanWitness => h g
def expansionHeightConst := rowSchedule fun h => HasPermutationExpansion.PadicLimits.exists_integral_galois_fixed h g
def expansionStatementConst := rowSchedule fun h : HasPermutationExpansion.BoundedFieldOfDefinition S => h D g
def expansionBoundConst := rowSchedule fun h : HasPermutationExpansion.integralModelExistenceStatement => h D g
def expansionTransferConst := rowSchedule fun h => HasPermutationExpansion.exists_finite_coloring_of_lifts h D g
def trivialTorsionFiberDescentBound := rowSchedule fun h : HasPermutationExpansion.LinearDescentOfTrivialTorsionFiber => h D g
def expansionRouteConst := rowSchedule fun h : HasPermutationExpansion.UniformStatement => h D g
def quadraticExtensionBound := rowSchedule fun h : HasPermutationExpansion.QuadraticFieldExtensionBound => h D g
def binaryStatementConst := rowSchedule fun h : BinaryPolynomial2.ModelDescentOverBoundedField S => h D g
def binaryTransferConst := rowSchedule fun h => BinaryPolynomial2.IsAdStable.isBounded_iff2 h D
def binaryDegreeConst := rowSchedule fun h : BinaryPolynomial2.poincareSeriesConvergence => h D
def binaryHeightConst := rowSchedule fun h : BinaryPolynomial2.NormalizerConjugation => h D
def primeShiftConst (l : ℕ) [Fact l.Prime] := rowSchedule fun h : False => BinaryPolynomial2.shift_invariant_of_le.exists_normal_subgroup_bound h.elim h.elim h.elim D l
def shiftAuxConst := rowSchedule fun h : False => BinaryPolynomial2.shift_invariant_of_le.exists_small_good_prime h.elim h.elim
def tensorBoxConst := rowSchedule fun h : GeometricPointStabilizers.EffectiveConductorInertiaBound S ∧ IsVariableOrZero D => EffectiveLieBound.B.x_of_ground_relation_and_m h.1 h.2
def subspaceFirstConst := rowSchedule fun h : BinaryPolynomial2.ConditionalRationalTorsionBound S ∧ boundedSubspaceWithPrime D U₀ => h.1 D U₀ h.2
def subspaceSecondConst := rowSchedule fun h : BinaryPolynomial2.boundedPrimitiveElementStatement S ∧ boundedSubspaceWithPrime D U₀ => h.1 D U₀ h.2
def subspaceThirdConst := rowSchedule fun h : BinaryPolynomial2.ValuationCenterCountBound S ∧ boundedSubspaceWithPrime D U₀ => h.1 D U₀ h.2
def subspaceFourthConst := rowSchedule fun h : BinaryPolynomial2.existsGradedFamily S ∧ boundedSubspaceWithPrime D U₀ => h.1 D U₀ h.2
def killingInitialConst (c₀ : ℕ) := rowSchedule fun h : BinaryPolynomial2.jacobsonEtaleLiftsUnderLocalization => h D.n D.L (SymplecticIndex g) c₀ ⟨_, D.mem⟩
end
abbrev ExistsAckBounded (k R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A k R, P c
abbrev hPos13 (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c

variable {x u v a b j R : ℕ}
theorem mul_le_pow_add9 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u * v ≤ (x + 2) ^ (a + b) := pow_add (x + 2) a b ▸ Nat.mul_le_mul p q
theorem pow_le_pow_mul7 (p : u ≤ (x + 2) ^ a) (n : ℕ) : u ^ n ≤ (x + 2) ^ (a * n) := pow_mul (x + 2) a n ▸ Nat.pow_le_pow_left p n
theorem le_add_two_pow_one : x ≤ (x + 2) ^ 1 := by rw [pow_one]; omega
theorem le_add_two_pow_self (a : ℕ) : a ≤ (x + 2) ^ a := (Nat.lt_pow_self (by omega)).le
theorem add_le_pow_add_succ2 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u + v ≤ (x + 2) ^ (a + b + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := q.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]; nlinarith
theorem orbitPoint (p : a ≤ A j R) : a.primeFactors.card ≤ A j R := ((Finset.card_le_card fun _ h => Finset.mem_Icc.2
  ⟨Nat.pos_of_mem_primeFactors h, Nat.le_of_mem_primeFactors h⟩).trans_eq (by simp)).trans p
theorem survives {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [IntermediateField.adjoin.finrank (h.isIntegral p).tower_top]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z (p := Polynomial.X ^ n - Polynomial.C 1) (by simp [h.pow_eq_one]))
    (Polynomial.X_pow_sub_C_ne_zero p 1)).trans_eq Polynomial.natDegree_X_pow_sub_C
theorem proj2 {D : Datum2} (B : ScaleAtLeast65536 R) (s : SizeAtMost2 D R) : (killingMatrix2 D.L ℤ).det.natAbs ≤ A 9 R := by
  have n := s.1
  have e : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => by rw [Int.abs_eq_natAbs]; exact_mod_cast s.2 i j k
  have := det_le (A := killingMatrix2 D.L ℤ) (abv := AbsoluteValue.abs) (x := (D.n * (D.n * (R * R)) : ℕ)) fun i j => by
    show |∑ a, ∑ b, D.L.c i a b * D.L.c j b a| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * (R * R) : ℕ) : ℤ) fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R * R : ℕ) : ℤ) fun b _ => ?_).trans_eq
        (by simp))).trans_eq (by simp))
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (e _ _ _) (e _ _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [Fintype.card_fin, AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul] at this
  exact (show _ ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n by exact_mod_cast this).trans
    (segmentProfile B (toPoint2 B (standardProductBasis n)) (scale2 B (segmentProfile B (standardProductBasis n) (segmentProfile B (standardProductBasis n) (segmentProfile B (standardProductBasis le_rfl) (standardProductBasis le_rfl)))) (standardProductBasis n)))
theorem killingMatrix_inv_via_adjugate {D : Datum2} {Γ : Subring ℚ} (h : (((killingMatrix2 D.L ℤ).det.natAbs : ℕ) : ℚ)⁻¹ ∈ Γ) : (killingMatrix2 D.L ℚ)⁻¹ ∈ Γ.matrix := fun i j => by
  have e : killingMatrix2 D.L ℚ = (Int.castRingHom ℚ).mapMatrix (killingMatrix2 D.L ℤ) := by ext; simp [killingMatrix2]
  rw [inv_def, Ring.inverse_eq_inv', e, ← RingHom.map_det, ← RingHom.map_adjugate]
  refine Γ.mul_mem ?_ (intCast_mem Γ _)
  rw [Nat.cast_natAbs] at h
  rcases abs_choice (killingMatrix2 D.L ℤ).det with o | o <;> rw [o] at h
  · exact h
  · rw [Int.cast_neg, inv_neg] at h; exact neg_mem_iff.1 h
end PureShimuraBounds2.UniformConstantBounds
