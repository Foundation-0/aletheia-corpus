/- Reading edition
Combines integer matrix estimates and factorial denominator clearing with a bounded
spanning hypothesis to control commuting integral matrices at period values.
-/

import P.SpecialPoints.A.ArithmeticBoundsForIntegralDescent
import P.SpecialPoints.P.PeriodAndThetaTransferConditions
import P.PureShimura.P.PolynomialHeightBoundsForSubspaces
import P.PureShimura.K.KillingOrthogonalityReductions
import P.PureShimura.E.EndomorphismCentralizerBounds
import P.SpecialPoints.R.RationalHeightArithmetic
import P.SpecialSubvarieties.L.LieRepresentationAndKillingFormIdentities

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2
open PureShimura2 Matrix HermitianTransfer.B PureShimura2.L
open Siegel2 (MatrixFamily SymplecticIndex intToRat toR intMatrixToReal2)
attribute [local irreducible] PureShimuraBounds2.A
variable {ι : Type} [Fintype ι] {a b : ℕ}
theorem abs_sum_le_card_mul_bound {f : ι → ℤ} (h : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ (Fintype.card ι * a : ℕ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp))
theorem abs_mul_le_nat_product {x y : ℤ} (h : |x| ≤ a) (k : |y| ≤ b) : |x * y| ≤ (a * b : ℕ) :=
  (abs_mul _ _).trans_le ((mul_le_mul h k (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul a b).symm)
theorem abs_matrix_mul_entry_le_card_mul {M N : Matrix ι ι ℤ} (h : ∀ i j, |M i j| ≤ a) (k : ∀ i j, |N i j| ≤ b) (i j) :
    |(M * N) i j| ≤ (Fintype.card ι * (a * b) : ℕ) := abs_sum_le_card_mul_bound fun l => abs_mul_le_nat_product (h i l) (k l j)
theorem exists_bounded_factorial_multiple {q : ℚ} (h : HeightAtMost2 a q) : ∃ m : ℤ, (m : ℚ) = a.factorial * q ∧ |m| ≤ (a.factorial * a : ℕ) := by
  obtain ⟨e, he⟩ := Nat.dvd_factorial q.den_pos h.2
  exact ⟨e * q.num, by rw [he]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], abs_mul_le_nat_product ((Nat.abs_cast e).trans_le
    (Nat.cast_le.2 (he ▸ Nat.le_mul_of_pos_left e q.den_pos))) ((Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 h.1))⟩

theorem val (relation_consequence_of_bounds : MinimalSubspaceSpanBound) : GaloisLiftInputCodeIndexBound := by
  rintro D g m c R ⟨hR, ⟨nR, -⟩, -⟩ ⟨hData, -, h1, h2⟩ τ hTau y ⟨⟨hy, cm⟩, al⟩
  replace hR : ScaleAtLeast65536 R := hR
  choose K k1_2 k2 using fun i p q => exists_bounded_factorial_multiple (h1 i p q)
  choose Z hOneLeZ2 dvd_of_hat_eq_zero using fun i p q => exists_bounded_factorial_multiple (h2 i p q)
  have hFactorialCastNeZero : (R.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (SymplecticIndex g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hR (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hR | apply PureShimuraBounds2.Setup6.segmentProfile hR | apply PureShimuraBounds2.Setup6.scale2 hR | apply PureShimuraBounds2.Setup6.toPoint2 hR
  let U : Set (MatrixFamily g ℤ) := {M | (∃ x ∈ D.partner y, ∃ w, intToRat M = rhoLinear ℚ c x + zCombination ℚ c w) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have hUComm : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, w, e⟩, -⟩ M' ⟨⟨x', u', w', e'⟩, -⟩
    refine Siegel2.ThetaAndLieBounds.T.intToRat_injective ?_
    rw [Siegel2.ThetaAndLieBounds.T.rat_matrix_mul, Siegel2.ThetaAndLieBounds.T.rat_matrix_mul, e, e']
    exact (Commute.add_left (Commute.add_right (sub_eq_zero.1 ((rho_linear_bracket c x x').symm.trans (by
      rw [mem_centralizer_iff2.1 (LinearGroup.CoordinateAgreement.shift_derivation_eq_bot_iff.1 cm u') x u, map_zero]))) (central_commutes_rho c w' x).symm) ((central_commutes_rho c w x').add_right (central_commutes_central c w w'))).eq
  have sp : Siegel2.hcLe2 (τ y) ∈ Submodule.span ℝ ((fun M : MatrixFamily g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : MatrixFamily g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    have k : ∀ M ∈ U, ∀ X : MatrixFamily g ℝ, (∀ p q, (M p q : ℝ) = R.factorial * X p q) → X ∈ W := fun M u X h =>
      (W.smul_mem_iff hFactorialCastNeZero).1 (e ▸ Submodule.subset_span ⟨M, u, Matrix.ext h⟩)
    rw [(hTau y hy).2]
    refine add_mem (W.smul_mem _ ((realSpan_le_iff (W := W.comap (rhoLinear ℝ c))).2 (fun x u => ?_) (admissible_minimal_subspace hy).2.2)) (sum_mem fun i _ => W.smul_mem _
      (k (of (Z i)) ⟨⟨0, zero_mem _, Pi.single i R.factorial, Matrix.ext fun p q => ?_⟩, fun p q => (dvd_of_hat_eq_zero i p q).trans
        (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hR (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hR | apply PureShimuraBounds2.Setup6.segmentProfile hR | apply PureShimuraBounds2.Setup6.scale2 hR | apply PureShimuraBounds2.Setup6.toPoint2 hR))⟩ _ fun p q => (Rat.cast_intCast _).symm.trans ((congrArg _ (hOneLeZ2 i p q)).trans (by push_cast; rfl))))
    · have := LinearGroup.HeightBoundedSubspaces.indicator2 (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (c.ρ i)))
        (relation_consequence_of_bounds D R y hR nR al cm) (fun a u l => k (of fun p q => ∑ i, a i * K i p q) ⟨⟨_, Submodule.smul_mem _ (R.factorial : ℚ) u, 0,
          Matrix.ext fun p q => by simp [intToRat, rho_linear_apply, Matrix.sum_apply, k1_2, matrixCentralizer, Finset.mul_sum, mul_left_comm]⟩, fun p q =>
          (abs_sum_le_card_mul_bound fun i => abs_mul_le_nat_product (l i) (k2 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hR (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hR | apply PureShimuraBounds2.Setup6.segmentProfile hR | apply PureShimuraBounds2.Setup6.scale2 hR | apply PureShimuraBounds2.Setup6.toPoint2 hR))⟩ _ fun p q => by
            have := fun i => congrArg (Rat.cast : ℚ → ℝ) (k1_2 i p q)
            push_cast at this
            simp [Fintype.linearCombination_apply, Matrix.sum_apply, this, matrixCentralizer, toR, Finset.mul_sum, mul_left_comm, Rat.smul_def]) u
      rw [Submodule.mem_comap, rho_linear_apply]
      simp only [countable_algebraicClosure_rat, Rat.cast_smul_eq_qsmul]
      exact this
    · rw [map_zero, zero_add, zCombination, Fintype.linearCombination_apply_single]
      exact hOneLeZ2 i p q
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  refine ⟨(hTau y hy).1.1, U, fun M u => ⟨hUComm M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (Siegel2.ThetaAndLieBounds.T.intMatrixToReal_mul3 _ _).symm.trans ((congrArg intMatrixToReal2 (hUComm M' u' M u)).trans (Siegel2.ThetaAndLieBounds.T.intMatrixToReal_mul3 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((abs_sum_le_card_mul_bound fun p => abs_matrix_mul_entry_le_card_mul (abs_matrix_mul_entry_le_card_mul (abs_matrix_mul_entry_le_card_mul j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 ?_))⟩, sp⟩
  have : A 12 R ≤ A 12 R := le_rfl
  exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hR (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hR | apply PureShimuraBounds2.Setup6.segmentProfile hR | apply PureShimuraBounds2.Setup6.scale2 hR | apply PureShimuraBounds2.Setup6.toPoint2 hR
end PureShimuraBounds2.Ackermann2
