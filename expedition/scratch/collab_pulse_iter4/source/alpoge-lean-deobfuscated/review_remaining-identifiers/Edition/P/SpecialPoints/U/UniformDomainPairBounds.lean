/- Reading edition
Bounds rational matrix denominators and derives a uniform bound for domain pair quantities
evaluated on vectors obtained from individual basis elements.
-/

import P.SpecialPoints.H.HeightBlocksVersusExplicitBounds
import P.SpecialPoints.R.RationalMatrixHeightBoundsPart2
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds2.WeightedTensor.EqualityExpansion
open PureShimura2 Matrix PureShimura2.SubdataAndModularForms
open PureShimura2.W (hasBoundedDenominator)

theorem den {R m n : ℕ} (b : PureShimuraBounds2.ScaleAtLeast65536 R) {s : Matrix (Fin m) (Fin n) ℚ} (h : (Condition s).p R) : hasBoundedDenominator (A 2 R) s :=
  (W.CoordPolynomial.den K.everyAtom.algebraic_height_properties (matrix_bound_iff_entries_height.1 h)).imp fun _ u => ⟨u.1, u.2.1.trans ((K.le_ack_six_of_scale_bound b _).trans (K.P.le_ack_iterate2 1 _)), u.2.2⟩
theorem domain_pair_le_of_bounded_coords {R : ℕ} (b : PureShimuraBounds2.ScaleAtLeast65536 R) {D : Datum2} (s : Small2 D.L R) {y v : Vec2 D.n ℝ} (h : hasBoundedCoords ℝ R y) (h' : hasBoundedCoords ℝ R v) : hPolar D y v ≤ A 2 R := by
  have : K.BoxRow (K.hFrame7 b) D.L 0 := ⟨s⟩
  have : K.smallCols ℝ (K.hFrame7 b) y 0 := ⟨h⟩
  have : K.smallCols ℝ (K.hFrame7 b) v 0 := ⟨h'⟩
  have a : flagWeightsSatisfy (A 1 R) (hPolar D y v) := AlgebraicHeight.alg_bound_mono (K.degreeBlock (K := ℝ) (K.hFrame7 b) 99 (b := hPolar D y v) (by decide) ()) (K.double_ack_level_le_ack_six b 99)
  have := (K.everyAtom.algebraic_height_properties _ _ (K.EqualityExpansion.height_bound_map Complex.ofRealHom a)).1
  rw [Complex.ofRealHom_eq_coe, Complex.norm_real] at this
  exact ((Real.le_norm_self _).trans this).trans (by exact_mod_cast lt_ack_right 6 (A 1 R))
variable [Sc]
theorem uniform_domain_pair_basis_bound (D : Datum2) (y : Vec2 D.n ℝ) : ExponentVector ((Condition D).conj2 (pointwiseTest y)) 4 Condition fun K : ℕ => ∀ i, hPolar D y (countable_algebraicClosure_rat (matrixCentralizer (Pi.single i 1))) ≤ K :=
  .ofA (j := 2) (let ⟨K, h⟩ := (Set.finite_range fun i => hPolar D y (countable_algebraicClosure_rat (matrixCentralizer (Pi.single i 1)))).bddAbove
    (exists_nat_ge K).imp fun _ k i => (h ⟨i, rfl⟩).trans k) fun R b s => ⟨_, le_refl (A 2 R), fun i => domain_pair_le_of_bounded_coords b (datum_bound_iff.1 s.1).2.1 (vector_bound_iff_bounded_coords.1 s.2)
      fun j => (Rat.cast_intCast (α := ℝ) _).symm.subst (motive := flagWeightsSatisfy R) (AlgebraicHeight.of_int_cast_abs_le (c := Pi.single (M := fun _ => ℤ) i 1 j.1) (by
        have := K.P.eq_zero_of_zsmul_eq_zero b (k := 1)
        rw [Pi.single_apply]; split_ifs <;> simp [this]) (K.P.eq_zero_of_zsmul_eq_zero b))⟩

end PureShimuraBounds2.WeightedTensor.EqualityExpansion
