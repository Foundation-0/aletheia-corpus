/- Reading edition
Bounds partial sums of Lie algebra elements and inverse Killing matrices, and verifies
that rational adjoint cube vanishing survives extension to the reals.
-/

import P.SpecialPoints.N.NilpotentOrbitHeightBounds
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.NilpotentOrbitEstimates
open PureShimura2 PureShimura2.Datum2 PureShimura2.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : Datum2} {x : Vec2 D.n ℝ} {N : Fin a → Vec2 D.n ℝ} {p : SquareMatrix D.n ℝ}

theorem hDecomp7 (N : Fin a → Vec2 D.n ℚ) (k) : countable_algebraicClosure_rat (∑ j ∈ Iic k, N j) = U (countable_algebraicClosure_rat ∘ N) (selectCoordinateBlock k) := funext fun i => by
  rw [← filter_ge_eq_Iic, sum_filter]
  simp [countable_algebraicClosure_rat, U, selectCoordinateBlock, apply_ite, ite_apply]
theorem nu2 (l : a ≤ X) (v : ∀ j, ‖N j‖ ≤ X) (k) : ‖U N (selectCoordinateBlock k)‖ ≤ (X : ℝ) ^ 2 :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (X : ℝ) fun j _ => by rw [selectCoordinateBlock]; split_ifs <;> simp [v j]).trans
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, sq]; gcongr))
theorem matrix_bound_q (b : ScaleAtLeast65536 X) (s : Small2 D.L X) (v : Control X 1 p) (u : ‖x‖ ≤ X) : Control X 18 (q p x) :=
  have n := s.1
  have c := (matrix_bound_ad s (common_bound_of_norm_le u)).mul n (matrix_bound_ad s (common_bound_of_norm_le u))
  (v.translateWitt.mul n (k' := 14) (M' := D.twistedKillingForm x) fun i j => (abs_neg _).trans_le ((killingMatrix_entry_bound s).mul n (Control.add (k := 8) b (fun i j => by
    have := prob b (Nat.zero_le 8)
    rw [one_apply]; split_ifs
    exacts [by simpa using this, by simp]) (by rw [two_smul, sq]; exact c.add b c)) i j)).mul n v
theorem det_eq_sum_vandermonde_div (Q : SquareMatrix n ℤ) : (Siegel2.intMatrixToReal2 Q).det = Q.det := ((Int.castRingHom ℝ).map_det Q).symm
theorem inverse_killing_matrix_bound (b : ScaleAtLeast65536 X) (s : Small2 D.L X) : Control X (D.n + 4 * D.n) (killingMatrix2 D.L ℝ)⁻¹ :=
  Control.inv2 (P := killingMatrix2 D.L ℤ) b s.1 (fun e => killing_det_ne_zero (R := ℝ) D.mem ((det_eq_sum_vandermonde_div (killingMatrix2 D.L ℤ)).trans (by rw [e, Int.cast_zero]))) (killingMatrix_entry_bound s)
theorem norm_rat_cast_le_add_one {v : Vec2 n ℚ} (s : ∀ i, flagWeightsSatisfy X (v i)) : ‖countable_algebraicClosure_rat v‖ ≤ X + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  show |(v i : ℝ)| ≤ _
  simpa using (K.EqualityExpansion.algebraic_height_properties X _ (K.EqualityExpansion.height_bound_map (Rat.castHom ℂ) (s i))).1
theorem ad_cube_zero_real_cast {e : Vec2 D.n ℚ} (t : ad D.L ℚ e ^ 3 = 0) : ad D.L ℝ (countable_algebraicClosure_rat e) ^ 3 = 0 := by
  rw [ad_rat_cast_real]
  exact (map_pow (Rat.castHom ℝ).mapMatrix _ 3).symm.trans (by rw [t, map_zero])
theorem lower_left_trace_eq_zero {t : Fin a → ℝ} (hAnalytic2 : Antitone t) (t0 : ∀ j, 0 ≤ t j) : Antitone fun k => if c : k < a then t ⟨k, c⟩ else 0 := fun i j e => by
  dsimp only; split_ifs
  exacts [hAnalytic2 e, by omega, t0 _, le_rfl]

end PureShimuraBounds2.HeightSizeComparisons.NilpotentOrbitEstimates
