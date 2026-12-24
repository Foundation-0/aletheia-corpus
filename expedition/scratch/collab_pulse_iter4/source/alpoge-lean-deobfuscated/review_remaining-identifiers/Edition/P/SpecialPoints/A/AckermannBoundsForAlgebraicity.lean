/- Reading edition
Derives the Gram gain and translate propagation statements from earlier lemmas and bounds
iterated exponentials by an Ackermann function to show bounded height rational matrices
satisfy bounded integer polynomials.
-/

import P.SpecialPoints.L.LocalApproximationCoreStatements
import P.SpecialPoints.H.HolomorphicApproximationFromSlices
import P.SpecialPoints.P.PositiveDefiniteDeterminantEstimates
import P.SpecialPoints.A.AlgebraicHeightCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.TorusRealizesGoodSet
open Matrix PureShimura2 PureShimura2.SubdataAndModularForms AlgebraicHeight

theorem auxiliary_bound_of_function_estimate : LocalIntegrality2 := fun e _ Ψ b h d => ConeVanishingIdealPrimeDependence.auxiliary_bound_of_function_estimate e d Ψ b h
theorem gram_volume_gain : GramVolumeGainInequality := fun _ _ _ _ _ _ _ _ hQ hA r hRange hT hu _ h => GramDeterminantEstimates2.gram_volume_gain hQ hA r hRange hT hu h
theorem vanishing_of_lattice_translates : EffectiveBoundStatement := fun n Q K ρ ε v hQ hK b hBound r1 h p hp q hq => by
  obtain ⟨T, U, o, c, s, l⟩ := GramDeterminantEstimates2.embedInterval hQ hBound r1
  obtain ⟨i, -, m⟩ := c p (b p hp)
  have e0 : 0 ≤ ε := (norm_nonneg _).trans (h p hp p hp (s i p m p m))
  exact (ConeVanishingIdealPrimeDependence.chain_of_normal hK T U o (fun x u => c x (b x u)) e0 (fun i _ x u y w => h y w.1 x u.1 (s i y w.2 x u.2)) q hq p hp).trans
    (mul_le_mul_of_nonneg_right l e0)

theorem iterate_tensor_pow_le_ack {k R : ℕ} (h : 4 * k ≤ R) : scale2^[k] R ≤ A 1 R := (ground_iterate_mono_count h).trans (ack_mono_left R (by norm_num : 4 ≤ 6))
theorem HasBoundedAnnihilator.mono {n R R' : ℕ} {K : Type} [CommRing K] {T : SquareMatrix n K} (h : HasBoundedAnnihilator R T) (l : R ≤ R') : HasBoundedAnnihilator R' T :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem bounded_rat_matrix_algebraic {n R S : ℕ} (T : SquareMatrix n ℚ) (b : PureShimuraBounds2.ScaleAtLeast65536 R) (l : n ≤ S) (s : S ≤ scale2 (scale2 R)) (hThreeLe10 : 3 ≤ S)
    (h : ∀ i j, (T i j).den ≤ S ∧ |(T i j).num| ≤ S) : HasBoundedAnnihilator (A 1 R) T := by
  have a : 3 * S ≤ scale2 (scale2 S) := (val_prod_le_add hThreeLe10 le_rfl).trans (scale_le_level_bound _)
  obtain ⟨P, p0, d, c, e⟩ := GramDeterminantEstimates2.bounded_rat_matrix_algebraic_holds (M := scale2 (scale2 S)) T l (by omega) h (val_prod_le_add (val_prod_le_add le_rfl le_rfl) (factorial_le_tensorPow S)) (by omega)
  have hFiveBound := iterate_tensor_pow_le_ack (k := 5) (R := R) (le_trans (by norm_num) b)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hFiveBound
  refine HasBoundedAnnihilator.mono ⟨P, p0, d.trans (le_trans (by omega) (scale_le_level_bound _)), fun i => (c i).trans (Nat.cast_le.2 (twice_pow_le (by omega) (by omega))), ?_⟩
    ((tensor_pow_monotone (tensor_pow_monotone (tensor_pow_monotone s))).trans hFiveBound)
  exact (Polynomial.aeval_def _ _).trans ((congrArg (fun f => P.eval₂ f T) (RingHom.eq_intCast' _)).trans e)
theorem bounded_rat_matrix_algebraic_holds : BoundedRationalMatrixIsAlgebraic := fun _ _ T b l h => bounded_rat_matrix_algebraic T b l ((scale_le_level_bound _).trans (scale_le_level_bound _)) (le_trans (by norm_num) b) h

theorem ht {R : ℕ} {a x y : ℚ} (a1 : a.den = 1) (a2 : |a| ≤ 1) (r : 1 ≤ R) (hx : x.den ≤ R ∧ |x.num| ≤ R) (hy : y.den ≤ R ∧ |y.num| ≤ R) :
    (a + x + (a + y)).den ≤ 4 * R * (R * R) ∧ |(a + x + (a + y)).num| ≤ (4 * R * (R * R) : ℕ) := by
  have e : ∀ q : ℚ, ((|q.num| : ℤ) : ℚ) = |q| * q.den := fun q => by
    rw [Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
  have f : ∀ q : ℚ, |q.num| ≤ R → |q| ≤ R := fun q h => (le_mul_of_one_le_right (abs_nonneg q) (Nat.one_le_cast.2 q.den_pos)).trans
    ((e q).ge.trans (by exact_mod_cast h))
  have d := (Rat.add_den_dvd _ _).trans (mul_dvd_mul (Rat.add_den_dvd a x) (Rat.add_den_dvd a y))
  rw [a1, one_mul, one_mul] at d
  replace d := (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) d).trans (Nat.mul_le_mul hx.1 hy.1)
  refine ⟨d.trans (Nat.le_mul_of_pos_left _ (by omega)), Int.cast_le (R := ℚ).1 ?_⟩
  have r' : (1 : ℚ) ≤ R := Nat.one_le_cast.2 r
  rw [e]
  push_cast
  refine mul_le_mul ?_ (by exact_mod_cast d) (Nat.cast_nonneg _) (by positivity)
  linarith [abs_add_le (a + x) (a + y), abs_add_le a x, abs_add_le a y, f x hx.2, f y hy.2]
theorem sum_of_involutions_algebraic {n R : ℕ} (t : Fin 2 → SquareMatrix n ℚ) (b : PureShimuraBounds2.ScaleAtLeast65536 R) (l : n ≤ R) (h : ∀ k i j, (t k i j).den ≤ R ∧ |(t k i j).num| ≤ R) :
    HasBoundedAnnihilator (A 1 R) (1 + t 0 + (1 + t 1)) := by
  have r : 4 ≤ R := le_trans (by norm_num) b
  have u : 4 * R ≤ 4 * R * (R * R) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  refine bounded_rat_matrix_algebraic (S := 4 * R * (R * R)) _ b (by omega) (val_prod_le_add (val_prod_le_add r le_rfl) (val_prod_le_add le_rfl le_rfl)) (by omega) fun i j =>
    ht (a := (1 : SquareMatrix n ℚ) i j) ?_ ?_ (by omega) (h 0 i j) (h 1 i j) <;> rw [one_apply] <;> split_ifs <;> simp

theorem iterExp_monotone (k : ℕ) : Monotone (X k) := Real.exp_monotone.iterate k
theorem iterExp_le_natIterate (k R : ℕ) : X k R ≤ (scale2^[k] R : ℕ) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [X, Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (Real.exp_le_exp.2 ih).trans ?_
    generalize scale2^[k] R = m
    have : 3 ^ m ≤ scale2 m := by
      cases m with
      | zero => simp [scale2]
      | succ m => exact twice_pow_le (by omega) (by omega)
    rw [← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m).trans (by exact_mod_cast this)
theorem iterExp_le_ackermann {k R : ℕ} (h : 4 * k ≤ R) : X k R ≤ (A 1 R : ℕ) := (iterExp_le_natIterate k R).trans (Nat.cast_le.2 (iterate_tensor_pow_le_ack h))
theorem scaledIdealSubmodule.mono {b b' : ℝ} {D : Datum2} {y t P} (h : scaledIdealSubmodule b D y t P) (exists_injective_family_of_distinct_fibers : 0 ≤ b) (l : b ≤ b') : scaledIdealSubmodule b' D y t P := fun W w k => by
  obtain ⟨v, a, c, d, x, e, f, g⟩ := h W w k
  exact ⟨v, a, c, d, x, e, f, fun z m => (g z m).trans (mul_le_mul_of_nonneg_right l
    (not_lt.1 fun o => by nlinarith [g z m]))⟩

end PureShimuraBounds2.TorusRealizesGoodSet
