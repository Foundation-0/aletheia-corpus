/- Reading edition
Shows homomorphism powers remain homomorphisms, clears denominators of adjoint matrices by
the Killing determinant, and begins proving the theta analytic continuation statement from
logarithmic weights.
-/

import P.PureShimura.A.ArithmeticMonodromyReductionSteps
import P.PureShimura.F.FrobeniusNormNilpotentBounds
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.PadicLevelBounds.Bounds22
open Matrix Finset
open L (harm twistMatrix)
open SubdataAndModularForms (hPolar)
open W (reindexRat realSquareMatrix)
open scoped Matrix.Norms.Frobenius

theorem hasHomogeneousRepresentation_pow {n : ℕ} {L : LieLattice2 n} {R : Type} [CommRing R] {g : SquareMatrix n R} (h : harm L g) (j : ℕ) : harm L (g ^ j) := by
  induction j with
  | zero => exact fun x => by simp
  | succ j i => rw [pow_succ]; exact i.mul h
theorem inner_frame_apply_eq_matrix_sum (D : Datum2) {E : SquareMatrix D.n ℤ} {a₀ : Vec2 D.n ℚ} (h : (Int.castRingHom ℚ).mapMatrix E = ad D.L ℚ a₀) :
    ∃ a, matrixCentralizer a = ((killingMatrix2 D.L ℤ).det : ℚ) • a₀ := by
  have k : killingMatrix2 D.L ℚ = (Int.castRingHom ℚ).mapMatrix (killingMatrix2 D.L ℤ) := rfl
  have b : matrixCentralizer (fun i => (D.L.c i * E).trace) = killingMatrix2 D.L ℚ *ᵥ a₀ := funext fun i => by
    have := L.killing_eq_trace_ad_mul (L := D.L) (Pi.single i 1) a₀
    rw [single_one_dotProduct, ← h, show ad D.L ℚ (Pi.single i 1) = (Int.castRingHom ℚ).mapMatrix (D.L.c i) from
      (Fintype.linearCombination_apply_single ℚ _ i 1).trans (one_smul _ _), ← map_mul] at this
    exact (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).trans this.symm
  refine ⟨(killingMatrix2 D.L ℤ).adjugate *ᵥ fun i => (D.L.c i * E).trace, (funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i).trans ?_⟩
  change (Int.castRingHom ℚ).mapMatrix _ *ᵥ matrixCentralizer _ = _
  rw [b, mulVec_mulVec, k, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]

theorem projection_bounds : ThetaAnalyticContinuation := by
  intro n
  obtain ⟨w, baseIndicator, hWidthBound, hw⟩ := exists_log_coeffs_ad_derivation n
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, (s : ℝ) = ∑ k ∈ range (n + 1), |(w k : ℝ)| :=
    ⟨∑ k ∈ range (n + 1), (w k).natAbs, by simp [Nat.cast_natAbs]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = 6 * m ^ 2 * m * (s ^ 2 + 1) := ⟨6 * m ^ 2 * m * (s ^ 2 + 1), by push_cast; rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℝ) = (1 + 6 * m ^ 2) ^ n * n := ⟨(1 + 6 * m ^ 2) ^ n * n, by push_cast; rfl⟩
  refine ⟨(3 + (K + B)) * 2, fun D nn y hy g h => ?_⟩
  have hDimSuccLeM : (D.n : ℝ) + 1 ≤ m := by rw [hm]; exact_mod_cast Nat.succ_le_succ nn
  have m1 : (1 : ℝ) ≤ m := le_trans (le_add_of_nonneg_left D.n.cast_nonneg) hDimSuccLeM
  have p : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨φ, tr, adj, nil⟩ := isNilpotent_of_contracting_adjoint_powers (P := -(killingMatrix2 D.L ℝ * twistMatrix D.L y)) p.2
  have tt := L.involution_mul_self p.1
  have a1 : ∀ v, φ (-ad D.L ℝ (twistMatrix D.L y *ᵥ v)) = (φ (ad D.L ℝ v))ᵀ := fun v => adj _ _ (by
    rw [(L.isAut_involution p.1).ad_mulVec_eq_conj tt, neg_mul_neg, mul_neg, ← mul_assoc _ (killingMatrix2 _ _), L.ad_transpose_killing, neg_mul, neg_neg, mul_assoc, ← mul_assoc (twistMatrix _ _),
      ← mul_assoc (twistMatrix _ _), tt, one_mul, mul_assoc])
  have a2 : ∀ v, hPolar D y v = ‖φ (ad D.L ℝ v)‖ ^ 2 := fun v => by
    rw [normSq2, ← a1, ← map_mul, tr, mul_neg, trace_neg, ← L.killing_eq_trace_ad_mul, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  have a3 : ∀ G G', harm D.L G → G * G' = 1 → φ (twistMatrix D.L y * G' * twistMatrix D.L y) = (φ G)ᵀ := fun G G' a e => adj _ _ (by
    have := congrArg (· * G') (a.killingMatrix2 e)
    simp only [mul_assoc _ G, e, mul_one] at this
    rw [mul_neg, ← mul_assoc Gᵀ, this, neg_mul, mul_assoc, ← mul_assoc (twistMatrix _ _), ← mul_assoc (twistMatrix _ _), tt, one_mul, mul_assoc])
  have hMatrixMulInv : ∀ g : FiniteGrowthAlgebra D.n, realSquareMatrix g.1 * realSquareMatrix g⁻¹.1 = 1 := fun g => (L.ratMatrixToReal_mul _ _).symm.trans ((congrArg realMatrix g.mul_inv).trans L.realMatrix_one)
  have hG : harm D.L (realSquareMatrix g.1) := L.realMatrix_mul_ad_eq_ad_mul h
  rw [a2]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ‖φ (ad D.L ℝ (reindexRat g.1 y - y))‖ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ norm_nonneg _
  have gp : ε ≤ 1 → ‖φ (realSquareMatrix g.1) * (φ (realSquareMatrix g.1))ᵀ - 1‖ ≤ 6 * m ^ 2 * ε := by
    have hPhiEqOneAdd : ∀ x, φ (twistMatrix D.L x) = 1 + (2 : ℝ) • φ (ad D.L ℝ x) ^ 2 := fun x => by rw [twistMatrix, map_add, map_one, map_smul, map_pow]
    rw [hε]
    refine norm_mul_transpose_sub_one_le hDimSuccLeM (J := φ (ad D.L ℝ y)) (by rw [← a1, L.involution_mulVec_self, map_neg]) (hPhiEqOneAdd y) (by rw [← map_mul, tt, map_one]) ?_
    rw [← map_add, ← L.ad_add, add_sub_cancel, ← hPhiEqOneAdd, ← a3 _ _ hG (hMatrixMulInv g), ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, ← hG.twistMatrix (hMatrixMulInv g)]
    rfl
  rw [← hε]
  refine ⟨fun e j hIndexCondition => ?_, fun Z ⟨γ, l, e⟩ hScaleBound => ?_⟩
  · have e1 : ε ≤ 1 := by nlinarith
    have e2 : realSquareMatrix (g ^ j).1 = realSquareMatrix g.1 ^ j := (congrArg realSquareMatrix (Units.val_pow_eq_pow_val _ _)).trans (map_pow (Rat.castHom ℝ).mapMatrix _ _)
    have := norm_pow_sq_le_of_near_orth ((gp e1).trans (mul_le_of_le_one_right (by positivity) e1)) j
    rw [← map_pow, ← e2, normSq2, ← a3 _ _ (e2 ▸ hasHomogeneousRepresentation_pow hG j) (hMatrixMulInv _), ← map_mul, tr, trace_mul_comm] at this
    refine this.trans (le_trans (b := (B : ℝ)) ?_ (Nat.cast_le.2 (show B ≤ (3 + (K + B)) * 2 by omega)))
    rw [hB]
    exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hIndexCondition) (by exact_mod_cast nn) (by positivity) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (killingMatrix2 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ Nat.cast_nonneg _
  have hZNonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z + d + 2 := ⟨_, rfl⟩
  rw [← hd, ← hY, pow_mul, ← mul_pow, sq_lt_one_iff₀ (by rw [hY]; positivity), pow_add, mul_assoc] at hScaleBound
  have hYCubeMulLtOne : Y ^ 3 * (K * ε) < 1 := by
    refine lt_of_le_of_lt ?_ hScaleBound
    have : (K : ℝ) ≤ Y ^ (K + B) := le_trans (b := 2 ^ (K + B)) (by exact_mod_cast (Nat.le_add_right K B).trans Nat.lt_two_pow_self.le)
      (pow_le_pow_left₀ two_pos.le (by linarith) _)
    have : 0 ≤ Y := by linarith
    gcongr
  obtain ⟨η, hη⟩ : ∃ η, η = 6 * m ^ 2 * ε := ⟨_, rfl⟩
  rw [hK, show 6 * m ^ 2 * m * (s ^ 2 + 1) * ε = (s ^ 2 + 1) * (η * m) by rw [hη]; ring] at hYCubeMulLtOne
  have hEpsLeEta : ε ≤ η := hη ▸ le_mul_of_one_le_left ε0 (by nlinarith)
  have hEtaLeEtaMulM : η ≤ η * m := le_mul_of_one_le_right (ε0.trans hEpsLeEta) m1
  have hEtaMulMNonneg : 0 ≤ η * m := (ε0.trans hEpsLeEta).trans hEtaLeEtaMulM
  have hEtaMulMLeOne : η * m ≤ 1 := ((le_mul_of_one_le_left hEtaMulMNonneg (by nlinarith [sq_nonneg (s : ℝ)])).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))).trans hYCubeMulLtOne.le
  replace gp := hη ▸ gp (by linarith)
  choose T hT using (((L.canonical_heights_holds3 D 3).1 γ).1 l).2
  have e0 : γ.1 = 1 + 3 • of T := Matrix.ext fun i j => (eq_add_of_sub_eq' (hT i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
  obtain ⟨N, hN⟩ : ∃ N, N = (Int.castRingHom ℚ).mapMatrix (3 • of T) := ⟨_, rfl⟩
  have e1 : g.1 = 1 + N := by rw [← e, hN, ← map_one (Int.castRingHom ℚ).mapMatrix, ← map_add, ← e0]; rfl
  have e2 : φ (realSquareMatrix g.1) = 1 + φ (realSquareMatrix N) := by
    rw [← map_one φ, ← map_add, e1]; exact congrArg φ ((map_add (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg (· + _) (map_one _)))
  have n1 : IsNilpotent N := hN ▸ ((nil _ (small (gp.trans (hEtaLeEtaMulM.trans hEtaMulMLeOne)) (e2.trans (congrArg _ ((congrArg φ (Matrix.ext fun i j => by
    simp [hN, realSquareMatrix])).trans (map_smul _ _ _)))))).smul 3).map _
  have hTraceConsequence := sq_norm_le_of_near_orthogonal hDimSuccLeM gp e2 (isNilpotent_trace_of_isNilpotent ((n1.map (Rat.castHom ℝ).mapMatrix).map φ)).eq_zero
  have hPowZero := pow_eq_zero_of_le nn (pow_card_eq_zero_of_isNilpotent n1)
  obtain ⟨f1, f2, hSeriesCondition⟩ := weighted_nilpotent_sum_props (w := fun k => w k) hPowZero (by simp [baseIndicator]) (by simpa using hWidthBound)
  obtain ⟨a₀, ha⟩ := L.exists_ad_of_derivation D.mem (hw _ (L.adLinear D.L ℚ) N _ hPowZero rfl (e1 ▸ hasHomogeneousRepresentation_pow h.1))
  obtain ⟨a, hASpec⟩ := inner_frame_apply_eq_matrix_sum D (E := ∑ k ∈ range (n + 1), w k • (3 • of T) ^ k) (a₀ := a₀) (by
    simp only [map_sum, map_zsmul, map_pow, ← hN, ← ha, Int.cast_smul_eq_zsmul])
  have hAdEq := (congrArg (ad D.L ℚ) hASpec).trans (L.ad_smul _ _)
  rw [← ha] at hAdEq
  refine ⟨a, hAdEq ▸ f1.smul _, hAdEq ▸ Submodule.smul_mem _ _ (by simpa only [Units.val_pow_eq_pow_val, e1] using hSeriesCondition), ?_, fun z => ?_⟩
  · have hPhiAdEqSum : φ (ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer a))) = ((killingMatrix2 D.L ℤ).det : ℝ) • ∑ k ∈ range (n + 1), (w k : ℝ) • φ (realSquareMatrix N) ^ k := by
      rw [L.ad_rat_cast_real, hAdEq]
      change φ ((Rat.castHom ℝ).mapMatrix _) = _
      simp only [Int.cast_smul_eq_zsmul, map_zsmul, map_sum, map_pow]
      rfl
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le4 (A := φ (realSquareMatrix N)) (w := fun k => w k) (by nlinarith [norm_nonneg (φ (realSquareMatrix N))]) (by simp [baseIndicator])
      (range (n + 1))) 2
    rw [← hs', mul_pow] at this
    rw [a2, hPhiAdEqSum, norm_smul, mul_pow, Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← hd, ← mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul ?_ (this.trans (mul_le_mul (by linarith) hTraceConsequence (sq_nonneg _) (by positivity))) (sq_nonneg _)
      (pow_nonneg (by linarith) _)) hYCubeMulLtOne
    rw [pow_succ' Y]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ d0 (by linarith) _) (sq_nonneg _) (by linarith)
  · rw [z, show matrixCentralizer (0 : Vec2 D.n ℤ) = 0 from funext fun _ => Int.cast_zero, L.ad_zero] at hAdEq
    have := f2 ((smul_eq_zero.1 hAdEq.symm).resolve_left fun z => L.killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det _).symm.trans z))
    exact Units.ext (by rw [e1, this, add_zero, Units.val_one])
end PureShimura2.PadicLevelBounds.Bounds22
