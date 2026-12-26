/- Reading edition
Combines determinant, adjugate and linear form estimates at infinite places to construct
auxiliary algebraic integers satisfying explicit height and exponent bounds.
-/

import P.ExplicitBounds.A.ArithmeticAuxiliaryDataRequirements
import P.ExplicitBounds.N.NormAndPlaceLogBounds
import P.ExplicitBounds.I.IntegerApproximationAtInfinitePlaces

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore


private theorem exp_add_exp_le_exp_add_one {a b : ℝ} (h : b ≤ a) : Real.exp a + Real.exp b ≤
    Real.exp (a + 1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem exp_sub_one_le_exp_sub_exp {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section NumberFields2
variable {F : Type} [Field F] [NumberField F]

private theorem log_house_le_of_place_bounds {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : HeightElimination.logHouse x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

private theorem place_coe_mul (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

private theorem place_sub_le_place_add (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem house_entry_le_matrix_house_bound2 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ matrixFamilyHouse B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

private theorem place_det_le_factorial_mul_pow {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

private theorem place_adjugate_le_factorial_mul_pow {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ}
    (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine place_det_le_factorial_mul_pow w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

private theorem place_linear_form_le {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (blockMatrixRow B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold blockMatrixRow
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem place_coord_le_of_matrix_bounds {d N : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hEntryBound6 : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, hPDef2⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← hPDef2]
  have hOneLeD5 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD5
  have hN : 0 < N := Fin.pos j
  have hNRealLowerBound : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := hPDef2 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hPlaceLe : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, hPDef2]
    exact place_det_le_factorial_mul_pow v M (hEntryBound6 v)
  have hlh : HeightElimination.logHouse M.det ≤ Real.log P := log_house_le_of_place_bounds (Real.log_nonneg hP1) hPlaceLe
  have hLowerBound2 := (norm_and_place_log_bounds d F hd M.det).2 hM w
  have hDetPos : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have hDetLower : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log hDetPos, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * HeightElimination.logHouse M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have hCramer : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have hProdBound : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← place_coe_mul, hCramer]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [place_coe_mul, hPDef2]
          exact mul_le_mul (place_adjugate_le_factorial_mul_pow w M hH (hEntryBound6 w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← hPDef2]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right hDetLower (apply_nonneg _ _)).trans hProdBound
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log hNRealLowerBound]
      ring

private theorem place_coe_pow_mul (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

private theorem coe_sum_ring_of_integers {d : ℕ} (s : Fin d → 𝓞 F) : ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ,
    (s ρ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end NumberFields2

set_option maxHeartbeats 1000000 in
theorem infinite_place_data_of_construction (hC : IntegerApproxRealPlaces) : InfinitePlaceDataExistence infinitePlaceHeightThreshold := by
  intro N q d t u hN F _ _ hd B hB fI y _hy c J hc1 hc2 hL hBound
  classical
  have hOneLeD5 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD5
  have hNRealLowerBound : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPos : (0 : ℝ) < N := by linarith
  have hOneLeH : 1 ≤ matrixFamilyHouse B := le_max_left _ _
  have hHPos : 0 < matrixFamilyHouse B := lt_of_lt_of_le one_pos hOneLeH
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hLogDiscr : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have hLogHNonneg : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg hOneLeH
  have hDefEq : matrixDiscriminantHeight B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixFamilyHouse B) := rfl
  have hOneLeB : 1 ≤ matrixDiscriminantHeight B := by linarith
  have hDiscTermEq : discLogBound F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [discLogBound, importedKappa3]
  have hDiscTermLe : discLogBound F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * matrixDiscriminantHeight B := by
    rw [hDiscTermEq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hDiscTermNonneg : 0 ≤ discLogBound F d := by rw [hDiscTermEq]; positivity
  obtain ⟨P, hPDef2⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * matrixFamilyHouse B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hPDef2 ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hOneLeH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hNLeMul : (N : ℝ) ≤ N * matrixDiscriminantHeight B := le_mul_of_one_le_right hNPos.le hOneLeB
  have hdLeMul : (d : ℝ) ≤ d * matrixDiscriminantHeight B := le_mul_of_one_le_right (by linarith) hOneLeB
  have hLogNLe : Real.log N ≤ N * matrixDiscriminantHeight B := by
    have := Real.log_le_sub_one_of_pos hNPos
    linarith
  have hLogBLe : Real.log (matrixFamilyHouse B) ≤ matrixDiscriminantHeight B := by linarith
  have pd : Real.log d ≤ d * matrixDiscriminantHeight B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have hLogPLe : Real.log P ≤ ((N : ℝ) ^ 2 + N) * matrixDiscriminantHeight B := by
    have hPLePow : P ≤ ((N : ℝ) * matrixFamilyHouse B) ^ N := by
      rw [hPDef2, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N)
          (pow_nonneg hHPos.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (matrixFamilyHouse B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * matrixFamilyHouse B) ^ N) := Real.log_le_log hP0 hPLePow
        _ = N * (Real.log N + Real.log (matrixFamilyHouse B)) := by
          rw [Real.log_pow, Real.log_mul hNPos.ne' hHPos.ne']
    have h2 : Real.log N + Real.log (matrixFamilyHouse B) ≤ N * matrixDiscriminantHeight B + matrixDiscriminantHeight B := by linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (matrixFamilyHouse B)) := h1
      _ ≤ N * (N * matrixDiscriminantHeight B + matrixDiscriminantHeight B) := mul_le_mul_of_nonneg_left h2 hNPos.le
      _ = ((N : ℝ) ^ 2 + N) * matrixDiscriminantHeight B := by ring
  have hLogPNonneg : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, hYDef⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have hYNonneg : 0 ≤ Y := by rw [hYDef]; positivity
  have hYLe : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * matrixDiscriminantHeight B := by
    have := mul_le_mul_of_nonneg_left hLogPLe (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [hYDef]
    linarith
  obtain ⟨Z, hZDef⟩ : ∃ Z : ℝ, Z = (importedKappa24 N d : ℝ) * matrixDiscriminantHeight B := ⟨_, rfl⟩
  have hsum : discLogBound F d + Y + Real.log N + Real.log (matrixFamilyHouse B) + Real.log d + 2 ≤ Z := by
    have hW : (importedKappa24 N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 +
        ((d : ℝ) + 1) * N +
        2 * N + d + 3 := by simp [importedKappa24]
    rw [hZDef, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (weightDenominator N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ weightDenominator N q d t := by
      unfold weightDenominator
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have hJLower : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (infinitePlaceHeightThreshold N q d t u : ℝ) = 8 * ((N : ℝ) + 1) * (e + 1) * (importedKappa24 N d : ℝ) := by
      simp [infinitePlaceHeightThreshold, he]
    rw [hc] at hBound
    rw [hZDef]
    linarith
  have hNeZNonneg : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg hNPos.le (by linarith)) (by linarith)
  have heZNonneg : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have hNZNonneg : 0 ≤ (N : ℝ) * Z := mul_nonneg hNPos.le (by linarith)
  have hEightNZLeJ : 8 * (N : ℝ) * Z ≤ J := by linarith
  have hTwoEZLeJ : 2 * e * Z ≤ J := by linarith
  have hZLeJ : Z ≤ J := by linarith
  have hJNonneg : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have hInvTwoENonneg : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have hYLeScaledJ : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith

  set l : ℝ := (importedKappa9 N q t : ℝ) with hl
  set s : ℝ := (importedKappa8 N q : ℝ) with hs
  set A : ℝ := (importedKappa11 N q d t : ℝ) with hA
  have hAEq : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, importedKappa11]
  have hlNonneg : 0 ≤ l := Nat.cast_nonneg _
  have hFourLeS : 4 ≤ s := by
    have : (4 : ℝ) ≤ (importedKappa8 N q : ℝ) := by
      unfold importedKappa8; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (importedKappa6 N q), Nat.cast_nonneg (α := ℝ) (importedKappa7 N q)]
    linarith
  have hg : ∀ w, infinitePlaceWeightSum q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have hSumCLeN : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hNegLeSumC : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => hc2 w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hNSqLeDNSq : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have hdNSqNonneg : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have hScaledNLe : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) :=
      mul_le_mul_of_nonneg_right hN2 (by linarith)
  have hlNLe : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 hlNonneg
  have hFourDNSqLe : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left hFourLeS hdNSqNonneg
    linarith
  have hDNSqLNonneg : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg hdNSqNonneg hlNonneg
  have hdNLeDNSq : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have hNSNonneg : 0 ≤ (N : ℝ) * s := mul_nonneg hNPos.le (by linarith)
  have hA1 : 1 ≤ A := by rw [hAEq]; linarith
  have hOneLeASub : ∀ w, 1 ≤ A - infinitePlaceWeightSum q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hSumCLeN w) hlNonneg
    rw [hg, hAEq]
    linarith
  have G2 : ∀ w, 1 ≤ A + infinitePlaceWeightSum q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hNegLeSumC w) hlNonneg
    rw [hg, hAEq]
    linarith
  have hDiffLeTwoASub : ∀ w v, infinitePlaceWeightSum q t (c w) - infinitePlaceWeightSum q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (hSumCLeN w) hlNonneg
    have h2 := mul_le_mul_of_nonneg_left (hNegLeSumC v) hlNonneg
    rw [hg, hg, hAEq]
    linarith
  have hTwoLeTwoAAdd : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := hc2 w i
    rw [hAEq]
    linarith
  have hJLeASubMulJ : ∀ w, J ≤ (A - infinitePlaceWeightSum q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (hOneLeASub w)) hJNonneg
    linarith
  have hJLeAAddMulJ : ∀ w, J ≤ (A + infinitePlaceWeightSum q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) hJNonneg
    linarith
  have hDiffMulJLe : ∀ w v, (infinitePlaceWeightSum q t (c w) - infinitePlaceWeightSum q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (hDiffLeTwoASub w v) hJNonneg
  have hTwoJLe : ∀ w i, 2 * J ≤ (2 * A + c w i) * J :=
      fun w i => mul_le_mul_of_nonneg_right (hTwoLeTwoAAdd w i) hJNonneg
  have hJLeAMulJ : J ≤ A * J := le_mul_of_one_le_left hJNonneg hA1

  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, hThetaSpec⟩ := hC d F hd (fun w => Real.exp ((A - infinitePlaceWeightSum q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - infinitePlaceWeightSum q t (c v)) * J)| ≤
      Real.exp (discLogBound F d) := fun v => hThetaSpec v
  have hExistsEps : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (discLogBound F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose epsilonChoice hExistsEps using hExistsEps
  obtain ⟨ε, hEpsDef⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then epsilonChoice ρ else 0 :=
    ⟨_, rfl⟩
  have hEpsZeroOfNotMem : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by rw [hEpsDef]; simp only [if_neg h]
  have hEpsilonApprox : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤
      Real.exp (discLogBound F d) := fun v => by
    have h := hExistsEps (num v) v
    rw [if_pos rfl] at h
    rw [hEpsDef]
    simp only [if_pos (Set.mem_range_self v)]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (discLogBound F d) :=
      fun ρ v h => by
    rw [hEpsDef]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [if_pos hρ]
      have h2 := hExistsEps ρ v
      rw [if_neg h, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [if_neg hρ, RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact (Real.exp_pos _).le
  have hDiscLogLeTwoAJ : discLogBound F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have hEpsDiagLe : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (hEpsilonApprox v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (discLogBound F d)).trans
      (exp_add_exp_le_exp_add_one (by linarith))
  have hExpLeEpsDiag : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (hEpsilonApprox v)).2
    exact (exp_sub_one_le_exp_sub_exp (b := discLogBound F d) (by linarith)).trans (by linarith)
  have hEpsLe : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact hEpsDiagLe v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have hThetaUpper : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - infinitePlaceWeightSum q t (c v)) * J + 1) :=
      fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by
        linarith : v (θ : F) ≤ Real.exp ((A - infinitePlaceWeightSum q t (c v)) * J) + Real.exp (discLogBound F d)).trans
      (exp_add_exp_le_exp_add_one (by linarith [hJLeASubMulJ v]))
  have hThetaLower : ∀ v : InfinitePlace F, Real.exp ((A - infinitePlaceWeightSum q t (c v)) * J - 1) ≤ v (θ : F) :=
      fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (exp_sub_one_le_exp_sub_exp (b := discLogBound F d) (by linarith [hJLeASubMulJ v])).trans (by linarith)
  have hBEntryLe : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ matrixFamilyHouse B :=
    fun v f i j => (infinite_place_le_house _ v).trans (house_entry_le_matrix_house_bound2 B f i j)
  have hCastSumMul : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) =
      blockMatrixRow B f i (fun j => ((y b j : 𝓞 F) : F)) := by
    intro f i b
    simp only [blockMatrixRow, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := place_coord_le_of_matrix_bounds hd v (B (fI v)) (hB (fI v)) hOneLeH (fun v' => hBEntryLe v' (fI v)) (y b)
      (R := J) (fun i => by
        rw [hCastSumMul]
        have := mul_le_mul_of_nonneg_right (hc1 v i) hJNonneg
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← hPDef2] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [hYDef]; linarith))
  have hEpsilonSumUpper : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤
      Real.exp (2 * A * J + 1 + Real.log d) := fun v => by
    rw [coe_sum_ring_of_integers]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ placeIndex : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => hEpsLe ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.exp_add (2 * A * J + 1),
          Real.exp_log (by linarith)]
        ring
  have hEpsilonSumLower : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) : F) :=
      fun v => by
    rw [coe_sum_ring_of_integers, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have hErasedSumUpper : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤
        Real.exp (discLogBound F d + Real.log d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ placeIndex ∈ Finset.univ.erase (num v), Real.exp (discLogBound F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (discLogBound F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (discLogBound F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := place_sub_le_place_add v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := exp_sub_one_le_exp_sub_exp (a := 2 * A * J - 1) (b := discLogBound F d + Real.log d)
        (by linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [hExpLeEpsDiag v]

  have hPlacePowMulEq : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ weightDenominator N q d t * v (θ : F) := fun v => place_coe_pow_mul v _ _ _
  have hPlacePowMulPos : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ : 𝓞 F) : F) := fun v => by
    rw [hPlacePowMulEq]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (hEpsilonSumLower v)) _)
      ((Real.exp_pos _).trans_le (hThetaLower v))
  refine ⟨num, ε, θ, ⟨num.injective, hEpsZeroOfNotMem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro b i
    refine log_house_le_of_place_bounds (mul_nonneg (by positivity) hJNonneg) fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    intro ρ
    refine log_house_le_of_place_bounds (mul_nonneg (by linarith) hJNonneg) fun v => (hEpsLe ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    refine log_house_le_of_place_bounds (mul_nonneg (by linarith) hJNonneg) fun v => (hThetaUpper v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [hJLeAAddMulJ v])
  ·
    intro w i b
    refine log_house_le_of_place_bounds (mul_nonneg (by linarith [hTwoLeTwoAAdd w i]) hJNonneg) fun v => ?_
    rw [place_coe_mul, hCastSumMul]
    by_cases hWitness : v = w
    · subst hWitness
      calc v (ε (num v) : F) * v (blockMatrixRow B (fI v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (hEpsDiagLe v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hNonzero : num v ≠ num w := fun h => hWitness (num.injective h)
      calc v (ε (num w) : F) * v (blockMatrixRow B (fI w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (discLogBound F d) * ((N : ℝ) * matrixFamilyHouse B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v hNonzero)
              (place_linear_form_le B (fI w) i v (y b) hHPos.le (fun j => hBEntryLe v _ i j)
                  (fun j => hyv v b j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (discLogBound F d + Real.log N + Real.log (matrixFamilyHouse B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log hNPos, Real.exp_log hHPos]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hTwoJLe w i])
  ·
    intro w
    refine log_house_le_of_place_bounds (mul_nonneg (by linarith [hOneLeASub w]) hJNonneg) fun v => ?_
    rw [place_coe_mul]
    by_cases hWitness : v = w
    · subst hWitness
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - infinitePlaceWeightSum q t (c v)) * J + 1) :=
            mul_le_mul (hEpsDiagLe v) (hThetaUpper v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hNonzero : num v ≠ num w := fun h => hWitness (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (discLogBound F d) * Real.exp ((A - infinitePlaceWeightSum q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v hNonzero) (hThetaUpper v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [hDiffMulJLe w v]
  ·
    have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have hHalfJ : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have hLogTermLeEZ : e * (1 + Real.log d) ≤ e * Z :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine log_house_le_of_place_bounds (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith))
      hJNonneg) fun v => ?_
    rw [hPlacePowMulEq]
    have hThetaLeExpTwoAJ : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (hThetaUpper v).trans (Real.exp_le_exp.mpr (by linarith [hJLeAAddMulJ v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ weightDenominator N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ weightDenominator N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (hEpsilonSumUpper v) _) hThetaLeExpTwoAJ (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  ·
    intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := hPlacePowMulPos v
    rw [h0] at hpos
    simp at hpos

  ·
    have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have hLogProdLower : ∀ v : InfinitePlace F, (2 * A * J - 2) * e + ((A - infinitePlaceWeightSum q t (c v)) * J - 1) ≤
        Real.log (v (((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (hEpsilonSumLower v)
      have hThetaPos := (Real.exp_pos _).trans_le (hThetaLower v)
      rw [hPlacePowMulEq, Real.log_mul (pow_pos hs0 _).ne' hThetaPos.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (hEpsilonSumLower v)
      have h2 : (A - infinitePlaceWeightSum q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le hThetaPos).mpr (hThetaLower v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have hSumMultEqD : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult :
        ℝ) * ((2 * A * J - 2) * e + ((A - infinitePlaceWeightSum q t (c v)) * J - 1))
        = ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have hTwoEAddOneLeJ : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have hdTwoEAddOneLe : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left hTwoEAddOneLeJ (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (hPlacePowMulPos v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult :
          ℝ) * ((2 * A * J - 2) * e + ((A - infinitePlaceWeightSum q t (c v)) * J - 1)) := by
          rw [hsplit, hSumMultEqD]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hLogProdLower v) (Nat.cast_nonneg _)

theorem infinite_place_data_exists : InfinitePlaceDataExistence infinitePlaceHeightThreshold :=
  infinite_place_data_of_construction approximate_place_values

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
