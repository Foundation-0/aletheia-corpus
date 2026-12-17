/- Reading edition
Develops multiplicativity, divisibility and power rules for adelic denominator bounds,
derives them from eigenvalue scaling conditions, and supplies polynomial growth constants
for linear combinations of bounded quantities.
-/

import P.PureShimura.I.IntegralSemisimpleAdjointEigenvalues
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2 PureShimura2.L
open Transfer4 (logT Lower2 queryKey)
section
variable {p n N N' : ℕ} {Lt : LieLattice2 n} {q : PrimesAwayFromP p} {c c' : ℤ} {h : Vec2 n ℚ_[q.1.1]} {τ τ' g : SquareMatrix n (HasBoundedProjectiveCoords p)}
theorem hasDenominatorBound.mul (a : hasDenominatorBound N τ) (b : hasDenominatorBound N' τ') : hasDenominatorBound (N * N') (τ * τ') := ⟨Nat.mul_pos a.1 b.1, a.2.1.mul b.2.1,
  boundedOne_iff_forall_prime.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (boundedOne_iff_forall_prime.1 a.2.2.1 q).densityOne_mul (boundedOne_iff_forall_prime.1 b.2.2.1 q),
  boundedOne_iff_forall_prime.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm, Nat.cast_mul, ← smul_mul_smul_comm]; exact (boundedOne_iff_forall_prime.1 b.2.2.2 q).densityOne_mul (boundedOne_iff_forall_prime.1 a.2.2.2 q)⟩
theorem hasDenominatorBound_one (h0 : 0 < N) : hasDenominatorBound N (1 : SquareMatrix n (HasBoundedProjectiveCoords p)) := boundedDenominator_of_scaled_entries h0 (mul_one _) fun _ => ⟨entrywiseBounded_one_natCast_smul one_entries_norm_le_one _, entrywiseBounded_one_natCast_smul one_entries_norm_le_one _⟩
theorem hasDenominatorBound.of_dvd2 (a : hasDenominatorBound N τ) (d : N ∣ N') (h0 : 0 < N') : hasDenominatorBound N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (hasDenominatorBound_one (Nat.pos_of_mul_pos_left h0))
theorem hasDenominatorBound.toPowerBounded (a : hasDenominatorBound N τ) : scaledPowersIntegral N τ := ⟨a.1, 1, one_pos, fun k => boundedOne_iff_forall_prime.2 fun q => by
  rw [Nat.cast_one, one_smul]; exact (boundedOne_iff_forall_prime.1 a.2.2.1 q).pow k⟩
theorem scaledPowersIntegral.mul (a : scaledPowersIntegral N τ) (b : scaledPowersIntegral N' τ') (k : Commute τ τ') : scaledPowersIntegral (N * N') (τ * τ') := by
  obtain ⟨a0, d, d0, a⟩ := a
  obtain ⟨hPos, d', d1, b⟩ := b
  refine ⟨Nat.mul_pos a0 hPos, d * d', Nat.mul_pos d0 d1, fun m => boundedOne_iff_forall_prime.2 fun q => ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ← smul_mul_smul_comm, ((k.smul_left _).smul_right _).mul_pow, ← smul_mul_smul_comm]
  exact (boundedOne_iff_forall_prime.1 (a m) q).densityOne_mul (boundedOne_iff_forall_prime.1 (b m) q)
theorem scaledPowersIntegral.of_dvd2 (a : scaledPowersIntegral N τ) (d : N ∣ N') (h0 : 0 < N') : scaledPowersIntegral N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (hasDenominatorBound_one (Nat.pos_of_mul_pos_left h0)).toPowerBounded (.one_right _)
theorem hasDenominatorBound_complexify {θ : SquareMatrix n ℚ} (a : Lower2 N θ) : hasDenominatorBound N (auxWidth p θ) := by
  obtain ⟨h0, h1, A, B, a, b⟩ := a
  have e : auxWidth p θ * auxWidth p θ⁻¹ = 1 := by rw [← adelic_map_mul, mul_nonsing_inv _ h1.isUnit, adelic_map_one]
  exact ⟨h0, .of_mul_eq_one _ e, boundedOne_iff_forall_prime.2 fun q => by rw [← complexify_natCast_smul, ← a]; exact int_matrix_entries_norm_le_one A,
    boundedOne_iff_forall_prime.2 fun q => by rw [inv_eq_right_inv e, ← complexify_natCast_smul, ← b]; exact int_matrix_entries_norm_le_one B⟩
variable (Lt q c h τ) in
def EquationsCompatible : Prop := (∀ q', q' ≠ q → localMatrixProj q' τ = 1) ∧ ∀ (x : Vec2 n ℚ_[q.1.1]) (i : ℤ), ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
  localMatrixProj q τ *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
theorem prime_cast_ne_zero3 (q : PrimesAwayFromP p) : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
theorem EquationsCompatible.mul (a : EquationsCompatible Lt q c h τ) (b : EquationsCompatible Lt q c' h τ') : EquationsCompatible Lt q (c + c') h (τ * τ') :=
  ⟨fun q' e => by rw [map_mul, a.1 q' e, b.1 q' e, mul_one], fun x i e => by
    rw [map_mul, ← mulVec_mulVec, b.2 x i e, mulVec_smul, a.2 x i e, smul_smul, add_mul, zpow_add₀ (prime_cast_ne_zero3 q), mul_comm]⟩
theorem EquationsCompatible.pow (a : EquationsCompatible Lt q c h τ) (k : ℕ) : EquationsCompatible Lt q (k * c) h (τ ^ k) := by
  induction k with
  | zero => exact ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul a
theorem EquationsCompatible.inv2 (a : EquationsCompatible Lt q c h τ) (e : τ' * τ = 1) : EquationsCompatible Lt q (-c) h τ' :=
  ⟨fun q' b => by rw [← Matrix.mul_one (localMatrixProj q' τ'), ← a.1 q' b, ← map_mul, e, map_one, a.1 q' b], fun x i b => by
    rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (prime_cast_ne_zero3 q)), ← mulVec_smul, ← a.2 x i b, mulVec_mulVec, ← map_mul, e,
      map_one, one_mulVec]⟩
theorem EquationsCompatible.mul_eq_smul_one_of_reverse (a : EquationsCompatible Lt q c h τ) (z : HasIntegralSplitAdjoint Lt h) (b : Lie.isAutomorphismMatrix Lt g) (f : localMatrixProj q g *ᵥ h = h) : Commute τ g := matrix_ext_of_local fun q' => by
  rw [map_mul, map_mul]
  by_cases e : q' = q
  · subst e
    refine matrix_eq_of_eq_on_eigenvectors z fun i x k => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, a.2 x i k, mulVec_smul, a.2 _ i (by rw [← mulVec_smul, ← k, harm.monoElt (isAutomorphism_component b q').2, f])]
  · rw [a.1 q' e, Matrix.mul_one, Matrix.one_mul]
theorem entrywiseBounded_primePow_smul {r : ℝ} {m : ℕ} (hm : ‖((q.1.1 ^ m : ℕ) : ℚ_[q.1.1])‖ * r ≤ 1) (a : centralizerAlgebra r (localMatrixProj q g)) (b : ∀ q', q' ≠ q → centralizerAlgebra 1 (localMatrixProj q' g))
    (q' : PrimesAwayFromP p) : centralizerAlgebra 1 (((q.1.1 ^ m : ℕ) : ℚ_[q'.1.1]) • localMatrixProj q' g) := by
  by_cases e : q' = q
  · subst e
    exact fun i j => (a.smul _ i j).trans hm
  · exact entrywiseBounded_one_natCast_smul (b q' e) _
theorem EquationsCompatible.exists_primePow_denominatorBound (a : EquationsCompatible Lt q c h τ) (e : τ * τ' = 1) : ∃ m, hasDenominatorBound (q.1.1 ^ m) τ := by
  obtain ⟨r, -, b⟩ := exists_pos_entrywiseBounded (localMatrixProj q τ)
  obtain ⟨s, -, b'⟩ := exists_pos_entrywiseBounded (localMatrixProj q τ')
  obtain ⟨m, hm⟩ := small q.1.1 (max r s)
  exact ⟨m, boundedDenominator_of_scaled_entries (pow_pos q.1.2.pos m) e fun q' =>
    ⟨entrywiseBounded_primePow_smul hm (fun i j => (b i j).trans (le_max_left _ _)) (fun q' f => a.1 q' f ▸ entrywiseBounded_one_matrix) q',
      entrywiseBounded_primePow_smul hm (fun i j => (b' i j).trans (le_max_right _ _)) (fun q' f => (a.inv2 (mul_eq_one_comm.1 e)).1 q' f ▸ entrywiseBounded_one_matrix) q'⟩⟩
theorem EquationsCompatible.toPowerBounded (a : EquationsCompatible Lt q c h τ) (z : HasIntegralSplitAdjoint Lt h) {A : ℕ}
    (b : ∀ (i : ℤ) x, x ≠ 0 → ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → 0 ≤ A + c * i) : scaledPowersIntegral (q.1.1 ^ A) τ := by
  obtain ⟨r, -, hr⟩ := z.rowSchedule
  obtain ⟨m, hm⟩ := small q.1.1 r
  refine ⟨pow_pos q.1.2.pos A, _, pow_pos q.1.2.pos m, fun k => boundedOne_iff_forall_prime.2 (entrywiseBounded_primePow_smul
    (g := (((q.1.1 ^ A : ℕ) : HasBoundedProjectiveCoords p) • τ) ^ k) hm (hr _ fun i x x0 e =>
    ⟨((q.1.1 : ℚ_[q.1.1]) ^ (A + c * i)) ^ k, ?_, ?_⟩) fun q' e => densityProperty.pow (q := q')
      (a := ((q.1.1 ^ A : ℕ) : HasBoundedProjectiveCoords p) • τ) (entrywiseBounded_one_natCast_smul (a.1 q' e ▸ entrywiseBounded_one_matrix : centralizerAlgebra 1 (localMatrixProj q' τ)) _) k)⟩
  · rw [norm_pow, norm_zpow]
    exact pow_le_one₀ (by positivity) (zpow_le_one₀ (norm_pos_iff.2 (prime_cast_ne_zero3 q)) (norm_natCast_le_one5 q _) (b i x x0 e))
  · rw [smul_pow, ← Nat.cast_pow, show localMatrixProj q (_ • τ ^ k) = (((q.1.1 ^ A) ^ k : ℕ) : ℚ_[q.1.1]) • localMatrixProj q (τ ^ k) from rfl, smul_mulVec,
      (a.pow k).2 x i e, smul_smul, zpow_add₀ (prime_cast_ne_zero3 q), mul_pow, mul_assoc, mul_comm (k : ℤ), _root_.zpow_mul]
    simp
end
theorem exists_growth_exponent_linear (A expo3 n : ℕ) : ∃ c, ∀ Z i j k : ℕ, 3 ≤ Z → i ≤ (3 * Z) ^ expo3 → j ≤ (3 * Z) ^ expo3 → k ≤ n →
    Le Z (A * (i + j) + k : ℕ) c :=
  ⟨_, fun Z i j k z a b d =>
    have hTwoLeZ : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
    have t := ((Le.c hTwoLeZ 3).digitIndex (j := 1) ⟨hTwoLeZ, Z.cast_nonneg, (pow_one _).ge⟩).hNormLeR expo3
    ((Le.c hTwoLeZ A).digitIndex ((t.of_nat_le a).add7 (t.of_nat_le b))).add7 ((Le.c hTwoLeZ n).of_nat_le d)⟩
variable {D : Datum2}
theorem thetaChar.nsmul_eq_zero_of_mem_kernel {t θ N} (exceptionRateNNReal : thetaChar D t θ N) {F : Type} [Field F] [CharZero F] {m : ℕ} (h0 : 0 < m) (v : Vec2 D.n F) :
    θ.map Rat.cast ^ m *ᵥ v = v ↔ ad D.L F (ratVecCast F (matrixCentralizer t)) *ᵥ v = 0 := by
  have e : ((θ ^ m - 1).map Rat.cast : SquareMatrix D.n F) = θ.map Rat.cast ^ m - 1 :=
    (map_sub (Rat.castHom F).mapMatrix _ _).trans (by rw [map_pow, map_one]; rfl)
  have k : ∀ x, (θ ^ m - 1) *ᵥ x = 0 ↔ ad D.L ℚ (matrixCentralizer t) *ᵥ x = 0 := fun x => by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, (exceptionRateNNReal.2.2 m h0).2]
  rw [ad_ratCast2, ← sub_eq_zero, show θ.map Rat.cast ^ m *ᵥ v - v = (θ ^ m - 1).map Rat.cast *ᵥ v by rw [e, sub_mulVec, one_mulVec]]
  exact ⟨kernel_inclusion_ratCast fun x => (k x).1, kernel_inclusion_ratCast fun x => (k x).2⟩
theorem thetaChar.y {t θ N y} (exceptionRateNNReal : thetaChar D t θ N) (hAdZero6 : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0) : normProduct.translateWitt θ y = y :=
  (pow_one (θ.map Rat.cast : SquareMatrix D.n ℝ) ▸ (exceptionRateNNReal.nsmul_eq_zero_of_mem_kernel one_pos y).2 (by rw [ad_mul_vec_antisymm, neg_eq_zero]; exact hAdZero6) :)
theorem thetaChar.pair2 (hSize22 : hasTranslationInvariantSize.FixingEndomorphismProperties) {t θ N y} (exceptionRateNNReal : thetaChar D t θ N) (hy : y ∈ D.X) (hAdZero6 : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0) {F : Type} [Field F]
    [CharZero F] {m : ℕ} (h0 : 0 < m) {A : SquareMatrix D.n F} (c : Commute A (θ.map Rat.cast)) : ∃ i ≤ D.n, ∀ k, 0 < k → ∀ v,
      (A * θ.map Rat.cast ^ (m * i)) ^ k *ᵥ v = v → ad D.L F (ratVecCast F (matrixCentralizer t)) *ᵥ v = 0 ∧ A ^ k *ᵥ v = v := by
  have s : tripleNormLimit (θ.map Rat.cast ^ m : SquareMatrix D.n F) := (tripleNormLimit.map (Rat.castHom F)
    (hSize22 D y hy θ exceptionRateNNReal.1.2.1.1 (denominatorBound_of_heightData exceptionRateNNReal.1).2.1 (exceptionRateNNReal.y hAdZero6)).2.1).adjoin_eq_ev (pow_mem (Algebra.self_mem_adjoin_singleton _ _) m)
  obtain ⟨i, a, b⟩ := exists_shift_fixed_of_commute (c.pow_right m) (fun k hK6 v e => by
    rw [sub_mulVec, one_mulVec, (exceptionRateNNReal.nsmul_eq_zero_of_mem_kernel h0 v).2 ((exceptionRateNNReal.nsmul_eq_zero_of_mem_kernel (Nat.mul_pos h0 hK6) v).1 (by rwa [pow_mul])), sub_self]) fun v e => by
    simp only [sub_mulVec, one_mulVec, sub_eq_zero] at e ⊢
    simpa using s.eq_zero_of_zsmul_eq_zero 1 (by simpa using e)
  refine ⟨i, a, fun k hK6 v e => ?_⟩
  rw [pow_mul] at e
  have := b k hK6 v e
  rw [((c.pow_right m).pow_right i).mul_pow, ← mulVec_mulVec, pow_mulVec_fixed (pow_mulVec_fixed this i)] at e
  exact ⟨(exceptionRateNNReal.nsmul_eq_zero_of_mem_kernel h0 v).1 this, e⟩
theorem thetaChar.perm_apply_eq_of_fixes_torsion {t θ N} (exceptionRateNNReal : thetaChar D t θ N) {F : Type} [Field F] [CharZero F] {g : SquareMatrix D.n F} (a : Lie.isAutomorphismMatrix D.L g) {m : ℕ} (h0 : 0 < m)
    (c : Commute g (θ.map Rat.cast ^ m)) : g *ᵥ ratVecCast F (matrixCentralizer t) = ratVecCast F (matrixCentralizer t) := by
  refine mulVec_eq_self_of_commute_ad (killing_det_ne_zero D.mem) a (ad_ratCast2 (F := F) (matrixCentralizer t) ▸ Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) ?_ c)
  have := Subalgebra.mem_map.2 ⟨_, (exceptionRateNNReal.2.2 m h0).1, (rfl : (Rat.castHom F).mapMatrix.toRatAlgHom _ = _)⟩
  rwa [AlgHom.map_adjoin, Set.image_singleton, map_pow] at this

theorem one_le_Co (grp : compatibleLevelsExist) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (red : AdaptedPolynomialBasis) (rat : RationalImageAndCanonicalHeightBound) (mem_ideal_of_weightedHomogeneous : PigeonholeBound) (gamma_components_separable_of_inputs : FrobeniusComponentsSemisimple) (keep : TransportPreservesAdmissible) (hStabFix : StabilizerFixesCentralizerModLevel) (size2 : PadicLogarithmGenerator) (theta_image_tagged_rank : FixedVectorsCommuteUnipotent)
    (hSize22 : hasTranslationInvariantSize.FixingEndomorphismProperties) : AuxiliaryPrimeStatement := fun D C g selectionMatrix => by
  obtain ⟨cG, hG, grp⟩ := grp D C g selectionMatrix
  obtain ⟨cI, hI, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g selectionMatrix
  obtain ⟨finiteness_branch_of_auxiliary_results, -, red⟩ := red D C g selectionMatrix
  obtain ⟨cRat, -, rat⟩ := rat D C g selectionMatrix
  obtain ⟨expo3, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g selectionMatrix
  obtain ⟨boundConst, -, gamma_components_separable_of_inputs⟩ := gamma_components_separable_of_inputs D C g selectionMatrix
  obtain ⟨relationDegreeBound, rowSchedule⟩ := exists_bounded_eigen D.n
  obtain ⟨hLowerBound, hCostLe⟩ := exists_growth_exponent_linear (cG * relationDegreeBound) expo3 (cI * D.n)
  refine ⟨cG + cI + finiteness_branch_of_auxiliary_results + cRat + expo3 + boundConst + hLowerBound + 3, by omega, fun p hp e eg hc q P b γ u h2 bs m0 hMod ⟨U₀, a0, hHundredLeLam⟩ cg => ?_⟩
  obtain ⟨gp, sub, -, -, tau⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨hFrame, hTransfer⟩ := inner_frame_apply_eq_matrix_sum p e eg (by omega)
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  have hThreeLtP : 3 < p := by omega
  have hBs := bs.2.2.2.1
  have u0 : (killingMatrix2 D.L ℚ).det ≠ 0 := killing_det_ne_zero D.mem
  have lq : ∀ M, ∀ k ∈ levelCongruenceSet D p M, centralizerAlgebra ‖(q.1.1 : ℚ_[q.1.1])‖ (localMatrixProj q k - 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[q.1.1] {localMatrixProj q k} ∧
      ∀ z, ad D.L _ a *ᵥ z = 0 ↔ localMatrixProj q k *ᵥ z = z := fun M k m a => size2 D _ _ h2 (isAutomorphism_component (hTransfer k m.1).1 q) fun i j => ⟨a i j, by
    rw [inv_eq_right_inv (B := localMatrixProj q k⁻¹) (by rw [← map_mul, K.gen_mul_inv hThreeLtP m.1, map_one])]
    exact boundedOne_iff_forall_prime.1 m.2.2 q i j⟩
  have hEvalNear : ∀ M, ∀ k ∈ levelCongruenceSet D p M, centralizerAlgebra ‖(M : ℚ_[q.1.1])‖ (localMatrixProj q k - 1) := fun M k m => by
    have := componentBounded_iff_entrywiseBounded.1 (congruentMod_iff_entry_bounds.1 m.2.1 q)
    rwa [map_sub, map_one] at this
  obtain ⟨a, a1, a2⟩ := lq 3 γ hBs (localImage_sub_one_bounded hMod q cg)
  obtain ⟨h, h', z, z', hScaledLe, hTagCapacity, hFirstIndexCard⟩ := hHundredLeLam a ((gamma_components_separable_of_inputs p e eg (by omega) P b γ bs q).adjoin_eq_ev a1)
    fun x m => invariant_of_adjoin (limit_preserves_ambientCone (keep D C _ _ u U₀ m0 a0) hMod q) a1 _ (ratCast_mem_ambientCone m)
  have hCommuteTransfer : ∀ M N, logT p M → ∀ θ ∈ LinearGroup D p, IntegralChangeOfBasis P (P.rightMulA θ) → hasDenominatorBound N θ → ∀ τ ∈ e.hImageMem4, Commute τ γ → Commute τ θ →
      ∃ i ≤ (M * N * p) ^ expo3, ∃ j ≤ (M * N * p) ^ expo3, i ≠ j ∧ ∃ κ ∈ levelCongruenceSet D p M, ∃ η ∈ e.hImageMem4, η = τ ^ i * κ * τ⁻¹ ^ j ∧ Commute η γ ∧
        Commute η θ ∧ IntegralChangeOfBasis P (P.rightMulA η) := fun M N l θ m r d τ m' k k' => by
    have t : ∀ (i : ℕ) {x}, Commute τ x → (τ ^ i)⁻¹ * x * τ ^ i = x := fun i x k => by
      rw [Matrix.mul_assoc, ← (k.pow_left i).eq, ← Matrix.mul_assoc, K.gen_inv_mul hThreeLtP (pow_mem_auxiliarySet (sub m') i), Matrix.one_mul]
    obtain ⟨i, one_le_I_two, j, hFirstCond, ne, κ, hKappaMem5, hKappa16, hPow6, hTrans8, hFinal23⟩ := mem_ideal_of_weightedHomogeneous p e eg (by omega) M N γ θ ℕ (Finset.range ((M * N * p) ^ expo3 + 1))
      (fun _ => P) (τ ^ ·) l (by simp) m fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1, r, pow_mem_auxiliarySet (sub m') i,
        by rw [t i k]; exact bounded_of_mem_levelSet_three hThreeLtP hBs, by rwa [t i k']⟩
    exact ⟨i, Finset.mem_range_succ_iff.1 one_le_I_two, j, Finset.mem_range_succ_iff.1 hFirstCond, ne, κ, hKappaMem5, _, hKappa16, by rw [inv_pow'], hPow6, hTrans8,
      ((r2 _ _).2 hFinal23).1⟩
  have lv : ∀ m, logT p (3 * q.1.1 ^ m) := fun m => ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos m), dvd_mul_right _ _,
    (K.finiteness_branch_of_auxiliary_results hThreeLtP).mul_left (K.wittAdditionPullback hp.out q m)⟩
  have hPowMem2 : ∀ x ∈ e.hImageMem4, ∀ k : ℕ, x ^ k ∈ e.hImageMem4 := fun x m k =>
    Nat.rec (pow_zero x ▸ gi.1) (fun k ih => pow_succ x k ▸ (gi.2 _ ih).2.2 _ m) k
  have hInvPowMul : ∀ τ ∈ e.hImageMem4, ∀ j : ℕ, τ⁻¹ ^ j * τ ^ j = 1 := fun τ m j => by rw [inv_pow', K.gen_inv_mul hThreeLtP (pow_mem_auxiliarySet (sub m) j)]
  have hLinearNe : ∀ {i j : ℕ}, i ≠ j → j * (-cG : ℤ) + i * cG ≠ 0 := fun {i j} ne f => ne (by
    have : (cG : ℤ) * i = cG * j := by linarith
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 hG.ne') this)
  constructor
  · obtain ⟨τ, hTauMem16, (hCoeffEq : EquationsCompatible D.L q cG h τ)⟩ := tau q h z
    obtain ⟨P₀, w, hUnit, hDiag⟩ := HasIntegralSplitAdjoint.x_transcendence_basis_of_generators z
    obtain ⟨r, hRelZero, monoElt⟩ := exists_pos_entrywiseBounded P₀
    obtain ⟨s, s0, bs'⟩ := exists_pos_entrywiseBounded P₀⁻¹
    obtain ⟨m, hm⟩ := small q.1.1 (s * r)
    have hConjNear : ∀ k ∈ levelCongruenceSet D p (3 * q.1.1 ^ (m + 1)), centralizerAlgebra ‖(q.1.1 : ℚ_[q.1.1])‖ (powAct (mul_inv_and_inv_mul hUnit).2 (mul_inv_and_inv_mul hUnit).1 (localMatrixProj q k) - 1) := fun k f => by
      rw [map_sub_one2]
      refine fun i j => ((bs'.mul (fun i j => (hEvalNear _ k f i j).trans (norm_natCast_le_of_dvd q (dvd_mul_left _ _))) s0.le (norm_nonneg _)).mul monoElt
        (by positivity) hRelZero.le i j).trans ?_
      rw [pow_succ, Nat.cast_mul, norm_mul]
      nlinarith [norm_nonneg (q.1.1 : ℚ_[q.1.1])]
    obtain ⟨i, -, j, -, ne, κ, hKappaMem5, η, hKappa16, hPow6, hTrans8, -, hFinal23⟩ := hCommuteTransfer _ 1 (lv (m + 1)) 1 (sub gi.1) (by rw [mulRight_one]; exact (r1 P bs.bounded_descent_of_flatness).1)
      (hasDenominatorBound_one one_pos) τ hTauMem16 (hCoeffEq.mul_eq_smul_one_of_reverse z (hTransfer γ hBs.1).1 ((a2 h).1 (by rw [ad_mul_vec_antisymm, hScaledLe, neg_zero]))) (.one_right _)
    have e1 : P₀⁻¹ * localMatrixProj q (τ⁻¹ ^ j) * (localMatrixProj q (τ ^ j) * P₀) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₀, ← map_mul, hInvPowMul τ hTauMem16, map_one, Matrix.one_mul, (mul_inv_and_inv_mul hUnit).2]
    have e2 : powAct e1 (mul_eq_one_comm.1 e1) (localMatrixProj q η) = (diagonal fun a => (q.1.1 : ℚ_[q.1.1]) ^ ((j * (-cG : ℤ) + i * cG) * w a)) *
        powAct (mul_inv_and_inv_mul hUnit).2 (mul_inv_and_inv_mul hUnit).1 (localMatrixProj q κ) := by
      simp only [powAct, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← Matrix.one_mul (diagonal _), ← (mul_inv_and_inv_mul hUnit).2, Matrix.mul_assoc _ P₀, ← mul_eq_mul_diagonal_of_eigencols fun a =>
        (((hCoeffEq.inv2 (K.gen_inv_mul hThreeLtP (sub hTauMem16))).pow j).mul (hCoeffEq.pow i)).2 _ _ (hDiag a), hPow6]
      simp only [map_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀, (mul_inv_and_inv_mul hUnit).1, Matrix.one_mul, ← Matrix.mul_assoc _ (localMatrixProj q (τ ^ j)), ← map_mul, hInvPowMul τ hTauMem16, map_one,
        Matrix.one_mul]
    refine ⟨η, hKappa16, hFinal23, hTrans8, fun k hK6 => theta_image_tagged_rank D _ _ (P₀ * (diagonal fun a => if w a = 0 then 1 else 0) * (P₀⁻¹ * localMatrixProj q (τ⁻¹ ^ j))) h
      (hFrame _ (hPowMem2 η hKappa16 k) q) (HasIntegralSplitAdjoint.hSignSq z) hTagCapacity ?_ fun v f f' => ?_⟩
    · rw [← Matrix.mul_assoc (ad D.L _ h), ← Matrix.mul_assoc (ad D.L _ h), mul_eq_mul_diagonal_of_eigencols hDiag, Matrix.mul_assoc P₀, diagonal_mul_diagonal,
        show (diagonal _ : SquareMatrix D.n ℚ_[q.1.1]) = 0 from diagonal_eq_zero.2 (funext fun a => by split_ifs <;> simp [*]),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← one_mulVec v, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, hyp (hConjNear κ hKappaMem5) (hConjNear _ (K.levelSet_inv_mem hThreeLtP hKappaMem5)) (by
        rw [← map_mul, ← map_mul, K.gen_inv_mul hThreeLtP hKappaMem5.1, map_one, map_one]) hK6 (j := D.n) (v := (P₀⁻¹ * localMatrixProj q (τ⁻¹ ^ j)) *ᵥ v) (by
          rw [← e2, ← map_pow, ← map_pow, map_sub_one2, ← map_pow, show powAct e1 _ _ = _ * _ * _ from rfl, mulVec_mulVec,
            Matrix.mul_assoc _ (localMatrixProj q (τ ^ j) * P₀), mul_eq_one_comm.1 e1, Matrix.mul_one, ← mulVec_mulVec]
          exact by rw [show (localMatrixProj q (η ^ k) - 1) ^ D.n *ᵥ v = 0 from f, mulVec_zero]) fun a o => ?_, mulVec_zero]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_zero P₀, (mulVec_injective_iff_isUnit.2 hUnit).eq_iff] at f'
      have := congrFun f' a
      rwa [mulVec_diagonal, if_pos ((mul_eq_zero.1 o).resolve_left (hLinearNe ne)), one_mul] at this
  · intro t θ N cN exceptionRateNNReal hAdZero6 hThetaComm2
    obtain ⟨h, z, hb, hKerIff⟩ := rowSchedule D.L _ h' u0 z'
    have hKerFixIff : ∀ x, ad D.L _ h *ᵥ x = 0 ↔ localMatrixProj q γ *ᵥ x = x := fun x => ((hKerIff x).symm.trans (hFirstIndexCard x).symm).trans (a2 x)
    obtain ⟨τ, hTauMem16, (hCoeffEq : EquationsCompatible D.L q cG h τ)⟩ := tau q h z
    have hCoeff := hCoeffEq.inv2 (K.gen_inv_mul hThreeLtP (sub hTauMem16))
    have hBound := limit_fixes_of_congruence hp.out hThreeLtP hMod (hStabFix D C _ _ u m0 t hAdZero6)
    have hComplexMem : auxWidth p θ ∈ LinearGroup D p := K.mem_gen_of_admissible exceptionRateNNReal.1
    have hFixH : localMatrixProj q (auxWidth p θ) *ᵥ h = h := (pow_one (θ.map Rat.cast : SquareMatrix D.n ℚ_[q.1.1]) ▸ (exceptionRateNNReal.nsmul_eq_zero_of_mem_kernel one_pos h).2 (by
      rw [ad_mul_vec_antisymm, (hKerFixIff _).2 (mulVec_adelicEmbed_eq_iff.1 hBound q), neg_zero]) :)
    have hPowGood : ∀ i : ℕ, IntegralChangeOfBasis P (P.rightMulA (auxWidth p θ ^ i)) := fun i => by
      induction i with
      | zero => rw [pow_zero, mulRight_one]; exact (r1 P bs.bounded_descent_of_flatness).1
      | succ i ih => exact (((r2 _ _).2 ih).2.1 ⟨P.y, _, P.E * normProduct.ratMatrixToComplex θ⁻¹⟩ (.inr ⟨N, cN, θ, exceptionRateNNReal.1, (exceptionRateNNReal.y hAdZero6).symm,
          by simp [CoordinateFamily.rightMulA, bs.1, pow_succ'], by rw [Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, K.admissible_inv_mul exceptionRateNNReal.1, rat_cast_single_one, Matrix.mul_one]; rfl⟩)).eventual_base_mem P.E
    have hSmulOne := hCoeffEq.mul_eq_smul_one_of_reverse z (hTransfer γ hBs.1).1 ((hKerFixIff h).1 (ad_mulVec_self h))
    have hScalar := hCoeffEq.mul_eq_smul_one_of_reverse z (hTransfer _ hComplexMem).1 hFixH
    have hComplexLevel : hasDenominatorBound N (auxWidth p θ) := hasDenominatorBound_complexify (denominatorBound_of_heightData exceptionRateNNReal.1)
    obtain ⟨i, one_le_I_two, j, hFirstCond, ne, κ, hKappaMem5, η, hKappa16, hPow6, hTrans8, hFinal23, hEtaSpec⟩ := hCommuteTransfer _ N (lv 1) _ hComplexMem (pow_one (auxWidth p θ) ▸ hPowGood 1) hComplexLevel τ hTauMem16 hSmulOne hScalar
    have hCommKappa : Commute κ γ := by
      have := (((commute_inv_of_isUnit (gi.2 _ hTauMem16).1 hSmulOne).pow_left i).mul_left hTrans8).mul_left (hSmulOne.pow_left j)
      rwa [hPow6, Matrix.mul_assoc, Matrix.mul_assoc, hInvPowMul τ hTauMem16, Matrix.mul_one, ← Matrix.mul_assoc, hInvPowMul τ hTauMem16, Matrix.one_mul] at this
    have hKappaTransfer := (hTransfer κ hKappaMem5.1).1
    have hKappaFix : localMatrixProj q κ *ᵥ h = h := by
      obtain ⟨x, -, hx⟩ := lq _ κ hKappaMem5 fun i j => (hEvalNear _ κ hKappaMem5 i j).trans (norm_natCast_le_of_dvd q ((dvd_pow_self _ one_ne_zero).mul_left _))
      have := (hx a).2 (mulVec_eq_self_of_commute_ad u0 (isAutomorphism_component hKappaTransfer q) (Algebra.commute_of_mem_adjoin_singleton_of_commute a1 (hCommKappa.map (localMatrixProj q))))
      exact (hx h).1 (by rw [ad_mul_vec_antisymm, (hKerIff x).1 ((hFirstIndexCard x).1 (by rw [ad_mul_vec_antisymm, this, neg_zero])), neg_zero])
    have T := (hCoeff.pow j).mul (hCoeffEq.pow i)
    have hEtaEq : η = τ⁻¹ ^ j * τ ^ i * κ := by
      rw [hPow6, ← ((hCoeff.pow j).mul_eq_smul_one_of_reverse z ⟨((gi.2 _ (hPowMem2 τ hTauMem16 i)).1).mul hKappaTransfer.1, harm.mul (hTransfer _ (pow_mem_auxiliarySet (sub hTauMem16) i)).1.2 hKappaTransfer.2⟩ (by
        rw [map_mul, ← mulVec_mulVec, hKappaFix, (hCoeffEq.pow i).2 h 0 (by simp [ad_mulVec_self])]; simp)).eq, Matrix.mul_assoc]
    have hScalarKappa := T.mul_eq_smul_one_of_reverse z hKappaTransfer hKappaFix
    have hKappaMem : κ ∈ levelCongruenceSet D p 3 := ⟨hKappaMem5.1, fun i j q' => (hKappaMem5.2.1 i j q').trans (norm_natCast_le_of_dvd q' (dvd_mul_right _ _)), hKappaMem5.2.2⟩
    obtain ⟨_, hy, -⟩ := bs.bounded_descent_of_flatness.1
    obtain ⟨k, hkPos, hkSpec⟩ := exceptionRateNNReal.pair2 hSize22 hy hAdZero6 hI (hFinal23.map (localMatrixProj q))
    have hPowMem : auxWidth p θ ^ (cI * k) ∈ e.hImageMem4 := pow_mul (auxWidth p θ) cI k ▸ hPowMem2 _ (hTransfer _ hComplexMem).2 k
    have hEtaProp2 := (gi.2 _ hKappa16).2.2 _ hPowMem
    have hqNPos : 0 < q.1.1 * N := Nat.mul_pos q.1.2.pos exceptionRateNNReal.1.1
    have hDvdPow : ∀ a b c, a + b ≤ c → q.1.1 ^ a * 1 * N ^ b ∣ (q.1.1 * N) ^ c := fun a b c f => by
      rw [mul_one, mul_pow]
      exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    have fx : ∀ m, 0 < m → ∀ v, localMatrixProj q η ^ m *ᵥ v = v → localMatrixProj q γ *ᵥ v = v := fun m m1 v f => by
      have hTransferQ := isAutomorphism_component (hTransfer _ (pow_mem_auxiliarySet (sub hKappa16) m)).1 q
      have hEtaPowFix : localMatrixProj q (η ^ m) *ᵥ h = h := map_pow (localMatrixProj q) η m ▸ pow_mulVec_fixed (by
        rw [hEtaEq, map_mul, ← mulVec_mulVec, hKappaFix, T.2 h 0 (by simp [ad_mulVec_self])]; simp) m
      refine (hKerFixIff v).1 (z.nsmul_eq_zero_of_mem_kernel (W := LinearMap.eqLocus (localMatrixProj q (η ^ m)).mulVecLin .id) (fun v (f : localMatrixProj q (η ^ m) *ᵥ v = v) =>
        (harm.monoElt hTransferQ.2 h v).trans (by rw [hEtaPowFix, f]; rfl)) (fun l hl v (f : localMatrixProj q (η ^ m) *ᵥ v = v) o => by_contra fun v0 => ?_) v (map_pow (localMatrixProj q) η m ▸ f :))
      replace f := congrArg norm f
      rw [hEtaEq, hScalarKappa.eq, hScalarKappa.symm.mul_pow, map_mul, ← mulVec_mulVec, centralizerAlgebra.first_joint_of_inputs (componentBounded_iff_entrywiseBounded.1 ((entry_bound_one_of_mem_levelSet hKappaMem q).1.pow m))
        (componentBounded_iff_entrywiseBounded.1 ((entry_bound_one_of_mem_levelSet hKappaMem q).2.pow m)) (by rw [← map_mul, hInvPowMul κ (mem_good_of_mem_levelSet hKappaMem), map_one]), (T.pow m).2 v l o, norm_smul,
        mul_eq_right₀ (norm_ne_zero_iff.2 v0), norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne] at f
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m1.ne') (hLinearNe ne)) hl f
    refine ⟨_, hEtaProp2, ((r2 _ _).2 (hPowGood _)).2.1 _ (.inl (mulRight_mulRight (P := P) _ _ ▸ ((r2 _ _).2 hEtaSpec).2.2 _ (sub hPowMem))),
      hTrans8.mul_left (Commute.pow_left (commute_of_fixes_offset exceptionRateNNReal.2.1 (hTransfer γ hBs.1).1 hBound).symm _), fun m m1 v v' f f' => ?_,
      mulVec_adelicEmbed_eq_iff.2 fun q' => exceptionRateNNReal.perm_apply_eq_of_fixes_torsion (isAutomorphism_component (hTransfer _ (sub hEtaProp2)).1 q') one_pos (pow_one (θ.map Rat.cast : SquareMatrix D.n ℚ_[q'.1.1]) |>.symm ▸
        (hFinal23.mul_left ((Commute.refl _).pow_left _)).map (localMatrixProj q')), ?_, ?_⟩
    · have t : ∀ v, localMatrixProj q ((η * auxWidth p θ ^ (cI * k)) ^ m) *ᵥ v = v → _ := fun v f => hkSpec m m1 v (by
        rwa [map_pow, map_mul, map_pow] at f)
      exact limit_component_fixes q hMod hThetaComm2 (t v f).1 (t v' f').1 (fx m m1 v (t v f).2) (fx m m1 v' (t v' f').2)
    · refine ((hEtaEq ▸ (T.toPowerBounded z (A := cG * relationDegreeBound * (i + j)) fun l x x0 o => ?_).mul (bounded_of_mem_levelSet_three hThreeLtP hKappaMem).toPowerBounded hScalarKappa).mul (hComplexLevel.pow _).toPowerBounded
        (hFinal23.pow_right _)).of_dvd2 (hDvdPow _ _ _ ?_) (pow_pos hqNPos _)
      · have := abs_le.1 (hb l x x0 o)
        have a1 := mul_nonneg (mul_nonneg cG.cast_nonneg i.cast_nonneg) (neg_le_iff_add_nonneg'.1 this.1)
        have a2 := mul_nonneg (mul_nonneg cG.cast_nonneg j.cast_nonneg) (sub_nonneg.2 this.2)
        push_cast
        linarith
      · rw [pow_one, mul_assoc 3, mul_assoc 3] at one_le_I_two hFirstCond
        exact_mod_cast (hCostLe _ i j _ (h2.trans_le ((Nat.le_mul_of_pos_right _ exceptionRateNNReal.1.1).trans (Nat.le_mul_of_pos_right _ hp.out.pos)))
          one_le_I_two hFirstCond (Nat.mul_le_mul_left _ hkPos)).up (j := cG + cI + finiteness_branch_of_auxiliary_results + cRat + expo3 + boundConst + hLowerBound + 3) (by omega)
    · obtain ⟨m, d⟩ := T.exists_primePow_denominatorBound (K.gen_mul_inv hThreeLtP (K.gen_mul_mem (pow_mem_auxiliarySet (K.gen_mul_inv_and_inv_mem hThreeLtP (sub hTauMem16)).2 j) (pow_mem_auxiliarySet (sub hTauMem16) i)))
      exact ⟨_, ((hEtaEq ▸ d.mul (bounded_of_mem_levelSet_three hThreeLtP hKappaMem)).mul (hComplexLevel.pow _)).of_dvd2 (hDvdPow _ _ _ le_rfl) (pow_pos hqNPos _)⟩

end PureShimura2.LatticeModel
