/- Reading edition
Proves an elementary polynomial comparison bound and combines group, reduction, symmetry,
separability and pigeonhole inputs to derive commuting elements at auxiliary primes.
-/

import P.PureShimura.A.AdelicDenominatorBoundsAndGrowth
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.S.SmallIntegerModelsAndGradings
import P.PureShimura.G.GaloisTorusReductionAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2 PureShimura2.L
open Transfer4 (logT Lower2 queryKey)
section
variable {p n N N' : ℕ} {Lt : LieLattice2 n} {q : PrimesAwayFromP p} {c c' : ℤ} {h : Vec2 n ℚ_[q.1.1]} {τ τ' g : SquareMatrix n (HasBoundedProjectiveCoords p)}
end
theorem polynomial_index_bound (A expo3 n : ℕ) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition A).conj2 ((PureShimuraBounds2.Y.Condition expo3).conj2 (PureShimuraBounds2.Y.Condition n))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun c => ∀ Z i j k : ℕ, 3 ≤ Z → i ≤ (3 * Z) ^ expo3 → j ≤ (3 * Z) ^ expo3 → k ≤ n →
    Le Z (A * (i + j) + k : ℕ) c :=
  ⟨_, fun Z i j k z a b d =>
    have hTwoLeZ : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
    have t := ((Le.c hTwoLeZ 3).digitIndex (j := 1) ⟨hTwoLeZ, Z.cast_nonneg, (pow_one _).ge⟩).hNormLeR expo3
    ((Le.c hTwoLeZ A).digitIndex ((t.of_nat_le a).add7 (t.of_nat_le b))).add7 ((Le.c hTwoLeZ n).of_nat_le d)⟩
variable {D : Datum2}
theorem auxiliary_prime_commuting_of_inputs (grp : GroupStructureAndHeckeTori) (inner_frame_apply_eq_matrix_sum : AuxiliaryGeneratorsAreAutomorphisms) (red : IsogenyRelationAxioms) (rat : ExpansionTermSymmetries) (mem_ideal_of_weightedHomogeneous : PigeonholeIsogenyCollision) (gamma_components_separable_of_inputs : ExpansionCoordinatesSeparable) (keep : TransportPreservesAdmissible) (hStabFix : StabilizerFixesCentralizerModLevel) (size2 : PadicLogarithmGenerator) (theta_image_tagged_rank : FixedVectorsCommuteUnipotent)
    (hSize22 : hasTranslationInvariantSize.FixingEndomorphismProperties) : AuxiliaryPrimeCommutingElements := fun D C g selectionMatrix => by
  obtain ⟨cG, hG, grp⟩ := grp D C g selectionMatrix
  obtain ⟨cI, hI, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g selectionMatrix
  obtain ⟨finiteness_branch_of_auxiliary_results, -, red⟩ := red D C g selectionMatrix
  obtain ⟨cRat, -, rat⟩ := rat D C g selectionMatrix
  obtain ⟨expo3, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g selectionMatrix
  obtain ⟨cG2, -, gamma_components_separable_of_inputs⟩ := gamma_components_separable_of_inputs D C g selectionMatrix
  obtain ⟨relationDegreeBound, rowSchedule⟩ := exists_small_eigenvalue_grading D.n
  obtain ⟨lowerBoundConst, hCostLeSize⟩ := polynomial_index_bound (cG * relationDegreeBound) expo3 (cI * D.n)
  refine ⟨cG + cI + finiteness_branch_of_auxiliary_results + cRat + expo3 + cG2 + lowerBoundConst + 3, by omega, fun p hp e eg hc q P b γ u h2 bs m0 hMod ⟨U₀, a0, hHundredLeLam⟩ cg => ?_⟩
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
    refine ⟨η, hKappa16, hFinal23, hTrans8, fun k hk => theta_image_tagged_rank D _ _ (P₀ * (diagonal fun a => if w a = 0 then 1 else 0) * (P₀⁻¹ * localMatrixProj q (τ⁻¹ ^ j))) h
      (hFrame _ (hPowMem2 η hKappa16 k) q) (HasIntegralSplitAdjoint.hSignSq z) hTagCapacity ?_ fun v f f' => ?_⟩
    · rw [← Matrix.mul_assoc (ad D.L _ h), ← Matrix.mul_assoc (ad D.L _ h), mul_eq_mul_diagonal_of_eigencols hDiag, Matrix.mul_assoc P₀, diagonal_mul_diagonal,
        show (diagonal _ : SquareMatrix D.n ℚ_[q.1.1]) = 0 from diagonal_eq_zero.2 (funext fun a => by split_ifs <;> simp [*]),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← one_mulVec v, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, hyp (hConjNear κ hKappaMem5) (hConjNear _ (K.levelSet_inv_mem hThreeLtP hKappaMem5)) (by
        rw [← map_mul, ← map_mul, K.gen_inv_mul hThreeLtP hKappaMem5.1, map_one, map_one]) hk (j := D.n) (v := (P₀⁻¹ * localMatrixProj q (τ⁻¹ ^ j)) *ᵥ v) (by
          rw [← e2, ← map_pow, ← map_pow, map_sub_one2, ← map_pow, show powAct e1 _ _ = _ * _ * _ from rfl, mulVec_mulVec,
            Matrix.mul_assoc _ (localMatrixProj q (τ ^ j) * P₀), mul_eq_one_comm.1 e1, Matrix.mul_one, ← mulVec_mulVec]
          exact by rw [show (localMatrixProj q (η ^ k) - 1) ^ D.n *ᵥ v = 0 from f, mulVec_zero]) fun a o => ?_, mulVec_zero]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_zero P₀, (mulVec_injective_iff_isUnit.2 hUnit).eq_iff] at f'
      have := congrFun f' a
      rwa [mulVec_diagonal, if_pos ((mul_eq_zero.1 o).resolve_left (hLinearNe ne)), one_mul] at this
  · intro t θ N cN hThetaGood hInvLogMulLe hThetaComm2
    obtain ⟨h, z, hb, hKerIff⟩ := rowSchedule D.L _ h' u0 z'
    have hKerFixIff : ∀ x, ad D.L _ h *ᵥ x = 0 ↔ localMatrixProj q γ *ᵥ x = x := fun x => ((hKerIff x).symm.trans (hFirstIndexCard x).symm).trans (a2 x)
    obtain ⟨τ, hTauMem16, (hCoeffEq : EquationsCompatible D.L q cG h τ)⟩ := tau q h z
    have hCoeff := hCoeffEq.inv2 (K.gen_inv_mul hThreeLtP (sub hTauMem16))
    have hBound := limit_fixes_of_congruence hp.out hThreeLtP hMod (hStabFix D C _ _ u m0 t hInvLogMulLe)
    have hComplexMem : auxWidth p θ ∈ LinearGroup D p := K.mem_gen_of_admissible hThetaGood.1
    have hFixH : localMatrixProj q (auxWidth p θ) *ᵥ h = h := (pow_one (θ.map Rat.cast : SquareMatrix D.n ℚ_[q.1.1]) ▸ (hThetaGood.nsmul_eq_zero_of_mem_kernel one_pos h).2 (by
      rw [ad_mul_vec_antisymm, (hKerFixIff _).2 (mulVec_adelicEmbed_eq_iff.1 hBound q), neg_zero]) :)
    have hPowGood : ∀ i : ℕ, IntegralChangeOfBasis P (P.rightMulA (auxWidth p θ ^ i)) := fun i => by
      induction i with
      | zero => rw [pow_zero, mulRight_one]; exact (r1 P bs.bounded_descent_of_flatness).1
      | succ i ih => exact (((r2 _ _).2 ih).2.1 ⟨P.y, _, P.E * normProduct.ratMatrixToComplex θ⁻¹⟩ (.inr ⟨N, cN, θ, hThetaGood.1, (hThetaGood.y hInvLogMulLe).symm,
          by simp [CoordinateFamily.rightMulA, bs.1, pow_succ'], by rw [Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, K.admissible_inv_mul hThetaGood.1, rat_cast_single_one, Matrix.mul_one]; rfl⟩)).eventual_base_mem P.E
    have hSmulOne := hCoeffEq.mul_eq_smul_one_of_reverse z (hTransfer γ hBs.1).1 ((hKerFixIff h).1 (ad_mulVec_self h))
    have hScalar := hCoeffEq.mul_eq_smul_one_of_reverse z (hTransfer _ hComplexMem).1 hFixH
    have hComplexLevel : hasDenominatorBound N (auxWidth p θ) := hasDenominatorBound_complexify (denominatorBound_of_heightData hThetaGood.1)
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
    obtain ⟨k, hkPos, hkSpec⟩ := hThetaGood.pair2 hSize22 hy hInvLogMulLe hI (hFinal23.map (localMatrixProj q))
    have hPowMem : auxWidth p θ ^ (cI * k) ∈ e.hImageMem4 := pow_mul (auxWidth p θ) cI k ▸ hPowMem2 _ (hTransfer _ hComplexMem).2 k
    have hEtaProp2 := (gi.2 _ hKappa16).2.2 _ hPowMem
    have hqNPos : 0 < q.1.1 * N := Nat.mul_pos q.1.2.pos hThetaGood.1.1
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
      hTrans8.mul_left (Commute.pow_left (commute_of_fixes_offset hThetaGood.2.1 (hTransfer γ hBs.1).1 hBound).symm _), fun m m1 v v' f f' => ?_,
      mulVec_adelicEmbed_eq_iff.2 fun q' => hThetaGood.perm_apply_eq_of_fixes_torsion (isAutomorphism_component (hTransfer _ (sub hEtaProp2)).1 q') one_pos (pow_one (θ.map Rat.cast : SquareMatrix D.n ℚ_[q'.1.1]) |>.symm ▸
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
        exact_mod_cast (hCostLeSize _ i j _ (h2.trans_le ((Nat.le_mul_of_pos_right _ hThetaGood.1.1).trans (Nat.le_mul_of_pos_right _ hp.out.pos)))
          one_le_I_two hFirstCond (Nat.mul_le_mul_left _ hkPos)).up (j := cG + cI + finiteness_branch_of_auxiliary_results + cRat + expo3 + cG2 + lowerBoundConst + 3) (by omega)
    · obtain ⟨m, d⟩ := T.exists_primePow_denominatorBound (K.gen_mul_inv hThreeLtP (K.gen_mul_mem (pow_mem_auxiliarySet (K.gen_mul_inv_and_inv_mem hThreeLtP (sub hTauMem16)).2 j) (pow_mem_auxiliarySet (sub hTauMem16) i)))
      exact ⟨_, ((hEtaEq ▸ d.mul (bounded_of_mem_levelSet_three hThreeLtP hKappaMem)).mul (hComplexLevel.pow _)).of_dvd2 (hDvdPow _ _ _ le_rfl) (pow_pos hqNPos _)⟩
end PureShimura2.LatticeModel
