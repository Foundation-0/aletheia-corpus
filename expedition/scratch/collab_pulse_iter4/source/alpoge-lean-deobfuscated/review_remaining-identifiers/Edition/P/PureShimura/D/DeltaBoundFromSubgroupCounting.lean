/- Reading edition
Derives the delta bound statement by unpacking many local data hypotheses and combining
them with automorphism and counting inputs.
-/

import P.PureShimura.S.SeparablePowerPigeonholeCounting
import P.PureShimura.U.UniformLevelBoundsForTorusElements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction16
open Matrix Polynomial
open L (harm)
open Transfer4 (logT queryKey Lower2)
open hasTranslationInvariantSize (minpolyRootSet roots_finite2)
open PureShimuraBounds2.PadicQuantitativeReduction (mul_supported coordinateSubspace)
theorem deltaBound_from_counting (approximate_nilpotent_ad_exp : E.ArithmeticElementsLiftToSiegel) (aut : hasTranslationInvariantSize.FixingEndomorphismProperties) : PureShimuraBounds2.PadicQuantitativeReduction.DeltaBoundFromSubgroupCounting := fun D C p hp e h3 slotLabels c2 finiteness_branch_of_auxiliary_results r₀ c₁ c' admissibleComp leftIndependent red innerFrameEq relZero hc
    P b γ u E f x W 𝔱 δ₀ δ bs mk hTagLimit hIgnore => by
  replace innerFrameEq := innerFrameEq.2
  have hFactorialBound := exists_uniform_level_and_denominator D.n (mul_supported D.n) (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  generalize coordinateSubspace D.n (mul_supported D.n) = widthFactor at hFactorialBound hc
  obtain ⟨hIsometryId, -, hδ, hScaleSpec, ⟨N, -, hDeltaAux⟩, ⟨-, -, A, -, dA, -⟩, deltaRoot, fr⟩ := hIgnore.frob
  have hAdmissible : ∀ M, 0 < M → M.Coprime p → logT p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.finiteness_branch_of_auxiliary_results h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.ultralimitFiltration hp.out (fun M => auxWidth p (queryKey (W (3 * M)).1)) fun M M' a b c => map_complexify_of_sameValueAt hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((hIgnore.action_entry_compatible _ (hAdmissible M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (hAdmissible M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.levelSet_three_of_mem_closure h3 fun M a b => ⟨_, (hIgnore.action_entry_compatible _ (hAdmissible M a b)).1, lw M a b⟩
  replace lw : ∀ M, logT p M → congruentModAwayFromP M (auxWidth p (queryKey (W M).1)) w := fun M l => congruentMod_iff_entry_bounds.2 fun q =>
    (congruentMod_iff_entry_bounds.1 (map_complexify_of_sameValueAt hp.out ((hIgnore.action_entry_compatible M l).2 _ (hAdmissible M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (congruentMod_iff_entry_bounds.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, hwSpec⟩ := (innerFrameEq _ wK.1).1
  obtain ⟨γ, rfl⟩ := (innerFrameEq _ bs.2.2.2.1.1).1.1
  have hwKAux := integral_of_mem_level_three wK
  have finiteness_branch_of_auxiliary_results : hasTranslationInvariantSize.densityProperty 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := hIgnore.one 0
    obtain ⟨-, -, hWfLeft, hWfRight, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z hDataZ using fun i j => dvd_sub (hWfLeft i j) (hWfRight 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (hDataZ i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [castIntMatrix_mul, ← mul_smul_comm]
    refine ((segmentProfile (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (queryKey V⁻¹.1 * ·) (show queryKey V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize queryKey V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [queryKey, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x hIgnore.tor.1.1 δ hδ.1 hDeltaAux.2.1 (translate_eq_self_of_fixes_span hIgnore.tor.1.2.2 hScaleSpec)
  have fr : w.1 * auxWidth p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := eq_of_congruent_all_levels hp.out h3 fun M l => congruentMod_iff_entry_bounds.2 fun q => by
    have i := scaled_bound_of_integral_multiple (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := congruentMod_iff_entry_bounds.1 (congruentMod_of_eqv hp.out (fr M l)) q
    rw [adelic_map_mul, castIntMatrix_mul, adelic_map_mul, int_matrix_cast_pow, adelic_map_pow, adelic_map_pow] at k
    rw [Nat.cast_one, one_smul, adelic_map_pow] at i
    have a := congruentMod_iff_entry_bounds.1 (lw M l) q
    exact ((a.symm.computable_nat_mul (entry_bound_sub_self (norm_nonneg _)) (norm_nonneg _) (denominator_one_iff_local_bounds.1 hwKAux q).1 i).trans k).trans (((congruentMod_iff_entry_bounds.1 (hTagLimit M l.1 l.2.2) q).pow7
      (norm_nonneg _) (int_matrix_entries_norm_le_one _) hTagLimit.int _).computable_nat_mul a (norm_nonneg _) ((int_matrix_entries_norm_le_one _).pow _) (denominator_one_iff_local_bounds.1 hwKAux q).1)
  have cm : ∀ y : (SquareMatrix D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ scaledOrbitSet e γ 1 η → Commute (w⁻¹ * η * w) (toAdelicUnits p y) := fun y m η c =>
    Units.ext (hExpFactor s finiteness_branch_of_auxiliary_results hIsometryId (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have hOneMem : (1 : U D.n p).1 ∈ LinearGroup D p ∧ IntegralChangeOfBasis P (P.rightMulA (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.mem_gen_of_mem_closure K.one_mem6, (mulRight_one (P := P)).symm ▸ (red.1 P ok).1, .one_right _⟩
  have hPowMono : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, hPowMono (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ deltaRoot⟩, trivial⟩
  have iR : ∀ b ∈ firstRadius δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (rightMulAction2.1 m), by
    have := hasTranslationInvariantSize.isIntegral_aeval_root (P := (p : ℚ) ^ c₁ • X) (rightMulAction2.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := hasTranslationInvariantSize.den s
  replace hFactorialBound := fun Q hQBound => hFactorialBound p _ ((1 * p) ^ slotLabels) Q δ s finiteness_branch_of_auxiliary_results (pow_pos hp.out.pos c₁) (by positivity) hQBound iR fun t y F a l => by
    obtain ⟨i, hiSpec, j, hjSpec, ne, k⟩ := exists_close_pair_of_separable_powers approximate_nilpotent_ad_exp admissibleComp h3 leftIndependent wK.1 hwKAux (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, hOneMem, hwSpec, ((denominator_bound_of_rat (α := 1) (denominatorBound_of_heightData (K.admissible_one2 n0))).mul hwKAux).of_dist_le2
      (by rw [map_one, one_mul]), fun q => (denominator_one_iff_local_bounds.1 ((hwKAux.inv2.mul (integral_of_mem_level_three bs.2.2.2.1)).mul hwKAux) q).1, (hwKAux.inv2.mul hwKAux).of_dist_le2 (by rw [mul_one])⟩ wK.1 (integralMatrixMonoid δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, rightMulAction2.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨hIsometryId, P, a', b⟩, c⟩ := a i m; ⟨⟨b ▸ (mp P a').1.2.2, (aut D x hIgnore.tor.1.1 _ (b ▸ (mp P a').1.2.2.1)
          ((isUnit_iff_isUnit_det _).1 (y i).isUnit).ne_zero (translate_eq_self_of_fixes_span hIgnore.tor.1.2.2 fun z k => b ▸ (mp P a').2 z (hScaleSpec z k))).2.1, hIsometryId, fun j m' =>
          let ⟨⟨_, P', _, b'⟩, _⟩ := a j m'
          (show Commute (y j) (y i) from Units.ext (show (y j).1 * (y i).1 = (y i).1 * (y j).1 by
            rw [b, b', ← map_mul, mul_comm, map_mul])).map (toAdelicUnits p)⟩, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, hiSpec, j, hjSpec, ne, fun q a => (by group : w⁻¹ * (w * toAdelicUnits p ((y i ^ mul_supported D.n)⁻¹ * y j ^ mul_supported D.n) * w⁻¹) * w = toAdelicUnits p ((y i ^ mul_supported D.n)⁻¹ * y j ^ mul_supported D.n)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, hFSpec, hDeltaSpec⟩ := hFactorialBound p (by omega)
  obtain ⟨F', Δ', -, hScaledLe, -, hFirstCardLe, hConstructionCost, hFirstSizeLe⟩ := hFactorialBound (p * F) (by nlinarith)
  have k : ∀ o ∈ integralMatrixMonoid δ, ∃ j, ∀ i, ∃ A, queryKey A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := eqv_of_congr (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [adelic_map_eq_mapMatrix 0, map_zero, complexify_natCast_smul, Nat.cast_mul]
      refine boundedOne_iff_forall_prime.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((natSmul_iff a3).2 (hFirstSizeLe q (fun c' => q.1.2.not_dvd_one (hScaledLe.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (norm_natCast_le_one5 q _))
      · rw [mul_comm, mul_smul]
        exact ((natSmul_iff hFirstCardLe).2 (hDeltaSpec q c o m)).mono ((mul_one _).trans_le (norm_natCast_le_one5 q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (castIntMatrix_natCast_smul (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', hPMap, y2, hYSpec⟩ := scaleParameter s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, k1_2⟩ := k _ (smul_aeval_mem_of_integral (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', k2⟩ := k _ (smul_aeval_mem_of_integral (P := P') fun b => by
    rw [hYSpec, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (rightMulAction2.2 (hasTranslationInvariantSize.mem_rootSet_of_galois starRingAut (rightMulAction2.1 b.2)))).2)
  obtain ⟨A, k1_2⟩ := k1_2 j'
  obtain ⟨B, k2⟩ := k2 j
  rw [← y2, coe_units_inv, hPMap, add_comm] at k2
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at k1_2 k2
  refine ⟨Δ * Δ', ?_, _, by positivity, hDeltaAux.2.1, A, B, k1_2, k2⟩
  rw [show p * F * (1 * p) ^ slotLabels * p ^ c₁ = F * p ^ (1 + slotLabels + c₁) by ring] at hConstructionCost
  rw [show p * (1 * p) ^ slotLabels * p ^ c₁ = p ^ (1 + slotLabels + c₁) by ring] at a2 hFSpec
  refine (Nat.mul_le_mul hFSpec (hConstructionCost.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (widthFactor + 1), ← pow_add, ← pow_mul]
  exact hPowMono (by omega)

end PureShimura2.LatticeModel.Reduction16
