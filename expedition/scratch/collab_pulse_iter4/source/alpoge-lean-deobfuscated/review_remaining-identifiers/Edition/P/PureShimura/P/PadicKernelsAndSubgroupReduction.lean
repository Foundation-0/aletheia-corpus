/- Reading edition
Transfers rational kernel relations to p-adic matrices for primes above three, shows a
theta map fixes kernel vectors of ad, and combines subgroup counting inputs into a
reduction.
-/

import P.PureShimura.C.CommutingTorsionCountingSetup

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction16
open Matrix Datum2
open L (harm)
open Transfer4 (logT queryKey Lower2)
variable {D : Datum2} {p n : ℕ}
theorem padic_kernel_of_rational (hp : p.Prime) (h3 : 3 < p) {Φ : SquareMatrix n ℚ} {z : Vec2 n ℚ} {a : SquareMatrix n (HasBoundedProjectiveCoords p)}
    (h : ∀ M, logT p M → ∃ v, congruentModAwayFromP M (auxWidth p v) a ∧ (Φ * v) *ᵥ z = 0) : (auxWidth p Φ * a) *ᵥ alpha_coroot p z = 0 := by
  let Z : SquareMatrix n ℚ := .of fun i _ => z i
  obtain ⟨d, A, d0, -, e⟩ := exists_int_matrix_of_local_bound (p := p) ∅ one_pos (α := Φ) nofun
  obtain ⟨d', A', hSpec, -, e'⟩ := exists_int_matrix_of_local_bound (p := p) ∅ one_pos (α := Z) nofun
  rw [Nat.cast_one, one_smul] at e e'
  have : ((d * d' : ℕ) : HasBoundedProjectiveCoords p) • (auxWidth p Φ * a * auxWidth p Z) = 0 := eq_of_congruent_all_levels hp h3 fun M l => congruentMod_iff_entry_bounds.2 fun q => by
    obtain ⟨v, c, k⟩ := h M l
    have := ((scaled_bound_of_int_multiple ⟨A, e.symm⟩).mul (congruentMod_iff_entry_bounds.1 c q).symm one_pos.le (norm_nonneg _)).mul (scaled_bound_of_int_multiple ⟨A', e'.symm⟩) (by positivity) one_pos.le
    rwa [one_mul, mul_one, smul_mul_assoc, smul_mul_smul_comm, ← Nat.cast_mul, mul_sub, sub_mul, ← adelic_map_mul, ← adelic_map_mul,
      show Φ * v * Z = 0 from Matrix.ext fun i j => congrFun k i, adelic_map_eq_mapMatrix 0, map_zero, smul_sub, smul_zero] at this
  exact funext fun i => funext fun q => norm_le_zero_iff.1 ((natSmul_iff (r := 0) (mul_pos d0 hSpec)).1 (local_bound_of_eq this fun _ _ => by simp) i i)
theorem theta_fixes_kernel_vector {t θ N y} (h : thetaChar D t θ N) (e : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0) : normProduct.translateWitt θ y = y := by
  have f := fun a => (pow_one θ ▸ (h.2.2 1 one_pos).2 a).2
  by_cases z : matrixCentralizer t = 0
  · exact translate_eq_self_of_fixes_span (mem_realSpan_top y) fun a _ => f a (by rw [z, L.ad_zero, zero_mulVec])
  have k : ∀ α ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer t)}, ∃ c : ℚ, normProduct.translateWitt α y = c • y ∧ α *ᵥ matrixCentralizer t = c • matrixCentralizer t := fun α m => by
    induction m using Algebra.adjoin_induction with
    | mem x m =>
      rw [L.ad_mul_vec_antisymm, neg_eq_zero, PrimeFiltrationFamily.ad_rat_cast_real] at e
      exact ⟨0, m ▸ e.trans (zero_smul _ _).symm, m ▸ (L.ad_mulVec_self _).trans (zero_smul _ _).symm⟩
    | algebraMap r => exact ⟨r, funext fun i => by simp [normProduct.translateWitt, algebraMap_eq_diagonal, diagonal_map, mulVec_diagonal, Rat.smul_def],
        by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]⟩
    | add x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨c + d, by rw [add_smul, ← a, ← b, normProduct.translateWitt, Matrix.map_add _ Rat.cast_add, add_mulVec]; rfl, by rw [add_mulVec, add_smul, a', b']⟩
    | mul x y _ _ a b =>
      obtain ⟨c, a, a'⟩ := a; obtain ⟨d, b, b'⟩ := b
      exact ⟨d * c, by rw [rational_action_mul, b, mul_smul, ← a]; exact mulVec_smul _ _ _, by rw [← mulVec_mulVec, b', mulVec_smul, a', mul_smul]⟩
  obtain ⟨c, a, b⟩ := k θ h.2.1
  rw [a, smul_left_injective ℚ z (b.symm.trans ((f _ (L.ad_mulVec_self _)).trans (one_smul _ _).symm)), one_smul]
theorem reduction_of_subgroup_counting (natSmulCancels_of_components : forAllLargePrimeData fun e c => natSmulCancels e c) (grp : compatibleLevelsExist) (red : AdaptedPolynomialBasis) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (hRat2 : StabilizerFixesCentralizerModLevel) (reduction_from_matrix_bound : AdjointGenerated) : ReductionFromSubgroupCounting := fun D C g₀ selectionMatrix => by
  obtain ⟨c1, -, grp⟩ := grp D C g₀ selectionMatrix
  obtain ⟨c2, -, red⟩ := red D C g₀ selectionMatrix
  obtain ⟨cFinite, hCBound, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g₀ selectionMatrix
  obtain ⟨cExtra, -, natSmulCancels_of_components⟩ := natSmulCancels_of_components D C g₀ selectionMatrix
  refine ⟨c1 + c2 + cFinite + cExtra + 3, by omega, fun p hp e eg hc P b γ u t θ N W w 𝔱 V x bs mk inducedLiePair cN hException hInvLogMulLe lw ⟨wK, ⟨x₀, hx0⟩, tg⟩ hx tV hw => ?_⟩
  have h3 : 3 < p := by omega
  have ga := (grp p e eg (by omega)).2.1
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  replace inner_frame_apply_eq_matrix_sum := (inner_frame_apply_eq_matrix_sum p e eg (by omega)).2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (inner_frame_apply_eq_matrix_sum _ wK.1).1.1
  have hGammaMem := (inner_frame_apply_eq_matrix_sum _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := hGammaMem.1
  obtain ⟨θ, rfl⟩ := Lower2.scaleParameter (denominatorBound_of_heightData hException.1)
  simp only [FixesCombinedOffsets, ← coe_units_inv, inv_inv] at wK tg
  have hwOne : LevelBounded 1 w := (integral_of_mem_level_three wK).inv2
  have hHomogRep : harm D.L w.1 := harm.inv2 (inner_frame_apply_eq_matrix_sum _ wK.1).1.2 w.inv_mul
  have hCommGamma : Commute γ (toAdelicUnits p θ) := Units.ext (commute_of_fixes_offset hException.2.1 hGammaMem (limit_fixes_of_congruence hp.out h3 inducedLiePair (hRat2 D C _ _ _ mk t hInvLogMulLe)))
  have hCommW : Commute w (toAdelicUnits p θ) := Units.ext (commute_of_fixes_offset hException.2.1 ⟨w.isUnit, hHomogRep⟩ (by
    have := padic_kernel_of_rational hp.out h3 (Φ := 1) (z := matrixCentralizer t) (a := w.1 - 1) fun M l => ⟨queryKey (W M).1 - 1, congruentMod_iff_entry_bounds.2 fun q => by
      rw [adelic_map_sub, adelic_map_one, sub_sub_sub_cancel_right]; exact congruentMod_iff_entry_bounds.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (PrimeFiltrationFamily.int_cast_mulVec_rat _ _).symm.trans (congrArg matrixCentralizer (hw M l).1)⟩
    rwa [adelic_map_one, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have hKProp := K.mem_gen_of_admissible (p := p) hException.1
  have fx : ∀ η, scaledOrbitSet e γ (toAdelicUnits p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ alpha_coroot p z = alpha_coroot p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  refine ⟨hx, fun z m => by_contra fun k => ?_, hw, fun N₁ g lv hg gt dg hG => (relfinrank_bounds_of_orbit_card (θ := toAdelicUnits p θ) (natSmulCancels_of_components p e eg (by omega)) hHomogRep hwOne bs ⟨hKProp, ?_, hCommGamma⟩
    (denominator_bound_of_rat (denominatorBound_of_heightData hException.1)) inducedLiePair (fun M l => lw M l.1 l.2.2) _ (fun s a b η c => ?_) lv hg (commute_of_fixes_offset hException.2.1
      ⟨(Lower2.scaleParameter dg).map (diagonalRatCastHom p).mapMatrix, isHom_intMatrixToReal (diagonalRatCastHom p) hg.1⟩ (by rw [adelic_map_mulVec, gt])) dg hG).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos hException.1.1 hp.out.pos) (by omega)))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (auxWidth p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine padic_kernel_of_rational hp.out h3 fun M l => ⟨queryKey (W M)⁻¹.1, congruentMod_iff_entry_bounds.2 fun q => K.entry_bound_inv_sub (congruentMod_iff_entry_bounds.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (toAdelicUnits p (segmentProfile (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (int_matrix_entries_norm_le_one _) (denominator_one_iff_local_bounds.1 hwOne q).2, ?_⟩
      have i : ∀ v, queryKey (W M)⁻¹.1 *ᵥ queryKey (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← castIntMatrix_mul, Units.inv_mul, K.castIntMatrix_one, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((queryKey (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show queryKey (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, adelic_map_mulVec, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (adelic_vec_injective (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * auxWidth p θ, P.E * normProduct.ratMatrixToComplex θ⁻¹.1⟩ (.inr ⟨N, cN, θ, hException.1, (theta_fixes_kernel_vector hException hInvLogMulLe).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, θ.inv_mul, rat_cast_single_one, Matrix.mul_one]⟩)).eventual_base_mem _
  obtain ⟨t₀, m, k⟩ := reduction_from_matrix_bound D 𝔱 x₀ s hx0 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (commute_of_fixes_offset k ⟨Units.isUnit _, ((hHomogRep.inv2 w.mul_inv).mul (inner_frame_apply_eq_matrix_sum _ (c.elim (· ▸ hKProp) (ga ·.1))).1.2).mul hHomogRep⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (toAdelicUnits p θ ^ cFinite) ⟨(inner_frame_apply_eq_matrix_sum _ hKProp).2, hCommGamma.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(hCommW.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, hCommW.inv_mul_cancel]
  exact (adelic_map_mulVec _ _).trans (congrArg _ ((pow_one θ.1 ▸ (hException.2.2 1 one_pos).2 _).2 (((hException.2.2 _ hCBound).2 _).1 (adelic_vec_injective ((adelic_map_mulVec _ _).symm.trans this)))))

end PureShimura2.LatticeModel.Reduction16
