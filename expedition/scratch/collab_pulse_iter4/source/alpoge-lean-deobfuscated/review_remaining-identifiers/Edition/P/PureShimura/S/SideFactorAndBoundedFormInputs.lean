/- Reading edition
Proves the side factor family and a boundedness property of weighted forms from chart,
automorphism, valuation and projective invariance hypotheses.
-/

import P.PureShimura.C.CuspShiftMovedPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.Y
open Matrix Complex Filter Topology Metric
open PureShimura2.N (isAutomorphismMatrix movesTo domainAutomorphismProperties BoundedFrobeniusPrime)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra mul_mem12 isAutomorphismMatrix_inv vector_mem_analyticAt_iff)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain integral_automorph_props)

theorem guardedPhi (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) (hbMem : N.AdaptedValuationEstimates) (cn : ProjectiveThetaImageInvariance) : SideFactorFamily := by
  intro D M a K M0 hK hData
  obtain ⟨c1, c2⟩ := (ch D).1 _ base_point_mem_domain
  have pp : ∀ ξ, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ ξ = D.pm D.y₀ *ᵥ ξ := fun ξ => by
    rw [mulVec_mulVec]; exact congrArg (· *ᵥ ξ) (N.ComplexStructureProjections.minusProj_idempotent (N.ComplexStructureProjections.ResidueVector base_point_mem_domain))
  have a0 : ∀ ξ, isAutomorphismMatrix D (D.e2 (D.pm D.y₀ *ᵥ ξ)) := fun ξ => (idealUnit D).1 _ (((idealUnit D).2.2 _ base_point_mem_domain).2.1 _ (pp ξ))
  obtain ⟨G, hG⟩ : ∃ G : (Fin a.m → ℂ) × Vec2 D.n ℂ → SquareMatrix D.n ℂ, G = fun p => D.e2 (a.coordVal p.1) * D.e2 (D.pm D.y₀ *ᵥ p.2) :=
    ⟨_, rfl⟩
  have ga : ∀ p, isAutomorphismMatrix D (G p) := fun p => hG ▸ mul_mem12 (isAutomorphism_e2_shift idealUnit a _) (a0 _)
  have hAnalytic : ∀ p, BoundedEntries (analyticAtSubalgebra p) G := fun p => hG ▸ (HasPolynomialCoordinates.e2 (D := D) (HasPolynomialCoordinates.padded_tensor_map_iff (vector_mem_analyticAt_iff.2 analyticAt_fst) _)).mul
    (HasPolynomialCoordinates.e2 ((BoundedEntries.const _).modularAction (vector_mem_analyticAt_iff.2 analyticAt_snd)))
  have ad : ∀ z z' ξ, G (z + z', ξ) = D.e2 (a.coordVal z) * G (z', ξ) := fun z z' ξ => by
    simp only [hG, (idealUnit D).2.1, mul_assoc]
  have hIffEquiv : ∀ x ∈ D.X, ∀ ξ, D.co D.y₀ x = D.pm D.y₀ *ᵥ ξ → ∀ z y, D.IsAdjointDomainShift (a.coordVal z) x y ↔ movesTo D (G (z, ξ)) D.y₀ y :=
    fun x hx ξ e z y => hG ▸ rational_action_mul idealUnit base_point_mem_domain (a0 ξ) (e ▸ (c2 x hx).2.1) (isAutomorphism_e2_shift idealUnit a z)
  have sp : ∀ z' ξ, (∃ y, movesTo D (G (z', ξ)) D.y₀ y) → ∀ z y,
      D.IsAdjointDomainShift (a.coordVal z) (chosenPoint D.y₀ (G (z', ξ))) y ↔ movesTo D (G (z + z', ξ)) D.y₀ y := fun z' ξ h z y =>
    ad z z' ξ ▸ rational_action_mul idealUnit base_point_mem_domain (ga _) (movesTo_movedPoint h) (isAutomorphism_e2_shift idealUnit a z)
  have hOpenSet : IsOpen {p | ∃ y, movesTo D (G p) D.y₀ y} := isOpen_iff_mem_nhds.2 fun p ⟨y, t⟩ =>
    (sigma_equivariant idealUnit hbMem base_point_mem_domain (hAnalytic p) ga t).1.mono fun q h => ⟨_, h⟩
  obtain ⟨η, h1, hEtaSmall⟩ := ((((Continuous.tendsto' (f := fun (η : ℝ) (_ : Fin a.m) => -(I * η)) (by fun_prop) 0 0
    (by ext; simp)).eventually ((hK.image_of_continuousOn (c1.mono hData)).eventually_forall_of_forall_eventually
      (P := fun z ξ => ∃ y, movesTo D (G (z, ξ)) D.y₀ y) (by
        rintro _ ⟨x, hx, rfl⟩
        exact hOpenSet.mem_nhds ((a.pos 0 (fun _ => le_rfl) x (hData hx)).imp fun y =>
          (hIffEquiv x (hData hx) _ (c2 x (hData hx)).1.symm 0 y).1)))).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨c, hc⟩ : ∃ c : Fin a.m → ℂ, c = fun _ => -(I * η) := ⟨_, rfl⟩
  rw [← hc] at h1
  have ci : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ j, 0 ≤ ((z - c) j).im := fun z h j => by
    simp only [hc, Pi.sub_apply, sub_neg_eq_add, add_im, I_mul_im, ofReal_re]; linarith [h j]
  have hOpenSlice : IsOpen {ξ | ∃ y, movesTo D (G (c, ξ)) D.y₀ y} := hOpenSet.preimage (f := fun ξ => (c, ξ)) (by fun_prop)
  have ex : ∀ z : Fin a.m → ℂ, (∀ j, -η < (z j).im) → ∀ ξ, (∃ y, movesTo D (G (c, ξ)) D.y₀ y) →
      ∃ y, movesTo D (G (z, ξ)) D.y₀ y := fun z h ξ m => (a.pos _ (ci z h) _ (movesTo_movedPoint m).1).imp fun y t => by
    simpa only [sub_add_cancel] using (sp c ξ m _ y).1 t
  have hCont := fun p (h : ∃ y, movesTo D (G p) D.y₀ y) => (cn D).1 _ (ga p) _ base_point_mem_domain _ (movesTo_movedPoint h)
  refine ⟨η, hEtaSmall, _, hOpenSlice, h1, fun x hx m z hz => (ex z hz _ m).imp fun y => (hIffEquiv x hx _ (c2 x hx).1.symm z y).2,
    fun k f hf => ?_⟩
  obtain ⟨Θ, hThetaExt, hThetaBound, hThetaInv⟩ := ext M0 hEtaSmall hOpenSlice (F := fun p => f (chosenPoint D.y₀ (G p)) / D.idx5 (G p) D.y₀ ^ k) (fun z hz ξ m => by
      obtain ⟨m1, -, hm⟩ := sigma_equivariant idealUnit hbMem base_point_mem_domain (hAnalytic (z, ξ)) ga (movesTo_movedPoint (ex z hz ξ m))
      exact (analyticAt_comp_holomorphic hf.1.1 (m1.mono fun q h => h.1) hm).div (AnalyticAt.pow (matrixPointMap_mem_subalgebra (hAnalytic (z, ξ)) D.y₀) k)
        (pow_ne_zero _ (hCont _ (ex z hz ξ m)).1)) (fun z hz ξ m n => by
      obtain ⟨γ, g1, g2, hGammaAct⟩ := indicatorWeight idealUnit a M n
      have t := movesTo_movedPoint (ex z hz ξ m)
      have t' := (integral_automorph_props g2).2.2 _ t.1
      have n0 := ((cn D).1 _ (integral_automorph_props g2).1 _ t.1 _ t').1
      beta_reduce
      rw [ad, ← hGammaAct, chosenPoint_eq idealUnit base_point_mem_domain (mul_mem12 (integral_automorph_props g2).1 (ga _)) ((rational_action_mul idealUnit base_point_mem_domain (ga _) t (integral_automorph_props g2).1).1 t'),
        hf.2 γ g1 _ t.1, (hCont _ (ex z hz ξ m)).2.1, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ n0)) fun ξ m => by
    have t1 : Tendsto (fun w => (c, w)) (𝓝 ξ) (𝓝 (c, ξ)) := Continuous.tendsto (by fun_prop) _
    obtain ⟨C, e, C0, hC⟩ := tagCoordMap idealUnit a cn hf.1 k (‖chosenPoint D.y₀ (G (c, ξ))‖ + 1)
    have hNormPos := norm_pos_iff.2 (hCont _ m).1
    refine ⟨C * (1 + ‖c‖) ^ e / (‖D.idx5 (G (c, ξ)) D.y₀‖ / 2) ^ k, e, ?_⟩
    filter_upwards [hOpenSlice.mem_nhds m, (((sigma_equivariant idealUnit hbMem base_point_mem_domain (hAnalytic (c, ξ)) ga (movesTo_movedPoint m)).2.1.mono_right nhdsWithin_le_nhds).comp
      t1).norm.eventually_le_const (lt_add_one _), ((AnalyticAt.continuousAt (matrixPointMap_mem_subalgebra (hAnalytic (c, ξ)) D.y₀)).tendsto.comp
        t1).norm.eventually_const_le (half_lt_self hNormPos)] with w m1 hm hNear7 z hz
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + c := ⟨_, (sub_add_cancel z c).symm⟩
    have := hC _ (movesTo_movedPoint m1).1 hm z' _ (by simpa only [add_sub_cancel_right] using ci _ hz)
      ((sp c w m1 z' _).2 (movesTo_movedPoint (ex _ hz w m1)))
    have n1 : 1 + ‖z'‖ ≤ (1 + ‖c‖) * (1 + ‖z' + c‖) := by
      nlinarith [norm_le_add_norm_add z' c, mul_nonneg (norm_nonneg c) (norm_nonneg (z' + c))]
    rw [show D.idx5 (G (z' + c, w)) D.y₀ = _ by rw [ad, (hCont _ m1).2.1], mul_pow, ← div_div, norm_div, norm_pow,
      div_mul_eq_mul_div, mul_assoc, ← mul_pow]
    exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) n1 e) C0))
      (by positivity) (pow_le_pow_left₀ (by positivity) hNear7 k)
  refine ⟨Θ, hThetaExt, fun x hx m z y hz t => ?_, fun hz2 => hThetaInv fun z hz ξ m j => ?_⟩
  · have t' := (hIffEquiv x hx _ (c2 x hx).1.symm z y).1 t
    rw [hThetaBound z hz _ m, chosenPoint_eq idealUnit base_point_mem_domain (ga _) t', matrixPointMap_eq_det_lift _ x, show D.e2 (a.coordVal z) * D.e2 (D.co D.y₀ x) =
      G (z, D.co D.y₀ x) by simp only [hG, (c2 x hx).1], div_mul_cancel₀ _ (pow_ne_zero _ (hCont _ ⟨y, t'⟩).1)]
  · have m1 := ex z hz ξ m
    have := (hz2 a _ (movesTo_movedPoint m1).1 j (fun t => chosenPoint D.y₀ (G ((Pi.single j (I * t) : Fin a.m → ℂ) + z, ξ))) fun t ht => by
      obtain ⟨y, t'⟩ := a.pos (Pi.single j (I * t)) (fun i => by by_cases e : i = j <;> simp [e, ht]) _ (movesTo_movedPoint m1).1
      exact (sp z ξ m1 (Pi.single j (I * t)) _).2 (movesTo_movedPoint ⟨y, (sp z ξ m1 (Pi.single j (I * t)) y).1 t'⟩)).div_const
          (D.idx5 (G (z, ξ)) D.y₀ ^ k)
    rw [zero_div] at this
    exact this.congr fun t => by rw [div_div, ← mul_pow, ← (hCont _ m1).2.1, ← ad]

theorem orbit_statement_holds (idealUnit : domainAutomorphismProperties) (cn : ProjectiveThetaImageInvariance) : boundedFormsVanishAtCusps := by
  intro D k f hfHolo ⟨C, hC⟩ a x hx j y hy
  obtain ⟨c1, -, -, c2, B, b, hBranch, -⟩ := cn D
  obtain ⟨p, hp⟩ := doubleCoverPoly a (tensor2 D x) (Pi.single j 1) x
  have z0 : a.coordVal 0 = 0 := by simp [Datum2.NilpotentConeData.coordVal]
  have d : 0 < p.degree := not_le.1 fun h => by
    obtain ⟨v, hvDef⟩ : ∃ v : Vec2 D.n ℝ, v = fun i => (a.N j i : ℝ) := ⟨_, rfl⟩
    have fix : ∀ s : ℝ, x = (1 + s • ad D.L ℝ v + (2⁻¹ * s ^ 2) • ad D.L ℝ v ^ 2) *ᵥ x := fun s => by
      obtain ⟨y, t⟩ := a.pos ((s : ℂ) • Pi.single j 1) (fun i => by by_cases e : i = j <;> simp [e]) x hx
      have e1 := blockMinGram_mul_norm_sq_eq idealUnit a cn hx t
      have e2 : ‖p.eval (s : ℂ)‖ = ‖p.eval 0‖ := by rw [Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [show -star ((s : ℂ) • Pi.single j 1 : Fin a.m → ℂ) + (s : ℂ) • Pi.single j 1 = 0 by
        ext i; by_cases e : i = j <;> simp [e], z0, e2_zero3, mul_one, ← blockMinGram] at e1
      rw [hp, hp, zero_smul, z0, e2_zero3, mul_one, ← blockMinGram, (c1 _ (isAutomorphism_e2_shift idealUnit a _) x hx y t).2.1, norm_mul] at e2
      obtain rfl : x = y := by_contra fun c => (c2 x hx y t.1 c).ne (mul_left_cancel₀ (hBranch x hx).1.ne' (by
        linear_combination (‖D.idx5 (tensor2 D x) y‖ ^ 2) * e1 - blockMinGram D y * (blockMinGram D x + ‖D.idx5 (tensor2 D x) y‖ *
          ‖D.idx5 (D.e2 (a.coordVal ((s : ℂ) • Pi.single j 1))) x‖) * e2))
      refine eq_mulVec_of_movesTo_real (show movesTo D (ofRealHom.mapMatrix _) x x from ?_)
      convert (show movesTo D (D.e2 (a.coordVal ((s : ℂ) • Pi.single j 1))) x x from t) using 1
      rw [show a.coordVal ((s : ℂ) • Pi.single j 1) = (s : ℂ) • permutationTags v by
        rw [Datum2.NilpotentConeData.coordVal, Finset.sum_eq_single j (fun i _ e => by simp [e]) (by simp), hvDef]; ext i; simp [permutationTags], Datum2.e2, L.ad_smul, smul_pow,
        show ad D.L ℂ (permutationTags v) = ofRealHom.mapMatrix (ad D.L ℝ v) from N.ComplexStructureProjections.ad_ofReal_eq_map v, ← map_pow, map_add, map_add, map_one]
      congr 1
      · congr 1; ext; simp
      · ext; simp [mul_assoc]
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [add_mulVec, smul_mulVec, one_mulVec] at h1 h2
    have h3 : ad D.L ℝ x *ᵥ v = 0 := by
      rw [L.ad_mul_vec_antisymm, neg_eq_zero]; linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1
    have h4 := (P.point2 hx).2.dotProduct_mulVec_pos (x := v) fun e => a.ind.ne_zero j (funext fun i =>
      Int.cast_eq_zero.1 (congrFun (hvDef.symm.trans e) i))
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.killing_eq_trace_ad_mul, (isNilpotent_trace_of_isNilpotent ⟨2, by
        rw [sq, ← mul_assoc, hvDef, ad_intCast3, ← map_mul, ← map_mul, (a.stabilizer_proj_eq_of_cond_indep j j j).2, map_zero, zero_mul]⟩).eq_zero,
      neg_zero] at h4
    exact lt_irrefl _ h4
  have t1 : Tendsto (fun t : ℝ => ‖p.eval (2 * I * t)‖ ^ k) atTop atTop := (tendsto_pow_atTop hfHolo.ne').comp
    (p.tendsto_norm_atTop d (by
      simp only [norm_mul, norm_I, norm_real, mul_one]
      exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp)))
  refine squeeze_zero_norm' (a := fun t : ℝ => √(C / ‖p.eval (2 * I * t)‖ ^ k)) ?_ (by
    simpa only [Real.sqrt_zero] using ((tendsto_const_nhds (x := C)).div_atTop t1).sqrt)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e := blockMinGram_mul_norm_sq_eq idealUnit a cn hx (hy t ht)
  have hBranchT := (hBranch _ (hy t ht).1).1
  rw [show -star (Pi.single j (I * t) : Fin a.m → ℂ) + Pi.single j (I * t) = (2 * I * t) • Pi.single j 1 by
    ext i; by_cases e : i = j <;> simp [e]; ring, ← hp] at e
  refine Real.le_sqrt_of_sq_le ?_
  rw [← e, norm_div, norm_pow, div_pow, mul_pow, pow_right_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (pow_pos hBranchT k)).2 (hC _ (hy t ht).1)) (pow_nonneg (sq_nonneg _) _)

end PureShimura2.EntrywiseAnalyticAt.Y
