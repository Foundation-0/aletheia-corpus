/- Reading edition
Studies subspaces of a product datum via concatenation, showing block projections preserve
joins and meets, compatibility and levels transfer to products, and level bounds for
intersections of joins grow polynomially.
-/

import P.PureShimura.T.TopLevelFrameAndLiftSpecifications
import P.PureShimura.C.CellProjectionsAndSlTwoFrames
import P.PureShimura.P.ProductPeriodDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Top.ProductDatumLevels
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.TranscendenceData PureShimura2.LinearGroup PureShimura2.LinearGroup.HeightBoundedSubspaces
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)

theorem exists_poly_level_bound_sup_inf (gatherAt : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) (lv : F.CanonicalHeights2) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (E : Datum2) (N₀ : ℕ) : ∃ k : ℕ, ∀ y (A B G H : RationalSubspace E.n) X,
    (∀ U ∈ [A, B, G, H], E.TorsionMatrixCompatibility U y ∧ ∃ N ≤ X + N₀, E.PrimePowerOrbitLocalSpec U N) → E.TorsionMatrixCompatibility ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ k, E.PrimePowerOrbitLocalSpec ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, hc, R⟩ := gatherAt E
  obtain ⟨a, ha⟩ := scaleChain E
  choose C1 h1 using fun P : IntGL E.n => EffectiveHeightBounds4.exists_cell_projection_bound smul_of_isIntegral P hc
  obtain ⟨k, hk⟩ := exists_eval_le_pow (((C (PP.sup C1) * (.X + C N₀) ^ 2 + 2) ^ a + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun y A B G H X h o => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have l := Finset.le_sup (f := C1) hP
  have s : ∀ U ∈ [A, B, G, H], SpannedByBounded (U.map (castMap2 γ).mulVecLin) (PP.sup C1 * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (h1 P _ _ N r (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).1 (PrimeFiltrationFamily.projection_level_map_aut g d)).1 (by gcongr)
  have hInvCancel : ∀ x, (castMap2 γ⁻¹).mulVecLin ((castMap2 γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (cast_integral_matrix_inv_products (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (sup2 (sup2 (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective hInvCancel)] at s'
  obtain ⟨N, nb, down2⟩ := (ha _ _ s').1 _ (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 g o).1
  have := PrimeFiltrationFamily.projection_level_map_aut (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 down2
  rw [← Submodule.map_comp, show (castMap2 γ⁻¹).mulVecLin ∘ₗ (castMap2 γ).mulVecLin = LinearMap.id from LinearMap.ext hInvCancel,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩

variable {D D' : Datum2} {U : RationalSubspace D.n} {V : RationalSubspace D'.n} {y : Vec2 D.n ℝ} {y' : Vec2 D'.n ℝ} {W : Submodule ℚ (Vec2 D.n ℚ × Vec2 D'.n ℚ)} {N : ℕ}
theorem compat_iff : D.TorsionMatrixCompatibility U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [TorsionMatrixCompatibility, mem_real_span_iff_rho_add_central, functional_comp_ad_mulVec]
def blockProjectionMatrix (W : Submodule ℚ (Vec2 D.n ℚ × Vec2 D'.n ℚ)) : RationalSubspace (prodDatum D D').n := W.map (concatLinear ℚ)
theorem injective_embed : Function.Injective (concatLinear ℚ (n := D.n) (n' := D'.n)) := fun _ _ e => Prod.ext_iff.2 ((concat_inj_iff _ _ _ _).1 e)
theorem blockProjection_sup (W' : Submodule ℚ (Vec2 D.n ℚ × Vec2 D'.n ℚ)) : blockProjectionMatrix W ⊔ blockProjectionMatrix W' = blockProjectionMatrix (W ⊔ W') := (Submodule.map_sup W W' (concatLinear ℚ)).symm
theorem blockProjection_inf (W' : Submodule ℚ (Vec2 D.n ℚ × Vec2 D'.n ℚ)) : blockProjectionMatrix W ⊓ blockProjectionMatrix W' = blockProjectionMatrix (W ⊓ W') := (Submodule.map_inf (concatLinear ℚ) injective_embed).symm
theorem compat_product_of_stable (h : y ∈ D.X) (h' : y' ∈ D'.X) (s : ∀ p ∈ W, ∀ q ∈ W, (ad D.L ℚ p.1 *ᵥ q.1, ad D'.L ℚ p.2 *ᵥ q.2) ∈ W)
    (t : ∀ q ∈ W, ∀ φ : ℝ →ₗ[ℚ] ℚ, (ad D.L ℚ (φ ∘ y) *ᵥ q.1, ad D'.L ℚ (φ ∘ y') *ᵥ q.2) ∈ W) :
    (prodDatum D D').TorsionMatrixCompatibility (blockProjectionMatrix W) (hJT y y') := by
  have e : ∀ a b (q : Vec2 D.n ℚ × Vec2 D'.n ℚ), concatLinear ℚ (ad D.L ℚ a *ᵥ q.1, ad D'.L ℚ b *ᵥ q.2) =
      ad (hPlaceLPos D.L D'.L) ℚ (hJT a b) *ᵥ hJT q.1 q.2 := fun a b q => by rw [ad_concat, block_diag_mulVec_concat]; rfl
  refine compat_iff.2 ⟨(concat_mem_domain_iff y y').2 ⟨h, h'⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨_, s p hp q hq, e _ _ q⟩
  · rintro _ ⟨q, hq, rfl⟩ φ
    exact ⟨_, t q hq φ, (e _ _ q).trans (congrArg (fun u => ad (hPlaceLPos D.L D'.L) ℚ u *ᵥ hJT q.1 q.2) (map_concat_comp y y' φ).symm)⟩
theorem compat_prod_of_compat (h : D.TorsionMatrixCompatibility U y) (h' : D'.TorsionMatrixCompatibility V y') : (prodDatum D D').TorsionMatrixCompatibility (blockProjectionMatrix (U.prod V)) (hJT y y') :=
  compat_product_of_stable h.1 h'.1 (fun _ a _ b => ⟨h.2.1 _ a.1 _ b.1, h'.2.1 _ a.2 _ b.2⟩)
    fun _ a φ => ⟨(compat_iff.1 h).2.2 _ a.1 φ, (compat_iff.1 h').2.2 _ a.2 φ⟩
theorem castVec_concat (a : Vec2 D.n ℤ) (a' : Vec2 D'.n ℤ) : matrixCentralizer (hJT a a') = hJT (matrixCentralizer a) (matrixCentralizer a') := map_concat_comp a a' Int.cast
theorem killing_pairing_concat (a b : Vec2 D.n ℤ) (a' b' : Vec2 D'.n ℤ) (x x') :
    ((N : ℚ) • matrixCentralizer (hJT a a') - matrixCentralizer (hJT b b')) ⬝ᵥ killingMatrix2 (hPlaceLPos D.L D'.L) ℚ *ᵥ hJT x x' =
      ((N : ℚ) • matrixCentralizer a - matrixCentralizer b) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x + ((N : ℚ) • matrixCentralizer a' - matrixCentralizer b') ⬝ᵥ killingMatrix2 D'.L ℚ *ᵥ x' := by
  simp only [castVec_concat, killingMatrix_prod, block_diag_mulVec_concat, sub_dotProduct, smul_dotProduct, dotProduct_concat, smul_eq_mul]
  ring
theorem level_fst_of_level_prod (h : (prodDatum D D').PrimePowerOrbitLocalSpec (blockProjectionMatrix (U.prod V)) N) : D.PrimePowerOrbitLocalSpec U N := ⟨h.1, fun a => by
  obtain ⟨b, ⟨p, m, e⟩, o⟩ := h.2 (hJT a 0)
  obtain ⟨b, b', rfl⟩ := exists_concat_eq (n := D.n) (n' := D'.n) b
  refine ⟨b, ((concat_inj_iff _ _ _ _).1 (e.trans (castVec_concat b b'))).1 ▸ m.1, fun x hx => ?_⟩
  have := (killing_pairing_concat a b 0 b' x 0).symm.trans (o _ ⟨(x, 0), ⟨hx, zero_mem _⟩, rfl⟩)
  rwa [mulVec_zero, dotProduct_zero, add_zero] at this⟩
theorem level_bot_prod_of_level (h : D'.PrimePowerOrbitLocalSpec V N) : (prodDatum D D').PrimePowerOrbitLocalSpec (blockProjectionMatrix ((⊥ : RationalSubspace D.n).prod V)) N := ⟨h.1, fun a => by
  obtain ⟨a, a', rfl⟩ := exists_concat_eq (n := D.n) (n' := D'.n) a
  obtain ⟨b, m, o⟩ := h.2 a'
  refine ⟨hJT 0 b, ⟨(matrixCentralizer 0, matrixCentralizer b), ⟨funext fun _ => Int.cast_zero, m⟩, (castVec_concat 0 b).symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (killing_pairing_concat a 0 a' b p.1 p.2).trans (by rw [o _ hp.2, show p.1 = 0 from hp.1, mulVec_zero, dotProduct_zero, add_zero])⟩
theorem lieCenter_isSub : D.Sub (D.lieCenter U) := fun a ha b hb => mem_centralizer_iff2.2 fun x hx => by
  rw [base_scale_input, mem_centralizer_iff2.1 ha x hx, mem_centralizer_iff2.1 hb x hx, ad_zero, zero_mulVec, mulVec_zero, add_zero]
theorem mem_center_span_of_ad_eq_zero (h : ∀ x ∈ U, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = 0) : y ∈ project2 (D.lieCenter U) := mem_real_span_iff_rho_add_central.2 fun φ => mem_centralizer_iff2.2 fun x hx => by
  rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, h x hx, neg_eq_zero]
  exact funext fun _ => φ.map_zero

theorem main_theorem6 (gatherAt : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) : kernelBoundTransfer := fun D D' α z hAlpha => by
  have hAdConj : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, hAlpha.lie, mulVec_mulVec]
  have hPartnerMem : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.partner z := mem_real_span_iff_rho_add_central.1 (mem_realSpan_sInf_iff.2 fun _ => And.right)
  have hPartnerComm : ∀ t ∈ D'.partner z, ∀ t' ∈ D'.partner z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    hAlpha.lieCenter.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.partner z ≤ D'.lieCenter (LinearMap.range α.mulVecLin) := sInf_le ⟨lieCenter_isSub, mem_center_span_of_ad_eq_zero (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← realMatrix_mulVec_cast, mulVec_mulVec, hAlpha.lieCenter.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.partner z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => mem_centralizer_iff2.1 (l a) _ ⟨x, rfl⟩
  generalize D'.partner z = T at hPartnerMem hPartnerComm cm
  have hAdCompat : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [ad_add, add_mulVec, mulVec_add, mulVec_add, cm x t' b, hPartnerComm t a t' b, ad_mul_vec_antisymm t, cm x' t a, hAdConj, neg_zero, add_zero,
      add_zero, add_zero]
  have hPhiAffine : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (realMatrix α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← functional_comp_realMatrix_mulVec]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have hXGood : ∀ y ∈ D.X, D.IsAdmissibleExtension (D.lieCenter K) y := fun y h => ⟨h, lieCenter_isSub, mem_center_span_of_ad_eq_zero fun x hx => hAlpha.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (prodDatum D D').TorsionMatrixCompatibility (blockProjectionMatrix α.mulVecLin.graph) (hJT y (realMatrix α *ᵥ y + z)) ∧
      (prodDatum D D').TorsionMatrixCompatibility (blockProjectionMatrix ((⊥ : RationalSubspace D.n).prod T)) (hJT y (realMatrix α *ᵥ y + z)) ∧
      (prodDatum D D').TorsionMatrixCompatibility (blockProjectionMatrix ((D.lieCenter K).prod (⊥ : RationalSubspace D'.n))) (hJT y (realMatrix α *ᵥ y + z)) := fun y h => by
    have h' := hAlpha.mem y h
    refine ⟨compat_product_of_stable h h' (fun p a q b => ?_) fun q b φ => ?_, compat_prod_of_compat (PrimeFiltrationFamily.bot_compatible h) (compat_iff.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), compat_prod_of_compat (compatible_of_admissible (hXGood y h)) (PrimeFiltrationFamily.bot_compatible h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (hAdConj _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, hPhiAffine]; simpa only [add_zero, mulVecLin_apply] using hAdCompat (φ ∘ y) q.1 _ (hPartnerMem φ) 0 T.zero_mem
    · rw [hPartnerComm t a t' b]; exact zero_mem _
    · rw [hPhiAffine, ad_add, add_mulVec, cm _ t a, hPartnerComm _ (hPartnerMem φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, neg_one_zpow_mul_self3, hSubLe7⟩ := no _ (mem_connectedComponentIn D.mem)
  obtain ⟨boundFirst, d1⟩ := (overflow_le_bucket_capacity _ _ _ n1).1
  obtain ⟨N2, d2⟩ := (overflow_le_bucket_capacity _ _ _ neg_one_zpow_mul_self3).1
  obtain ⟨boundThird, d3⟩ := (overflow_le_bucket_capacity _ _ _ hSubLe7).1
  obtain ⟨k, hk⟩ := exists_poly_level_bound_sup_inf gatherAt smul_of_isIntegral lv map_arithmeticAction2 (prodDatum D D') (boundFirst + N2 + boundThird)
  refine ⟨k, fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, neg_one_zpow_mul_self3, hSubLe7⟩ := no y h
  let U := D.lieCenter K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact hAdCompat x x' _ (neg_mem b) _ (neg_mem b')⟩
  have hYGood : D.IsAdmissibleExtension U y := ⟨h, fun x hx x' hx' => ⟨lieCenter_isSub x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    mem_real_span_iff_rho_add_central.2 fun φ => ⟨mem_real_span_iff_rho_add_central.1 (hXGood y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (hPhiAffine φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (mem_real_span_iff_rho_add_central.1 a1.2.2 φ)) (Submodule.mem_sup_right (hPartnerMem φ))⟩⟩
  have e : (blockProjectionMatrix α.mulVecLin.graph ⊔ blockProjectionMatrix ((⊥ : RationalSubspace D.n).prod V) ⊔ blockProjectionMatrix ((⊥ : RationalSubspace D.n).prod T)) ⊓ blockProjectionMatrix ((D.lieCenter K).prod ⊥) =
      blockProjectionMatrix (U.prod ⊥) := by
    rw [blockProjection_sup, blockProjection_sup, blockProjection_inf]
    refine congrArg blockProjectionMatrix (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := compat_prod_of_compat (compatible_of_admissible hYGood) (PrimeFiltrationFamily.bot_compatible a1.1)
  rw [← e] at o
  obtain ⟨N, nb, down2⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, boundFirst, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨compat_prod_of_compat (PrimeFiltrationFamily.bot_compatible h) (compatible_of_admissible a1), N', by omega, level_bot_prod_of_level d⟩, List.forall_mem_cons.2 ⟨⟨neg_one_zpow_mul_self3, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨hSubLe7, boundThird, by omega, d3⟩⟩⟩⟩) o
  rw [e] at down2
  refine ⟨N, ⟨U, hYGood, fun x hx x' hx' => ?_, level_fst_of_level_prod down2⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.partner (realMatrix α *ᵥ y + z) ≤ (D.partner y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (admissible_minimal_subspace h).2.1 m hm m' hm', (hAdCompat m m' t ht t' ht').symm⟩,
    mem_real_span_iff_rho_add_central.2 fun φ => hPhiAffine φ y ▸ Submodule.add_mem_sup ⟨_, mem_real_span_iff_rho_add_central.1 (admissible_minimal_subspace h).2.2 φ, rfl⟩ (hPartnerMem φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (lieCenter_isSub x hx.1 x' hx'.1) ((sInf_le (hXGood y h).2 : D.partner y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine PrimeFiltrationFamily.trace_form_nondegenerate (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩ trivial fun v _ => ?_
  rw [killing_eq_trace_ad_mul]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm w, neg_eq_zero]
  refine mem_centralizer_iff2.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [hAdConj, ad_mul_vec_antisymm w, mulVec_neg, hAdConj, f, cm _ t ht, neg_zero, mulVec_zero]

end PureShimura2.Top.ProductDatumLevels
