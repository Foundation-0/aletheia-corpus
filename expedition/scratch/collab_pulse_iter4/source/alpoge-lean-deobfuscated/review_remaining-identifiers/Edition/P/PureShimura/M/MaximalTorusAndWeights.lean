/- Reading edition
Shows that a suitably centralized rational subspace containing a point lies in a maximal
torus, and relates eigenvalue weights of torus elements to Galois-conjugate data and
l-adic limits.
-/

import P.PureShimura.C.CutOutWeightLogLimits
import P.PureShimura.A.AdicMatrixLimitsAndSpans
import P.PureShimura.S.SemisimpleRationalMatrixSpectralProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.A
open Matrix Finset Filter Topology PureShimura2.hasTranslationInvariantSize PureShimura2.L Polynomial Complex
open LatticeModel (isAdmissibleTorusPoint isFixedTorusConjugate)
open LatticeModel.H (exists_finite_fiber_values matrixCastHom)
open Transfer4 (RulePiece Eqv)

variable {n : ℕ} {U : RationalSubspace n}
theorem galois_comp_mem (σ : IsIntegralAutomorph) {v : Vec2 n ℂ} (h : v ∈ degreeBlock U) : σ ∘ v ∈ degreeBlock U := mem_rationalSpan_iff_forall_functional.2 fun φ => mem_rationalSpan_iff_forall_functional.1 h (φ ∘ₗ (asRatAlgebraEnd σ).toLinearMap)
theorem complexify_mem_iff_mem_real {x : Vec2 n ℝ} : permutationTags x ∈ degreeBlock U ↔ x ∈ project2 U := ⟨fun h => mem_real_span_iff_rho_add_central.2 fun φ => mem_rationalSpan_iff_forall_functional.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
  fun h => mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 h (φ ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)⟩
theorem span_le_of_real_mem {W : Condition n ℂ} (h : ∀ a ∈ U, ratCastVec ℂ a ∈ W) : degreeBlock U ≤ W := Submodule.span_le.2 (Set.forall_mem_image.2 h)
theorem mem_finiteFiberValues_iff {δ : SquareMatrix n ℚ} {b : ℂ} : b ∈ exists_finite_fiber_values δ ↔ b ∈ minpolyRootSet δ := LatticeModel.H.mem_minpolyRoots_iff.trans (mem_rootSet_of_ne (LatticeModel.H.minpoly_ne_zero δ)).symm
theorem rel {ι : Type} [Fintype ι] {δ : SquareMatrix n ℚ} {k : Top.TriBits} {wt : ℂ → ℤ} {q : ℕ} {w : RulePiece q} {Q : ℚ[X]} {u : ℕ → SquareMatrix n ℤ}
    (hr : ∀ b ∈ minpolyRootSet δ, b ∈ k ∧ ‖b‖ = 1) (f : Invariant2 k w.σ) (hNotDvdThree : ¬ q ∣ 3) (h3 : sameValueAt 3 (u 3) 1)
    (h1 : ∀ b ∈ minpolyRootSet δ, ‖aeval b Q‖ = 1 ∧ w.ν (aeval b Q) = w.ν q ^ wt b)
    (h2 : ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ Q) (Transfer4.queryKey (u M))) (b : ι → ℂ) (hb : ∀ i, b i ∈ minpolyRootSet δ) (m : ι → ℤ) :
    ((∀ σ : IsIntegralAutomorph, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
      ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : IsIntegralAutomorph, ∑ i, m i * wt (σ (b i)) = 0 := by
  classical
  have q0 := w.ν.pos (Nat.cast_ne_zero.2 w.hp.1.ne_zero : (q : ℂ) ≠ 0)
  have e : ∀ σ : IsIntegralAutomorph, σ (∏ i, aeval (b i) Q ^ m i) = ∏ i, aeval (σ (b i)) Q ^ m i := fun σ => by simp only [map_prod, map_zpow₀, map_aeval_eq_aeval]
  have v : ∀ σ : IsIntegralAutomorph, w.ν (σ (∏ i, aeval (b i) Q ^ m i)) = w.ν q ^ ∑ i, m i * wt (σ (b i)) := fun σ => by
    rw [e]
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i S a ih => rw [prod_insert a, sum_insert a, map_mul, ih, zpow_add₀ q0.ne', map_zpow₀, (h1 _ (mem_rootSet_of_galois σ (hb i))).2,
        ← _root_.zpow_mul, mul_comm (m i)]
  have y := nu_aeval_unit_at_other_prime (wt := 0) (u := fun _ => u) (fun b m => ⟨(hr b m).1, (hr b m).2, rfl⟩) (fun _ _ => h3) w hNotDvdThree f (fun b m => (h1 b m).1) h2
  refine ⟨fun h => tensor2 (mem_algebraicClosure_iff.1 (prod_mem fun i _ => zpow_mem (IntermediateField.adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 ⟨_, mem_rootSet.1 (hb i)⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _
      (aeval_mem_adjoin_singleton ℚ _))) _)) (fun r p => ?_) (fun σ => by simp [e, fun i => (h1 _ (mem_rootSet_of_galois σ (hb i))).1, -map_prod])
    fun z => nu_prod_sub_one_le (nu_lt_one z) (z.ν.nonneg _) fun i => nu_zpow_sub_one_le (nu_lt_one z) ((y 3 z fun x => hNotDvdThree x.symm.dvd).2 _ (hb i)).2 _, fun t t0 h σ =>
      (zpow_eq_one_iff_right₀ q0.le (nu_lt_one w).ne).1 ((v σ).symm.trans (abs_eq_one_of_root_of_unity t0.ne' (by rw [← map_pow, h, map_one])))⟩
  rcases eq_or_ne r q with rfl | x
  · exact ⟨w, fun σ => by rw [v, h, zpow_zero]⟩
  · exact (exists_padic_place p).imp fun z _ σ => by rw [e]; simp [map_prod, fun i => ((y r z x).2 _ (mem_rootSet_of_galois σ (hb i))).1]

variable {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ} {δ : SquareMatrix D.n ℚ}
theorem exists_torus_containing {U : RationalSubspace D.n} (h : x ∈ D.X) (m : x ∈ project2 U) (a : U ≤ D.lieCenter U) : ∃ 𝔱, isAdmissibleTorusPoint D 𝔱 x ∧ U ≤ 𝔱 := by
  obtain ⟨M, ⟨l, c⟩, z⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W : RationalSubspace D.n | U ≤ W ∧ W ≤ D.lieCenter W} ⟨U, le_rfl, a⟩
  refine ⟨M, ⟨⟨h, fun a p b q => mem_centralizer_iff2.1 (c q) a p ▸ zero_mem _, realSpan_le_realSpan_iff.2 l m⟩, fun b => ⟨fun p => mem_centralizer_iff2.1 (c p), fun p =>
    (le_sup_left.eq_of_not_lt (z (M ⊔ ℚ ∙ b) ⟨l.trans le_sup_left, fun s hs => mem_centralizer_iff2.2 fun t ht => ?_⟩)).ge
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))⟩⟩, l⟩
  obtain ⟨s, hs', _, r, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨t, ht', _, r', rfl⟩ := Submodule.mem_sup.1 ht
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 r
  obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 r'
  simp [ad_add, ad_smul, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, ad_mulVec_self, ad_mul_vec_antisymm b s, p s hs', p t ht',
    mem_centralizer_iff2.1 (c hs') t ht']
theorem relation_consequence_of_bounds (mt : isAdmissibleTorusPoint D 𝔱 x) : degreeBlock (D.partner x) = .span ℂ (Set.range fun σ : IsIntegralAutomorph => σ ∘ (I • permutationTags x)) := by
  have c : ∀ U, x ∈ project2 U → Submodule.span ℂ (Set.range fun σ : IsIntegralAutomorph => σ ∘ (I • permutationTags x)) ≤ degreeBlock U := fun U h =>
    Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => galois_comp_mem σ (Submodule.smul_mem _ _ (complexify_mem_iff_mem_real.2 h)))
  refine le_antisymm (span_le_of_real_mem fun a h => (sInf_le (s := {U | D.Sub U ∧ x ∈ project2 U})
    (a := 𝔱 ⊓ ((Submodule.span ℂ (Set.range fun σ : IsIntegralAutomorph => σ ∘ (I • permutationTags x))).restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _))
    ⟨fun a p b q => (mt.2 b).1 q.1 a p.1 ▸ zero_mem _, complexify_mem_iff_mem_real.1 ((Submodule.smul_mem_iff _ I_ne_zero).1 (dual_apply_sum_mul_eval
      (V := .span ℂ (Set.range fun σ : IsIntegralAutomorph => σ ∘ (I • permutationTags x))) (fun σ v h => ?_)
      (fun m h => ?_) (Submodule.subset_span ⟨1, rfl⟩)))⟩ h).2) (c _ (admissible_minimal_subspace mt.1.1).2.2)
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨τ, rfl⟩ := h; exact Submodule.subset_span ⟨σ * τ, rfl⟩
    | zero => exact (_root_.funext fun _ => map_zero σ : σ ∘ (0 : Vec2 D.n ℂ) = 0).symm ▸ zero_mem _
    | add a b _ _ p q => exact (_root_.funext fun _ => map_add σ _ _ : σ ∘ (a + b) = σ ∘ a + σ ∘ b) ▸ add_mem p q
    | smul c a _ p => exact (_root_.funext fun _ => map_mul σ _ _ : σ ∘ (c • a) = σ c • σ ∘ a) ▸ Submodule.smul_mem _ _ p
  · rw [show (Int.cast ∘ m : Vec2 D.n ℂ) = permutationTags (countable_algebraicClosure_rat (matrixCentralizer m)) from _root_.funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer]] at h ⊢
    exact complexify_mem_iff_mem_real.2 (cast_mem_realSpan ⟨cast_mem_realSpan_iff.1 (complexify_mem_iff_mem_real.1 (c _ mt.1.2.2 h)), h⟩)
theorem tor (mt : isAdmissibleTorusPoint D 𝔱 x) (sp : SeparatedByPoints D 𝔱 δ) : ∃ (ω : ℂ → Vec2 D.n ℂ →ₗ[ℂ] ℂ) (wt : ℂ → ℤ), ∀ b ∈ exists_finite_fiber_values δ, (∀ t ∈ degreeBlock 𝔱, ∀ v,
    matrixCastHom ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : IsIntegralAutomorph, ω b (σ.symm ∘ (I • permutationTags x)) = wt (σ b) := by
  have : ∀ b ∈ exists_finite_fiber_values δ, ∃ ω : Vec2 D.n ℂ →ₗ[ℂ] ℂ, ∀ t ∈ degreeBlock 𝔱, ∀ v, matrixCastHom ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω t • v := fun b m => by
    obtain ⟨z, z0, e⟩ := LatticeModel.H.exists_eigenvector_of_mem_roots m
    obtain ⟨φ, p⟩ := Module.Projective.exists_dual_eq_one ℂ z0
    refine ⟨φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ adLinear D.L ℂ, fun t h v w => span_le_of_real_mem (W := LinearMap.eqLocus
      (toLin'.toLinearMap.flip v ∘ₗ adLinear D.L ℂ) ((φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ adLinear D.L ℂ).smulRight v)) (fun a h => ?_) h⟩
    obtain ⟨c, k⟩ := (LatticeModel.H.eigenvalue_of_commute_fix sp.2.2.1 sp.1.2.2 sp.2.2.2).2 (ad D.L ℚ a + 1) (by
      rw [add_mul, mul_add, sp.1.1.1, sp.1.2.2 a h, one_mul, mul_one]) (fun s p => by
        rw [add_mulVec, (mt.2 s).1 p a h, zero_add, one_mulVec]) b m
    simp only [map_add, map_one, add_mulVec, one_mulVec, ← eq_sub_iff_add_eq, show matrixCastHom ℂ (ad D.L ℚ a) = ad D.L ℂ (ratCastVec ℂ a) from
      map_ad (algebraMap ℚ ℂ) a] at k
    change ad D.L ℂ (ratCastVec ℂ a) *ᵥ v = φ (ad D.L ℂ (ratCastVec ℂ a) *ᵥ z) • v
    rw [k v w, k z e, map_sub, map_smul, p, smul_eq_mul, mul_one, sub_smul, one_smul]
  choose! ω h using this
  have μ : I • permutationTags x ∈ degreeBlock 𝔱 := Submodule.smul_mem _ _ (complexify_mem_iff_mem_real.2 mt.1.2.2)
  have : ∀ b ∈ exists_finite_fiber_values δ, ∃ w : ℤ, ω b (I • permutationTags x) = w := fun b m => by
    obtain ⟨z, z0, e⟩ := LatticeModel.H.exists_eigenvector_of_mem_roots m
    have c := congrArg (· *ᵥ z) (show ad D.L ℂ (I • permutationTags x) ^ 3 = ad D.L ℂ (I • permutationTags x) by
      rw [ad_smul, _root_.smul_pow, ad_complex_cube (PrimeFiltrationFamily.mem_period_points_of_mem_domain mt.1.1), I_pow_three, neg_smul_neg])
    simp only [pow_three, ← mulVec_mulVec, h b m _ μ z e, mulVec_smul, smul_smul] at c
    replace c := smul_left_injective ℂ z0 c
    generalize ω b _ = s at c
    rcases mul_eq_zero.1 (show s * ((s - 1) * (s + 1)) = 0 by linear_combination c) with h | h
    · exact ⟨0, by simp [h]⟩
    exact (mul_eq_zero.1 h).elim (fun h => ⟨1, by simp [sub_eq_zero.1 h]⟩) fun h => ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
  choose! wt hw using this
  refine ⟨ω, wt, fun b m => ⟨h b m, fun σ => ?_⟩⟩
  obtain ⟨z, z0, e⟩ := LatticeModel.H.exists_eigenvector_of_mem_roots m
  have m' := mem_finiteFiberValues_iff.2 (mem_rootSet_of_galois σ (mem_finiteFiberValues_iff.1 m))
  have := congrArg (σ.symm.toRingHom ∘ ·) (h _ m' _ μ (σ ∘ z) (((congrArg (· *ᵥ _) (Matrix.ext fun _ _ =>
    (map_ratCast σ _).symm)).trans (map_comp_mulVec3 σ.toRingHom _ z).symm).trans (e ▸ _root_.funext fun _ => map_mul σ _ _)))
  simp only [map_comp_mulVec3, map_ad, hw _ m', show σ.symm.toRingHom ∘ σ ∘ z = z from _root_.funext fun _ => σ.symm_apply_apply _] at this
  exact smul_left_injective ℂ z0 ((h b m _ (galois_comp_mem σ.symm μ) z e).symm.trans (this.trans (_root_.funext fun i => by simp)))

theorem ultrametric_and_continuous {l : ℕ} [Fact l.Prime] {F : Type} [NormedField F] (J : ℚ_[l] →+* F) (h : ∀ a, ‖J a‖ = ‖a‖)
    (add7 : IsNonarchimedean (norm : F → ℝ)) : IsUltrametricDist F ∧ Continuous J :=
  ⟨IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm add7, (AddMonoidHomClass.isometry_of_norm J h).continuous⟩
section
variable {ω : ℂ → Vec2 D.n ℂ →ₗ[ℂ] ℂ} {wt : ℂ → ℤ} (mt : isAdmissibleTorusPoint D 𝔱 x) (hω : ∀ b ∈ exists_finite_fiber_values δ, (∀ t ∈ degreeBlock 𝔱, ∀ v,
  matrixCastHom ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : IsIntegralAutomorph, ω b (σ.symm ∘ (I • permutationTags x)) = wt (σ b))
include mt hω
theorem change_support_weight_bound {l : ℕ} [Fact l.Prime] (size2 : LogarithmExistence) (P : Place2 l) {F : Type} [NormedField F] [CharZero F] (e : ℂ →+* F)
    (hCont11 : Continuous (e.comp P.j)) (Q : ℕ → ℚ[X]) (g : SquareMatrix D.n ℚ_[l]) (y : Vec2 D.n ℚ_[l]) (i : ∀ s, isFixedTorusConjugate D 𝔱 (aeval δ (Q s)))
    (h : IsMatrixLogarithm g (ad D.L _ y)) (t : Tendsto (fun s => (aeval δ (Q s)).map (Rat.castHom ℚ_[l])) atTop (𝓝 g)) : P.j ∘ y ∈ degreeBlock 𝔱 ∧
      ∀ b ∈ exists_finite_fiber_values δ, ∃ t, Tendsto (fun s => e (aeval b (Q s))) atTop (𝓝 t) ∧ HasLogLimit l t (e (ω b (P.j ∘ y))) := by
  have hYMem17 : P.j ∘ y ∈ degreeBlock 𝔱 := comp_mem_complexSpan _ (mem_span_iff_functionals.2 fun φ => (mt.2 _).2 fun a m => _root_.funext fun c => by
    have f : g *ᵥ ratCastVec ℚ_[l] a = ratCastVec _ a := tendsto_nhds_unique
      (((continuous_id.matrix_mulVec (continuous_const (y := ratCastVec ℚ_[l] a))).tendsto g).comp t) (tendsto_const_nhds.congr fun s =>
        (congrArg (ratCastVec ℚ_[l]) ((i s).2.2 a m)).symm.trans (map_comp_mulVec3 (Rat.castHom ℚ_[l]) (aeval δ (Q s)) a))
    have := congrArg φ (congrFun ((ad_mul_vec_antisymm (ratCastVec ℚ_[l] a) y).trans (neg_eq_zero.2 ((degree4 size2 P h).mulVec_eq_zero_of_fixed f))) c)
    rw [← show (ad D.L ℚ a).map (Rat.castHom ℚ_[l]) = ad D.L _ (ratCastVec ℚ_[l] a) from map_ad _ a] at this
    simpa [mulVec, dotProduct, ← Rat.smul_def] using this)
  refine ⟨hYMem17, fun b m => ?_⟩
  obtain ⟨z, z0, w⟩ := LatticeModel.H.exists_eigenvector_of_mem_roots m
  obtain ⟨c, zc⟩ := Function.ne_iff.1 z0
  replace zc := (_root_.map_ne_zero e).2 zc
  have e1 : ∀ A : SquareMatrix D.n ℚ, (A.map (Rat.castHom ℚ_[l])).map (e.comp P.j) *ᵥ (e ∘ z) = e ∘ (matrixCastHom ℂ A *ᵥ z) := fun A => by
    rw [map_comp_mulVec3]
    exact congrArg (· *ᵥ (e ∘ z)) (Matrix.ext fun a b => (map_ratCast (e.comp P.j) (A a b)).trans (map_ratCast e (A a b)).symm)
  have t' : ∀ c, Tendsto (fun s => e (aeval b (Q s)) * e (z c)) atTop (𝓝 ((g.map (e.comp P.j) *ᵥ (e ∘ z)) c)) := fun c =>
    (tendsto_pi_nhds.1 ((((continuous_id.matrix_map hCont11).matrix_mulVec (continuous_const (y := e ∘ z))).tendsto g).comp t) c).congr
      fun s => (congrFun (e1 (aeval δ (Q s))) c).trans (by rw [LatticeModel.H.cast_aeval_mulVec_eigenvector w]; exact map_mul e _ _)
  have t1 := ((t' c).div_const (e (z c))).congr fun s => mul_div_cancel_right₀ _ zc
  refine ⟨_, t1, logLimit_of_eigen (π := of fun i _ => e (z i)) ((degree4 size2 P h).map hCont11) (fun p => zc (congrFun (congrFun p c) c))
    (Matrix.ext fun i _ => tendsto_nhds_unique (t' i) (t1.mul_const _)) (Matrix.ext fun i _ => ?_)⟩
  show ((ad D.L _ y).map (e.comp P.j) *ᵥ (e ∘ z)) i = _
  rw [RingHom.coe_comp, ← Matrix.map_map, ← map_comp_mulVec3, map_ad, (hω b m).1 _ hYMem17 z w]
  exact map_mul e _ _
theorem mem_degreeBlock_partner (sp : SeparatedByPoints D 𝔱 δ) {y : Vec2 D.n ℂ} (hYMem17 : y ∈ degreeBlock 𝔱) (r : ∀ c : exists_finite_fiber_values δ → ℤ, (∀ σ : IsIntegralAutomorph, ∑ b, c b * wt (σ b) = 0) →
    ∑ b, c b * ω b y = 0) : y ∈ degreeBlock (D.partner x) := by
  classical
  have le : D.partner x ≤ 𝔱 := sInf_le mt.1.2
  let Ω : Vec2 D.n ℂ →ₗ[ℂ] exists_finite_fiber_values δ → ℂ := LinearMap.pi fun b => ω b
  obtain ⟨y', m', z⟩ : Ω y ∈ (degreeBlock (D.partner x)).map Ω := by
    by_contra z
    obtain ⟨φ, p, p'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem z inferInstance
    obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ (exists_finite_fiber_values δ)).surjective φ
    refine p ((dotProduct_comm _ _).trans (dual_apply_sum_mul_eval (V := ⨅ σ : IsIntegralAutomorph, LinearMap.ker (dotProductEquiv ℂ _ fun b : exists_finite_fiber_values δ => (wt (σ b) : ℂ)))
      (W := LinearMap.ker (dotProductEquiv ℂ _ (Ω y))) (fun τ v h => (Submodule.mem_iInf _).2 fun σ => by
        simpa [dotProduct] using congrArg τ ((Submodule.mem_iInf _).1 h σ)) (fun c h => ?_)
      ((Submodule.mem_iInf _).2 fun σ => (dotProduct_comm _ _).trans ((congrArg (c ⬝ᵥ ·) (_root_.funext fun b =>
        ((hω b b.2).2 σ).symm)).trans (p'.le ⟨_, ⟨_, (relation_consequence_of_bounds mt).ge (Submodule.subset_span ⟨σ.symm, rfl⟩), rfl⟩, rfl⟩)))))
    simpa [dotProduct, mul_comm, Ω] using r c fun σ => Int.cast_injective (α := ℂ) (by
      simpa [dotProduct, mul_comm] using (Submodule.mem_iInf _).1 h σ)
  obtain rfl : y' = y := ad_injective (PrimeFiltrationFamily.mem_period_points_of_mem_domain mt.1.1) (toLin'.injective (LinearMap.ext ((LatticeModel.H.annihilates_of_separable sp.2.2.1).ext fun b m v w =>
    ((hω b m).1 _ (Submodule.span_mono (Set.image_mono le) m') v w).trans ((congrArg (· • v) (congrFun z ⟨b, m⟩)).trans
      ((hω b m).1 _ hYMem17 v w).symm))))
  exact m'
theorem binaryValuation (sp : SeparatedByPoints D 𝔱 δ) {w : Vec2 D.n ℂ} {χ : Vec2 D.n ℂ →ₗ[ℂ] ℂ} (hw : w ≠ 0 ∧ ∀ z ∈ degreeBlock (D.partner x), Lie.monoElt D.L ℂ z w = χ z • w) :
    ∃ b ∈ exists_finite_fiber_values δ, ∀ z ∈ degreeBlock (D.partner x), χ z = ω b z := by
  have le : D.partner x ≤ 𝔱 := sInf_le mt.1.2
  have K := LatticeModel.H.annihilates_of_separable sp.2.2.1
  obtain ⟨b, hMem57, p⟩ := exists_ne_zero_of_sum_ne_zero ((sum_mulVec _ _ _).symm.trans_ne (by rw [K.one2, one_mulVec]; exact hw.1))
  refine ⟨b, hMem57, fun z a => smul_left_injective ℂ p ?_⟩
  have a' := Submodule.span_mono (Set.image_mono le) a
  have c : ad D.L ℂ z * matrixCastHom ℂ δ = matrixCastHom ℂ δ * ad D.L ℂ z := toLin'.injective (LinearMap.ext <| K.ext fun c m v w => by
    simp only [toLin'_apply, ← mulVec_mulVec, w, mulVec_smul, (hω c m).1 z a' v w, smul_comm c])
  simp only [← mulVec_smul, ← hw.2 z a, Lie.monoElt]
  rw [mulVec_smul, ← (hω b hMem57).1 z a' _ (K.norm_charpoly_root_le b _), mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ _) (intertwine_aeval c _).symm
end

theorem twisted_minor_bound_holds (size2 : LogarithmExistence) (pl : CoordinateDenominatorBound) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (hTranslationSize : PlaceExistenceHypothesis) (sep : TorsionReductionRigidity) (idealUnit : FixingEndomorphismProperties) (fin : ThetaTorsionAndClosedSubgroupBounds) (S : Scheme2) (ord : EigenDecomposition S) : factorial_power_intertwined_mod_subgroup S :=
    fun D x k l _ P hPCond hPRel cm => by
  classical
  have hSubmoduleLe : D.partner x ≤ D.lieCenter (D.partner x) := fun a p => mem_centralizer_iff2.2 fun b q => cm.2.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
  obtain ⟨𝔱, mt, le⟩ := exists_torus_containing cm.1 (admissible_minimal_subspace cm.1).2.2 hSubmoduleLe
  obtain ⟨k₁, _, ord⟩ := ord D hPRel
  obtain ⟨δ, sp, hDeltaCond, -⟩ := sep D 𝔱 x mt
  obtain ⟨N, hNCond, ord⟩ := ord 𝔱 x δ mt sp
  obtain ⟨ω, wt, hω⟩ := tor mt sp
  obtain ⟨E₀, _, hBaseFieldCond, dp⟩ := deep size2 P zilber_pink_of_orthogonal_to_both fin hPCond
  have := (roots_finite2 δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := minpolyRootSet δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨E, _, hBaseFieldLe, l1⟩ : ∃ E : Top.TriBits, FiniteDimensional ℚ E ∧ E₀ ≤ E ∧ k₁ ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ) ≤ E :=
    ⟨E₀ ⊔ _, inferInstance, le_sup_left, le_sup_right⟩
  rw [← adicSpan_eq_of_le size2 P (hBaseFieldCond.trans hBaseFieldLe), DetectsCenterCharacters, traceOrthogonalCenter, inf_eq_left.2 hSubmoduleLe]
  have nm : ∀ ψ, isFixedTorusConjugate D 𝔱 ψ → ∀ b ∈ minpolyRootSet ψ, ‖b‖ = 1 := fun ψ h => (idealUnit D x mt.1.1 ψ h.1.1 h.2.1 (realSpan_le_iff (W := LinearMap.eqLocus
    (realMatrix ψ).mulVecLin LinearMap.id).2 (fun a m => (realMatrix_mulVec_cast ψ a).trans (congrArg countable_algebraicClosure_rat (h.2.2 a m))) mt.1.2.2)).2.2.1
  have H : ∀ q (w : RulePiece q) u, ¬ q ∣ 3 * N * l → One w E → (S.C D).GaloisCompatibleData w.σ x x u → ∃ Q : ℚ[X], isFixedTorusConjugate D 𝔱 (aeval δ Q) ∧
      (∀ s, ∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (Transfer4.queryKey (u (l ^ s)))) ∧ ∀ (ι : Type) [Fintype ι] (b : ι → ℂ),
        (∀ i, b i ∈ minpolyRootSet δ) → ∀ m : ι → ℤ, ((∀ σ : IsIntegralAutomorph, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
          ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : IsIntegralAutomorph, ∑ i, m i * wt (σ (b i)) = 0 := fun q w u nd o m => by
    obtain ⟨ψ, i, e, s⟩ := ord q w u (fun z => nd ((z.mul_left 3).mul_right l)) (o.mono l1) m
    obtain ⟨Q, rfl⟩ := hDeltaCond ψ i
    have c := (w.hp.1.coprime_iff_not_dvd.2 fun z => nd (z.mul_left _)).symm
    refine ⟨Q, i, fun s => ⟨q, c, e _ (hIgnore s) (c.pow_left s)⟩, fun ι _ => rel (fun b m => ⟨l1 (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m⟩) o.perm_apply_eq_of_fixes_torsion (fun z => nd ((z.mul_right N).mul_right l))
      ((S.C D).wf _ _ _ _ m).2.2.1 (fun b m => ?_) e⟩
    obtain ⟨z, z0, h⟩ := LatticeModel.H.exists_eigenvector_of_mem_roots (mem_finiteFiberValues_iff.2 m)
    exact ⟨nm _ i _ (mem_rootSet.2 ⟨LatticeModel.H.minpoly_ne_zero _, (smul_eq_zero.1 ((LatticeModel.H.cast_aeval_mulVec_eigenvector (LatticeModel.H.cast_aeval_mulVec_eigenvector h Q) _).symm.trans (by
      rw [minpoly.aeval, map_zero, zero_mulVec]))).resolve_right z0⟩), s z _ _ z0 (((hω b (mem_finiteFiberValues_iff.2 m)).1 _ (Submodule.smul_mem _ _
        (complexify_mem_iff_mem_real.2 mt.1.2.2)) z h).trans (congrArg (· • z) ((hω b (mem_finiteFiberValues_iff.2 m)).2 1))) (LatticeModel.H.cast_aeval_mulVec_eigenvector h Q)⟩
  obtain ⟨F, _, e, _, hCont11, n1⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), IsUltrametricDist F ∧ Continuous (e.comp P.j) ∧
      ‖(l : F)‖ < 1 := by
    obtain ⟨v, hValuationCond⟩ := (pl l).2 P (.refl ℂ)
    have := @ultrametric_and_continuous l _ ℂ v.ν.toNormedField P.j hValuationCond v.add7
    exact ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, this.1, this.2, nu_lt_one v⟩
  have := charZero_of_injective_ringHom e.injective
  have key := change_support_weight_bound mt hω size2 P e hCont11
  have h1 : projective_height_properties (S.C D) E x P ≤ degreeBlock (D.partner x) := le_iff2.2 fun σ g y f ⟨⟨u, m, t⟩, h⟩ => by
    have : ∀ s, ∃ Q : ℚ[X], isFixedTorusConjugate D 𝔱 (aeval δ Q) ∧ (∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (Transfer4.queryKey (u (l ^ s)))) ∧
        ∀ c : exists_finite_fiber_values δ → ℤ, (∀ σ : IsIntegralAutomorph, ∑ b, c b * wt (σ b) = 0) → ∏ b, aeval b.1 Q ^ c b = 1 := fun s => by
      obtain ⟨E', _, hE⟩ := (fin D _ k x hPCond _ (hIgnore (l := l) s)).2
      obtain ⟨q, w, nd, o, a⟩ := hTranslationSize E (E ⊔ E') σ (3 * N * l) inferInstance le_sup_left f (mul_pos (by omega) (hIgnore 1 |>.trans_eq (pow_one l)))
      have f' : Invariant2 (E ⊔ E') (σ⁻¹ * w.σ) := fun b m => σ.symm_apply_eq.2 (a b m)
      obtain ⟨u₁, m₁⟩ := (zilber_pink_of_orthogonal_to_both D _ k x hPCond).2.1 _ fun b m => f' b (le_sup_left (b := E') (hBaseFieldLe (hBaseFieldCond m)))
      obtain ⟨Q, i, v, r⟩ := H q w (fun N => u N * u₁ N) nd o
        ((congrArg ((S.C D).GaloisCompatibleData · x x _) (mul_inv_cancel_left σ w.σ)).mp ((S.C D).mul _ _ _ _ _ _ _ m₁ m))
      exact ⟨Q, i, (v s).imp fun _ v => ⟨v.1, mono38 dvd_rfl (reduceMod_eq_iff.1 (by
        rw [map_mul, reduceMod_eq_iff.2 (hE _ _ (fun b m => f' b (le_sup_right (a := E) m)) m₁), map_one, mul_one])) v.2⟩,
        fun c => (r _ _ (fun b : exists_finite_fiber_values δ => mem_finiteFiberValues_iff.1 b.2) c).1⟩
    choose Q i v r using this
    obtain ⟨hYMem17, p⟩ := key Q g y i h (t.tendsto_of_eqv v)
    choose τ p1 p2 using fun b : exists_finite_fiber_values δ => p b b.2
    refine mem_degreeBlock_partner mt hω sp hYMem17 fun c h => e.injective ?_
    have a := logLimit_prod_zpow n1 p2 c
    have t0 : ∀ b, τ b ≠ 0 := fun b z => one_ne_zero (tendsto_nhds_unique ((p2 b).one2 n1) (by
      simp only [z, zero_pow (hIgnore _).ne']; exact tendsto_const_nhds))
    rw [tendsto_nhds_unique (tendsto_finset_prod univ fun b _ => (p1 b).zpow₀ (c b) (.inl (t0 b))) (tendsto_const_nhds.congr fun s => by
      simpa only [map_prod, map_zpow₀, map_one] using congrArg e (r s c h).symm)] at a
    simpa using tendsto_nhds_unique a logLimit_one
  refine ⟨h1, fun s m w χ hw h => ?_⟩
  choose b hMem57 hb using fun i => binaryValuation mt hω sp (hw i)
  obtain ⟨q, v, nd, o, -⟩ := hTranslationSize E E 1 (3 * N * l) ‹_› le_rfl (fun _ _ => rfl) (mul_pos (by omega) (hIgnore 1 |>.trans_eq (pow_one l)))
  obtain ⟨g, y, ⟨u, mu, t⟩, lo⟩ := dp _ (o.mono hBaseFieldLe).perm_apply_eq_of_fixes_torsion
  obtain ⟨Q, i, ev, r⟩ := H q v u nd o mu
  have hPointRel := le_iff2.1 (le_refl (projective_height_properties (S.C D) E x P)) _ g y o.perm_apply_eq_of_fixes_torsion ⟨⟨u, mu, t⟩, lo⟩
  choose τ p1 p2 using fun i' => (key (fun _ => Q) g y (fun _ => i) lo (t.tendsto_of_eqv ev)).2 _ (hMem57 i')
  have a := logLimit_prod_zpow n1 p2 m
  rw [show ∑ i, m i * e (ω (b i) (P.j ∘ y)) = 0 by
    simpa [fun i => hb i _ (h1 hPointRel)] using congrArg e (h _ ⟨h1 hPointRel, Submodule.mem_sup_left hPointRel⟩)] at a
  obtain ⟨c, c0, a⟩ := a.fin n1
  have := (r _ b (fun i => mem_finiteFiberValues_iff.1 (hMem57 i)) m).2 c c0 (e.injective (by
    simpa only [map_pow, map_prod, map_zpow₀, map_one, fun i => tendsto_nhds_unique tendsto_const_nhds (p1 i)] using a))
  intro z hz
  simp only [fun i => hb i z hz]
  simpa using ((relation_consequence_of_bounds mt).le.trans (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => by
    simpa [← fun i => (hω _ (hMem57 i)).2 σ.symm] using congrArg (Int.cast : ℤ → ℂ) (this σ.symm))) :
      _ ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω (b i))) hz

end PureShimura2.BinaryPolynomial2.A
