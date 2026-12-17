/- Reading edition
Defines vanishing loci of weighted homogeneous polynomials, represents coordinates by
monomials, and uses derivations on ultrapower germs to propagate vanishing along flows
toward a uniform fiber height bound.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.MixedShimura.A.AlgebraicityAndSmallHeightGerms
import P.MixedShimura.B.BalancedExponentsAndCornerInvariance

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.RelationInput
open Matrix Complex Siegel2 Filter Topology MixedShimura2 MixedShimura2.Special2 MixedShimura2.Special2.ResidueBox
open MvPolynomial (aeval eval X C rename bind₁ aeval_X aeval_rename aeval_bind₁)
variable {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} {ι κ : Type}

theorem ht_nonneg10 [Fintype κ] {k : ComplexSubfield} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  (Finset.sum_nonneg fun i _ => normHeight_nonneg (y i)).trans (ResidueBox.ht_eq y).ge
theorem spec {F : MvPolynomial (ι ⊕ κ) ℤ} {k : ℕ} (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ) :
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous k ∧ ∀ x, eval x P = aeval (Sum.elim a x) F := by
  refine ⟨aeval (Sum.elim (fun i => C (a i)) X) F, ?_, fun x => ?_⟩
  · rw [F.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    rw [MvPolynomial.aeval_monomial, ← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial κ ℂ)]
    refine (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
    beta_reduce
    rw [smul_eq_mul, mul_comm]
    cases i
    exacts [(MvPolynomial.isHomogeneous_C _ _).pow _, (MvPolynomial.isHomogeneous_X _ _).pow _]
  · refine (MvPolynomial.comp_aeval_apply _ (eval x).toIntAlgHom F).trans (congrArg (aeval · F) (funext ?_))
    exact Sum.rec (fun _ => MvPolynomial.eval_C _) fun _ => MvPolynomial.eval_X _
theorem aeval_eq_zero_iff_of_proportional {F : MvPolynomial (ι ⊕ κ) ℤ} (h : ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ)
    {x y : κ → ℂ} (e : NonzeroScalarProportional x y) : aeval (Sum.elim a x) F = 0 ↔ aeval (Sum.elim a y) F = 0 := by
  obtain ⟨s, s0, rfl⟩ := e
  obtain ⟨P, p1, p2⟩ := spec h.choose_spec a
  rw [← p2, ← p2, toFiltration_smul2 p1, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

def vanishingLocus (D : MixedShimura2.AsympMonotone g r M 𝔲) (𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)) (a : ι → ℂ) : Set (CoordinateFamily (g + r)) :=
  {p ∈ siegelBlockMatrices g r | ∀ F ∈ 𝒢, aeval (Sum.elim a (D.θ p)) F = 0}
theorem exists_monomial_representation (D : MixedShimura2.AsympMonotone g r M 𝔲) (c₀ : UpperIndex r → Siegel2.LayeredIndex g M) {T₀ : CoordinateFamily (g + r)} (h : T₀ ∈ siegelBlockMatrices g r) : ∃ (e : Fin D.n → UpperIndex r → ℤ)
    (φ : Fin D.n → MvPolynomial (PreservesUpper g r M ⊕ Fin D.n) ℤ), (∀ i, IsBalancedRelation 𝔲 (e i)) ∧ ∀ T, (∀ o, MixedShimura2.co M T (o, c₀ o) ≠ 0) →
      NonzeroScalarProportional (fun i => aeval (hNormSmul c₀ e T) (φ i)) (D.θ T) := by
  classical
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.model.ne _ h)
  let b : Fin D.n → UpperIndex r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i), fun i => ?_, fun T hT2 => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [dot_quad_indicator_eq, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have n1 : ∀ i, ∏ o, MixedShimura2.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (hT2 o)
  refine ⟨_, n1 i₀, funext fun i => ?_⟩
  have hThetaProd : D.θ T i = ∏ k, MixedShimura2.co M T k ^ D.α i k := Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have hProdRegroup : ∏ k : PreservesUpper g r M, MixedShimura2.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, MixedShimura2.co M T (o, c₀ o) ^ b i o := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (MixedShimura2.co M T (o, c₀ o))
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, aeval_X, hNormSmul, Sum.elim_inl,
    Sum.elim_inr, div_pow, zpow_sub₀ (hT2 _), zpow_natCast, Finset.prod_div_distrib, hThetaProd, hProdRegroup]
  rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
theorem eventually_constant_along_deformation (hPullCompat : MumfordTateAlgebraStatement) {D : MixedShimura2.AsympMonotone g r M 𝔲} {𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)}
    (h : ∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) {c₀ : UpperIndex r → Siegel2.LayeredIndex g M}
    {ψ : CoordinateFamily (g + r) → Fin D.n → ℂ} (hψ : ∀ T, (∀ o, MixedShimura2.co M T (o, c₀ o) ≠ 0) → NonzeroScalarProportional (ψ T) (D.θ T)) {a : ι → ℂ} {T Δ : CoordinateFamily (g + r)}
    (hT : T ∈ vanishingLocus D 𝒢 a) (ne : ∀ o, MixedShimura2.co M T (o, c₀ o) ≠ 0) {S : CoordinateFamily r} (h1 : Δ.IsSymm) (h2 : tau2 Δ = 0) (h3 : S.IsSymm)
    (hAdmissible59 : analyticCurvesStayInSpecial 𝔲 (vanishingLocus D 𝒢 a) T) (h4 : ∀ F ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (ψ (arithmetic_action_preserves_curve T Δ S s))) F = 0) {Y : Type}
    {e : Y → UpperIndex r → ℤ} (he : ∀ χ, IsBalancedRelation 𝔲 (e χ)) (j) : ∀ᶠ s in 𝓝 (0 : ℂ), hNormSmul c₀ e (arithmetic_action_preserves_curve T Δ S s) j = hNormSmul c₀ e T j := by
  obtain ⟨_, 𝒢', -, k⟩ := polynomial_relations_and_flow_invariance hPullCompat g r M 𝔲 D ⊤ (vanishingLocus D 𝒢 a) c₀ ⟨(fun F p => aeval (Sum.elim a (D.θ p)) F) '' 𝒢,
    Set.forall_mem_image.2 fun F m => (spec (h F m).choose_spec a).elim fun P u => ⟨_, P, u.1, fun _ => trivial,
      funext fun p => (u.2 _).symm⟩, Set.ext fun p => and_congr_right fun _ => ⟨fun u _ ⟨F, m, e⟩ => e ▸ u F m, fun u F m => u _ ⟨F, m, rfl⟩⟩⟩
  have ac := deform_mem_and_coord_eq (M := M) hT.1 h1 h2 h3
  have hCoDiff : ∀ o c, Differentiable ℂ fun s => MixedShimura2.co M (arithmetic_action_preserves_curve T Δ S s) (o, c) := fun o c => by
    simp only [fun s => (ac s).2 o c]
    exact (differentiable_theta_line hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  refine (k T hT ne).2 Δ S h1 h2 h3 hAdmissible59 (fun f m => ?_) Y e he j
  filter_upwards [(eventually_all_finset 𝒢).2 h4, eventually_all.2 fun o =>
    (hCoDiff o (c₀ o)).continuous.continuousAt.eventually_ne (by rw [deform_at_zero]; exact ne o)] with s s1 s2
  exact (k _ ⟨(ac s).1, fun F u => (aeval_eq_zero_iff_of_proportional (h F u) a (hψ _ s2)).1 (s1 F u)⟩ s2).1 f m

theorem eventually_vanishing_along_flow (flow : SolutionCurveVanishing) [Fintype ι] [Fintype κ] {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (hK : ∀ a ∈ (⊥ : Subfield ℂ), δ (germRingHom2 𝒰 fun _ => a) = 0)
    {a : ℕ → ι → ℂ} (ha : ∀ i, δ (germRingHom2 𝒰 (a · i)) = 0) {x : ℕ → ℂ → κ → ℂ} (tr : ∀ j, (fun s m => x m s j) ∈ derivationLiftSubring δ)
    {𝒟 : κ → MvPolynomial κ ℚ} (hFlowDeriv : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j, HasDerivAt (x m · j) (aeval (x m s) (𝒟 j)) s) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∀ f : MvPolynomial (ι ⊕ κ) ℤ, (∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0) →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (x m s)) f = 0 := by
  replace hFlowDeriv : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (fun s => Sum.elim (a m) (x m s)) (fun j => aeval (Sum.elim (a m) (x m s))
      (Sum.elim (fun _ => 0) (fun j => rename .inr (MvPolynomial.map (algebraMap ℚ (⊥ : Subfield ℂ)) (𝒟 j))) j)) s := fun m =>
    (hFlowDeriv m).mono fun s hs => hasDerivAt_pi.2 (Sum.rec (fun i => (hasDerivAt_const s (a m i)).congr_deriv (map_zero _).symm) fun j =>
      (hs j).congr_deriv (by simp only [Sum.elim_inr, aeval_rename, Sum.elim_comp_inr, MvPolynomial.aeval_map_algebraMap]))
  replace tr : ∀ j, (fun s m => Sum.elim (a m) (x m s) j) ∈ derivationLiftSubring δ := Sum.rec (fun i => const_mem_liftRing (ha i)) tr
  refine (flow 𝒰 ⊥ _ (fun m => Sum.elim (a m) (x m 0)) _ (δ.restrictScalars ℤ) {f | ∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0} hK
    (fun j => derivation_eq_of_mem_liftRing (tr j) (.of_forall fun m => hasDerivAt_pi.1 (hFlowDeriv m).self_of_nhds j)) fun _ h => h).mono fun m hm f hf => ?_
  simpa only [MvPolynomial.aeval_map_algebraMap] using hm _ (analyticAt_iff_eventually_differentiableAt.2 ((hFlowDeriv m).mono
    fun s h => h.differentiableAt)) rfl (hFlowDeriv m) (MvPolynomial.map (algebraMap ℤ _) f) fun m =>
      (MvPolynomial.aeval_map_algebraMap _ _ _).trans (hf m)
theorem false_of_eventual_deformation_invariance {Y : Type} [Fintype Y] [Fintype ι] {S : UltraHeightData} {D : GaussianFiltrationData S (UpperIndex r) (Siegel2.LayeredIndex g M) Y} {T : ℕ → CoordinateFamily (g + r)} {𝒟} (L : shareChannel D T 𝒟)
    (hD : D.withinBounds) [Nonempty (Siegel2.LayeredIndex g M)] (h0 : GlobalSections2) (hGlobal3 : DerivationHeightStatement) (hTransfer43 : DeterminantRatioDichotomy) (flow : SolutionCurveVanishing) (tan : TangentDerivationLiftStatement g M)
    (hK : ∀ a ∈ (⊥ : Subfield ℂ), germRingHom2 S.𝒰 (fun _ => a) ∈ D.k₀) (a : ℕ → ι → ℂ) (ha : ∀ i, germRingHom2 S.𝒰 (a · i) ∈ D.k₀)
    (h : ∀ m (Δ : CoordinateFamily (g + r)) (Z : CoordinateFamily r), Δ.IsSymm → tau2 Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (ι ⊕ (PreservesUpper g r M ⊕ Y)) ℤ,
      (∀ m, aeval (Sum.elim (a m) (hNormSmul D.c₀ D.e (T m))) f = 0) →
        ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (hNormSmul D.c₀ D.e (arithmetic_action_preserves_curve (T m) Δ Z s))) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), hNormSmul D.c₀ D.e (arithmetic_action_preserves_curve (T m) Δ Z s) j = hNormSmul D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.exists_nonzero_compatible_derivation h0 hGlobal3 hTransfer43
  obtain ⟨Δ, G⟩ := L.exists_ratio_derivation_lift tan δ
  obtain ⟨Z, hZMem, tr⟩ := L.exists_symmetric_flow_lift G h1 h2
  have ci := fun m => extendedCoords_comp_embed D.c₀ D.e (L.mem m) (G.1 m) (hZMem m)
  have ev := eventually_vanishing_along_flow flow δ (fun a ha => GaussianFiltrationData.derivation_eq_zero_of_mem_base_field δ (hK a ha)) (fun i => GaussianFiltrationData.derivation_eq_zero_of_mem_base_field δ (ha i)) (x := fun m => intCast_mulVec_eq D.c₀ D.e (T m) (Δ m) (Z m)) tr
    (𝒟 := flipFirstBlock D.c₀ D.e 𝒟 D.W) fun m => (eventually_all.2 fun o => eventually_ne_zero_along_line (L.mem m).2 _ (localLift (Δ m) o) (L.thetaValue_ne_zero.2 (L.ne m o))).mono
      fun s hs => has_deriv_at_flow_coordinate _ _ (L.mem m) (G.1 m) (hZMem m) (L.aevalTower_aeval_scaled m) hs
  have e : ∀ m s (f : MvPolynomial (ι ⊕ (PreservesUpper g r M ⊕ Y)) ℤ), aeval (Sum.elim (a m) (intCast_mulVec_eq D.c₀ D.e (T m) (Δ m) (Z m) s))
      (rename (Sum.map id flowCoordinateIndex) f) = aeval (Sum.elim (a m) (hNormSmul D.c₀ D.e (arithmetic_action_preserves_curve (T m) (Δ m) (Z m) s))) f := fun m s f => by
    rw [aeval_rename, Sum.elim_comp_map, ci, Function.comp_id]
  have hFunMem : (fun s m => hNormSmul D.c₀ D.e (arithmetic_action_preserves_curve (T m) (Δ m) (Z m) s) j) ∈ derivationLiftSubring δ := by
    simp only [← ci]
    exact tr (flowCoordinateIndex j)
  have := derivation_eq_of_mem_liftRing (d := 0) hFunMem (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq (h m _ _ (G.1 m).1 (G.1 m).2 (hZMem m)
    (fun f hf => (hm _ fun m => (e m 0 f).trans (by rw [deform_at_zero, hf])).mono fun s u => (e m s f).symm.trans u) j))
  simp only [deform_at_zero, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (germ_eq_of_coe_eq (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (germ_eq_of_coe_eq (L.l χ))).trans this)

theorem hDistSwap (𝔞 : OptimalSubvarietyInputs) (sz : ThetaHeightBound4) (u1 : hNeg) (hGlobal3 : DerivationHeightStatement) (flow : SolutionCurveVanishing) (hCoverExists2 : Special2.DerivationFromBoundedRelations) (exists_bounded_coefficient_matrix : LocalDerivativeMatrixBound) (tan : GaloisEquivarianceOfCharpoly) (hSpecialInput : ThetaMonomialRationality)
    (hTransfer43 : DeterminantRatioDichotomy) : UniformFiberHeightBound := by
  classical
  intro g
  have h0 := 𝔞.h0
  have good := 𝔞.b.frobBase
  have hBaseProp := 𝔞.b.hMLeB2
  refine MixedShimura2.EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (sz g) (tan g)) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (hSpecialInput g) (good g))
    (show EventuallyOnPositiveMultiples fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨hSize, sz⟩, tan⟩, ⟨hSpecialInput, c, 𝒯, hg⟩, h4⟩ r 𝔲 D ι _ 𝒢 h𝒢
  suffices H : ∀ θ, ∃ C : ℝ, ∀ a (p : isChartPlace D ⊥ (vanishingLocus D 𝒢 a) θ) (α : ι → p.k), (∀ i, (α i : ℂ) = a i) →
      ht p.y ≤ C * (logRootDiscriminant2 p.k + p.t + Module.finrank ℚ p.k + ht α) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun k k₁ _ _ α V hV T hT y t a2 a3 hNonzero30 ⟨s, c, hScaledNLe, hTagCapacity, hFirstIndexCard⟩ hIterAckFive hIterAckSix => ?_⟩
    subst hV
    have hLogHeightNonneg := ht_nonneg10 α
    choose c' hc' using ((hBaseProp g r M _ 𝒯 hg).off T hNonzero30.1).2
    obtain ⟨p1, p2, hAckBound⟩ := valuation_bound_nonneg_and_finrank_pos k hIterAckSix
    refine (hC (s, fun o => if MixedShimura2.co M T (o, c o) = 0 then c' o else c o, {j | MixedShimura2.co M T j = 0}) _
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, bot_le, a2, a3, hNonzero30, hIterAckFive, hIterAckSix, hScaledNLe, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩ α fun _ => rfl).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg hTagCapacity, if_neg ((hFirstIndexCard μ hμ).trans_ne hTagCapacity), hFirstIndexCard μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose a p α hα hp using fun m : ℕ => hn ((m : ℝ) + 1)
  clear hn
  have hLogHeightNonneg2 := fun m => ht_nonneg10 (α m)
  have hWeightBound := fun m => valuation_bound_nonneg_and_finrank_pos _ (p m).wt
  have q0 : ∀ m, 0 < logRootDiscriminant2 (p m).k + (p m).t + Module.finrank ℚ (p m).k + ht (α m) := fun m => by
    linarith [(hWeightBound m).1, (hWeightBound m).2.1, (hWeightBound m).2.2, hLogHeightNonneg2 m]
  have hAuxApply := fun a C a0 ha => tendsto_div_zero_of_linear_domination (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : UltraHeightData := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).binaryEquiv, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    hAuxApply _ 1 (fun m => add_nonneg (hWeightBound m).1 (hWeightBound m).2.2.le) fun m => by linarith [(hWeightBound m).2.1, hLogHeightNonneg2 m]⟩
  obtain ⟨k₀, k₁, u1, hK0Prop, hK1Prop, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := ratIndicator r 𝔲 s (p 0).bij
  obtain ⟨e₂, φ, he₂, hφ⟩ := exists_monomial_representation D c₀ (p 0).periodPoints2.1
  have pp : ∀ χ, IsBalancedRelation 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ siegelBlockMatrices g r := fun m => (p m).periodPoints2.1
  have hFamilyBound := fun m c => chartCoords_mem_of_balanced_products (fun e => (hSpecialInput r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => co_none_eq_theta_constant2 (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : PreservesUpper g r M ⊕ (weights5 r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = hNormSmul c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, hFamilyBound m c₀ j⟩, fun _ _ => rfl⟩
  have hzInlEq : ∀ o c m, (z (.inl (o, c)) m : ℂ) = MixedShimura2.co M (p m).T (o, c) / MixedShimura2.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, hNormSmul, Sum.elim_inl]
  have hzNoneEq : ∀ c m, (z (.inl (none, c)) m : ℂ) = valueRatio M (c₀ none) (tau2 (p m).T) c := fun c m => by
    rw [hzInlEq, cn, cn, valueRatio]
  have hzNoneMem : ∀ c, weightGapBound S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (toGerm_mem_small_iff_height.2 (hAuxApply (fun m => boundedNormalizedHeight (z (.inl (none, c)) m)) |hSize| (fun m => normHeight_nonneg _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : Siegel2.LayeredIndex g M × Siegel2.LayeredIndex g M → (p m).k,
        ∀ c, (y c : ℂ) = thetaConstantAtLevel M (tau2 (p m).T) c.1 / thetaConstantAtLevel M (tau2 (p m).T) c.2 :=
      ⟨fun c => ⟨thetaConstantAtLevel M (tau2 (p m).T) c.1 / thetaConstantAtLevel M (tau2 (p m).T) c.2, by
        have := hFamilyBound m (fun _ => c.2) (.inl (none, c.1))
        rwa [hNormSmul, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [hzNoneEq, hy, valueRatio])]
    exact (normHeight_le_tupleHeight y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(hWeightBound m).2.1, hLogHeightNonneg2 m]) (add_nonneg (hWeightBound m).1 (hWeightBound m).2.2.le) (abs_nonneg _)))
  have hConstMem : ∀ a (h : ∀ m, a ∈ (p m).k), weightGapBound S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (isAlgebraic_image_numberField k₀ (((germRingHom2 S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have hCoNeZero : ∀ m o, thetaCharAtLevel M (tau2 (p m).T) (c₀ o) (localLift (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (co_eq_theta_mul_exp (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := exists_bounded_coefficient_matrix g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (tau2 (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (localLift (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (hCoNeZero m o)
    (fun c => ⟨hzNoneEq c m, by rw [hzInlEq, co_eq_theta_mul_exp (hT m).1, co_eq_theta_mul_exp (hT m).1, mul_div_mul_right _ _ (GaloisActionOnDomainPoints.ex_ne_zero _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W hIndexJ using hCoverExists2 g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let liftData : GaussianFiltrationData S (UpperIndex r) (Siegel2.LayeredIndex g M) (weights5 r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => DiagonalTorsion M 𝔲 (p m).T,
    fun m => (p m).t, fun m => isDerivativeRelation (c₀ none) (p m).T (p m).k⟩
  have L : shareChannel liftData (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, hzNoneEq, hA, fun m c₁ => hIndexJ c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).hPrimeCase (none, c) :))
      fun h => (p m).ne none (((p m).hPrimeCase _).2 h), hConstMem _ fun m => (p m).ζ, hzNoneMem⟩
  have hg := fun m => chartCoords_height_comparison (c₀ := c₀) h0 (p m).periodPoints2.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, liftData.gen j = weightGapBound S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (Siegel2.LayeredIndex g M) := ⟨c₀ none⟩
  refine false_of_eventual_deformation_invariance L (L.bounded_descent_of_flatness tan exists_bounded_coefficient_matrix h4 hM u1 u4 (fun a ha => hK0Prop.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => hK1Prop x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, hAuxApply _ 1 (fun m => (hWeightBound m).2.1) fun m => by linarith [(hWeightBound m).1, (hWeightBound m).2.2, hLogHeightNonneg2 m]⟩
    (fun j m m' h h' => h (((p m).hPrimeCase j).2 (((p m').hPrimeCase j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 hGlobal3 hTransfer43 flow tan
    (fun a ha => hConstMem a fun m => bot_le (a := (p m).k.toSubfield) ha) a (fun i => germ_eq_of_coe_eq (S := S) (hα · i) ▸ u1.ge (toGerm_mem_small_iff_height.2
      (hAuxApply (fun m => boundedNormalizedHeight (α m i)) 1 (fun m => normHeight_nonneg _) fun m => by linarith [(hWeightBound m).1, (hWeightBound m).2.1, (hWeightBound m).2.2, normHeight_le_tupleHeight (α m) i])))
    fun m Δ Y a1 a2 a3 hNonzero30 => eventually_constant_along_deformation 𝔞.l.hMatrixInput h𝒢 hφ (p m).mem (p m).ne a1 a2 a3 (p m).arithmetic_action_preserves_curve (fun f hf => ?_) pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact hK0Prop.ge (toGerm_mem_bounded_of_height_le fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => boundedNormalizedHeight (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : liftData.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (toGerm_mem_small_iff_height (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (PreservesUpper g r M × PreservesUpper g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, ResidueBox.ht_eq (z · m), Finset.sum_div]
  · have e : ∀ a (T : CoordinateFamily (g + r)), aeval (Sum.elim a (hNormSmul c₀ (Sum.elim e₁ e₂) T)) (bind₁ (Sum.elim (fun i => X (.inl i))
        fun i => rename (.inr ∘ Sum.map id .inr) (φ i)) f) = aeval (Sum.elim a fun i => aeval (hNormSmul c₀ e₂ T) (φ i)) f := fun a T => by
      rw [aeval_bind₁]
      refine congrArg (aeval · f) (funext (Sum.rec (fun i => aeval_X _ _) fun i => (aeval_rename _ _ _).trans ?_))
      exact congrArg (aeval · _) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    exact (hNonzero30 _ fun m => (e _ _).trans ((aeval_eq_zero_iff_of_proportional (h𝒢 f hf) _ (hφ _ (p m).ne)).2 ((p m).mem.2 f hf))).mono
      fun s u => (e _ _).symm.trans u

end MixedShimura3.RelationInput
