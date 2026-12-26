/- Reading edition
Uses character independence of exponential gradings, algebraic independence arguments and
uniform degree representations of monomial ratios to show defining ideals are over
algebraic numbers, assembling the approximate parallelogram limit.
-/

import P.MixedShimura.R.RationalQuadraticFormsAndDualBases

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.C
open Matrix Complex Siegel2 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

theorem over_monomial_one {σ : Type} (K : Subfield ℂ) (β : σ →₀ ℕ) : Over K (monomial β 1) :=
  over_iff_exists_map.2 ⟨monomial β 1, by simp⟩
theorem formsOver_comp_subset {A κ ι : Type} (θ : A → κ → ℂ) {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) (K : Subfield ℂ) :
    F.formsOver (fun T => monomialMap α (θ T)) K ⊆ F.formsOver θ K := by
  rintro _ ⟨k, P, a, b, rfl⟩
  exact ⟨_, bind₁ (fun i => monomial (α i) 1) P, a.aeval _ fun i => isHomogeneous_monomial _ (h i),
    over_bind b _ fun i => over_monomial_one K _, funext fun T => by simp only [eval_bind, eval_monomial_eq_mul, one_mul]; rfl⟩
theorem homogeneous_monomial_ratio_mem {κ ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {K : Subfield ℂ} {x : κ → ℂ}
    (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) : monomialMap α x i / monomialMap α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [ratio_eq_of_proportional (proportional_homogeneous_monomials h (x := fun k => x k / x c) ⟨x c, hc, funext fun k => (mul_div_cancel₀ _ hc).symm⟩)]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
theorem exists_common_monomial_degree (D : AsympMonotone g r M 𝔲) : ∃ N, ∀ i, degree (D.α i) = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
open Classical in
theorem sum_coeffs_eq_zero_of_character_relation {H ι : Type} [Monoid H] (s : Finset ι) (a : ι → ℂ) (ψ : ι → H →* ℂ) (h : ∀ x, ∑ i ∈ s, a i * ψ i x = 0)
    (f) (hf : f ∈ s.image ψ) : ∑ i ∈ s with ψ i = f, a i = 0 :=
  linearIndependent_iff'.1 (linearIndependent_monoidHom H ℂ) _ (fun f => ∑ i ∈ s with ψ i = f, a i) (funext fun x => by
    rw [Finset.sum_apply, Pi.zero_apply, ← h x, ← Finset.sum_fiberwise_of_maps_to fun i => Finset.mem_image_of_mem ψ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]) f hf
def weightCharacter (𝔲 : Sub r) (β : PreservesUpper g r M →₀ ℕ) : Multiplicative (baseChangeSubmodule ℂ 𝔲) →* ℂ where
  toFun S := ex (complexWeightForm β S.toAdd.1)
  map_one' := (congrArg ex (map_zero _)).trans ex_zero
  map_mul' _ _ := (congrArg ex (map_add _ _ _)).trans (ex_add _ _)
theorem isWeightCompatible_of_energy_eq {β β' : PreservesUpper g r M →₀ ℕ} (d : degree β = degree β') (h : weightCharacter 𝔲 β = weightCharacter 𝔲 β') : IsWeightCompatible 𝔲 β β' :=
  isWeightCompatible_iff_form.2 ⟨d, fun S m => by_contra fun n => by
    obtain ⟨k, hk⟩ := exists_int_sub_eq_of_ex_eq (DFunLike.congr_fun h (.ofAdd ⟨_, Submodule.subset_span
      ⟨_, 𝔲.smul_mem (rationalWeightForm β S - rationalWeightForm β' S)⁻¹ m, rfl⟩⟩))
    simp only [toAdd_ofAdd, gradingOf_ratCast, ← form_apply_eq_wt, map_smul, smul_eq_mul] at hk
    rw [← Rat.cast_sub, ← sub_div, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.2 n)] at hk
    have : (1 : ℚ) = 2 * k := by
      have : (1 / 2 : ℚ) = k := by exact_mod_cast hk
      linarith
    norm_cast at this
    omega⟩
theorem eq_zero_of_vanish_nonzero_torus {σ τ : Type} {K : Subfield ℂ} {b : σ → ℂ} (hb : AlgebraicIndependent K b) {R : MvPolynomial (τ ⊕ σ) ℂ}
    (o : Over K R) (h : ∀ t : τ → ℂ, (∀ i, t i ≠ 0) → eval (Sum.elim t b) R = 0) : R = 0 := by
  obtain ⟨Q, rfl⟩ := over_iff_exists_map.1 o
  let Φ : MvPolynomial (τ ⊕ σ) K →+* MvPolynomial τ (MvPolynomial σ K) :=
    eval₂Hom (RingHom.comp C C) (Sum.elim X fun i => C (X i))
  have e1 : (eval₂Hom (rename (R := K) Sum.inr).toRingHom fun i => X (Sum.inl i)).comp Φ = RingHom.id _ :=
    ringHom_ext (fun a => by simp [Φ]) (by rintro (i | i) <;> simp [Φ])
  have e2 : ∀ t, ((eval t).comp (map (aeval b).toRingHom)).comp Φ = (eval (Sum.elim t b)).comp (map K.subtype) :=
    fun t => ringHom_ext (fun a => by simp [Φ]; rfl) (by rintro (i | i) <;> simp [Φ])
  have : Φ Q = 0 := map_injective (aeval b).toRingHom hb (by
    rw [map_zero]
    exact funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun t ht =>
      (RingHom.congr_fun (e2 t) Q).trans ((h t fun i => ht i trivial).trans (map_zero _).symm))
  rw [show Q = 0 from (RingHom.congr_fun e1 Q).symm.trans (by rw [RingHom.comp_apply, this, map_zero]), map_zero]
theorem exists_uniform_degree_ratio_rep {κ ι : Type} [Fintype ι] (A B : ι → κ →₀ ℕ) (h : ∀ i, degree (A i) = degree (B i)) :
    ∃ (α : Option ι → κ →₀ ℕ) (N : ℕ), (∀ i, degree (α i) = N) ∧ ∀ x, (∀ i, normExponent x (B i) ≠ 0) →
      monomialMap α x none ≠ 0 ∧ ∀ i, monomialMap α x (some i) / monomialMap α x none = normExponent x (A i) / normExponent x (B i) := by
  classical
  refine ⟨fun o => o.elim (∑ i, B i) fun i => A i + ∑ j ∈ Finset.univ.erase i, B j, degree (∑ i, B i), ?_, fun x n =>
    ⟨(monomial_finset_sum _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i), fun i => ?_⟩⟩
  · rintro (_ | i)
    · rfl
    · change degree (_ + _) = _
      rw [map_add, h, ← map_add, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  · change normExponent x (_ + _) / normExponent x (∑ i, B i) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), monomial_add3, monomial_add3,
      mul_div_mul_right _ _ ((monomial_finset_sum _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i))]
theorem growth_rate_le_of_none_eq_one (hR : hLambdaR) (K : Subfield ℂ) {n : ℕ} {y : Option (Fin n) → ℂ} (h : y none = 1) : growthRate K y ≤ n := by
  have c : y none ≠ 0 := h ▸ one_ne_zero
  have hyPos : y ≠ 0 := fun e => c (congrFun e _)
  obtain ⟨j, hj⟩ := ((hR _ _ K y y hyPos hyPos).1 none c _).1 le_rfl
  simpa [Nat.lt_succ_iff] using Fintype.card_lt_of_injective_of_notMem j (fun a b e => hj.injective (by simp only [e]))
    (b := none) fun ⟨i, e⟩ => hj.transcendental i (by simpa only [e, div_self c] using isAlgebraic_one)

variable (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b1 : hBOne)
include G b1 in
theorem idealDefinedOver_of_closed_family {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hg : Good g M c 𝒯) (b : ThetaFamilyStructure g r M 𝒯) (main_statement_of_component_inputs : BoundedDiagonalTorsion)
    (D : AsympMonotone g r M 𝔲) {W : Set (CoordinateFamily (g + r))} (h : ∀ T ∈ W, ∃ 𝔥, IsAdmissibleExtension 𝔥 T ∧ lieLocus 𝔥 T ⊆ W) : F.idealDefinedOver D.θ F.AlgNumbers W := by
  obtain ⟨N, hN⟩ := exists_common_monomial_degree D
  refine defined_over_of_dense_algebraic_ratios G.f.hBinaryInput (fun i T a => (h T a).elim fun _ a => (analyticAt_monomial_coords b1 a.1.1 _).continuousAt.continuousWithinAt)
    (fun T a => (h T a).elim fun _ a => D.discriminant_ne_zero_of_adjoint a.1.1) fun T a => ?_
  obtain ⟨𝔥, a, s⟩ := h T a
  refine closure_mono (fun x m => ?_) (main_statement_of_component_inputs g r M c 𝒯 hg 𝔥 T a)
  exact ⟨s m.1, homogeneous_monomial_ratio_mem hN (co_ne_zero b m.1.1) m.2⟩

include G l k b1 in
theorem approx_parallelogram_limit_of_inputs (blockSumEmbedding : isBoundedMeasurable2) (main_statement_of_component_inputs : BoundedDiagonalTorsion) : MonomialCoordinateCompatibility := by
  intro g r M c 𝒯 hg 𝔲 D
  classical
  have b := blockSumEmbedding g r M c 𝒯 hg
  obtain ⟨N, hN⟩ := exists_common_monomial_degree D
  have d0 : F.idealDefinedOver D.θ F.AlgNumbers (siegelBlockMatrices g r) :=
    idealDefinedOver_of_closed_family G b1 hg b main_statement_of_component_inputs D fun T h => ⟨_, ((l.hMatrixInput g r).2.2 T h).1, fun _ a => a.1⟩
  have pu : ∀ T ∈ siegelBlockMatrices g r, ∀ x ∈ lieLocus (modular_uniform_below_budget g 𝔲) T, NonzeroScalarProportional (D.θ T) (D.θ x) := fun T h x a =>
    (D.sep T h x a.1).2 (mem_orbit_hull _ a)
  refine ⟨d0, fun K => ⟨formsOver_comp_subset _ hN K, fun W => ⟨?_, ?_⟩, fun T hT => ?_⟩, fun γ hγ => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    exact ⟨⟨𝒮, s.trans (formsOver_comp_subset _ hN K), rfl⟩, fun T h x a =>
      ⟨a.1, fun f m => (eq_zero_iff_of_proportional (s m) (pu T h.1 x a)).2 (h.2 f m)⟩⟩
  · rintro ⟨⟨𝒮, s, e⟩, st⟩
    refine ⟨{f ∈ F.formsOver D.θ K | ∀ x ∈ W, f x = 0}, fun _ h => h.1, Set.Subset.antisymm
      (fun x h => ⟨(e.le h).1, fun f a => a.2 x h⟩) fun x h => e.ge ⟨h.1, fun f hf => ?_⟩⟩
    obtain ⟨m, P, hP, o, rfl⟩ := s hf
    have ev : ∀ y, eval y P = ∑ β ∈ P.support, P.coeff β * normExponent y β := fun y => eval_eq _ _
    have hHomogeneous : ∀ β ∈ P.support, degree β = m := fun β a => by_contra fun n => mem_support_iff.1 a (hP.coeff_eq_zero n)
    refine (ev _).trans ((Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem (weightCharacter 𝔲)) _).symm.trans
      (Finset.sum_eq_zero fun f hfMem => ?_))
    obtain ⟨δ, n, n0, hj⟩ := D.gen x h.1 (P.support.filter fun β => weightCharacter 𝔲 β = f) fun β a β' a' =>
      isWeightCompatible_of_energy_eq ((hHomogeneous _ (Finset.mem_filter.1 a).1).trans (hHomogeneous _ (Finset.mem_filter.1 a').1).symm)
        ((Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 a').2.symm)
    obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.discriminant_ne_zero_of_adjoint h.1)
    have : Nonempty (Fin D.n) := ⟨i₀⟩
    choose! j hj using hj
    have e1 : ∀ y, eval (D.θ y) (∑ β ∈ P.support with weightCharacter 𝔲 β = f, C (P.coeff β) * ∏ i, X (j β i)) =
        (∑ β ∈ P.support with weightCharacter 𝔲 β = f, P.coeff β * normExponent (co M y) β) * normExponent (co M y) δ := fun y => by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β a => ?_
      rw [mul_assoc, ← monomial_add3, hj β a, monomial_finset_sum, map_mul, eval_C, map_prod]
      simp only [eval_X]; rfl
    refine (mul_eq_zero.1 ((e1 x).symm.trans (h.2 _ ⟨⟨n, _, IsHomogeneous.sum _ _ _ fun β _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ (fun i => X (j β i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _) _,
      over_iff_exists_map.2 ⟨∑ β ∈ P.support with weightCharacter 𝔲 β = f, C ⟨P.coeff β, o β⟩ * ∏ i, X (j β i), by simp⟩, rfl⟩,
      fun y hy => (e1 y).trans (mul_eq_zero_of_left (sum_coeffs_eq_zero_of_character_relation _ _ _ (fun S => ?_) f hfMem) _)⟩))).resolve_right (monomial_ne_zero_iff.2 n0)
    rw [← (e.le (st y hy ((generated_lie_orbit_eq_grid_translates l D.symm (e.le hy).1).ge ⟨_, S.toAdd.2, rfl⟩))).2 _ hf, ev]
    exact Finset.sum_congr rfl fun β _ => by
      rw [monomial_translate_eq_exp_mul l b1 (e.le hy).1 (isSymm_of_mem_span2 D.symm S.toAdd.2), mul_assoc, mul_comm (normExponent _ _)]; rfl
  · have x0 := co_ne_zero b hT
    have t0 := D.discriminant_ne_zero_of_adjoint hT
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 t0
    choose cc hcc using (b.off T hT).2
    obtain ⟨Z, hZSpec⟩ := exists_coordinate_chart_cover D.symm cc
    replace hZSpec := hZSpec T hT hcc
    have up : growthRate K (co M T) ≤ growthRate K (D.θ T) + Module.finrank ℚ 𝔲 := by
      let y : Option _ → ℂ := fun o => o.elim 1 fun i => normExponent (co M T) (Z.β i) / normExponent (co M T) (Z.β' i)
      have := (ratio_rank_le_of_dependence k.hRK (x := y) (fun e => one_ne_zero (congrFun e none)) x0 (is_algebraic_coordinate_ratio D Z hZSpec le_sup_left
        fun i => (div_one (y (some i))).subst (motive := (· ∈ kerFixedField (kerFixedField K (D.θ T)) y)) (ratio_mem_ratioField _ y none (some i)))).trans
          (growth_rate_le_of_none_eq_one k.hRK (kerFixedField K (D.θ T)) rfl)
      have := (k.hRK _ _ K _ _ t0 x0).2.1
      omega
    refine ⟨ratio_rank_le_of_dependence k.hRK x0 t0 fun i j => is_algebraic_of_mem2 (homogeneous_monomial_ratio_mem hN x0 (ratio_mem_ratioField K _) i j), up, fun a =>
      eq_of_forall_le_iff fun n => ((((G.f.binaryTag _ _ _ _ _ D.model).2 d0 K a T hT).2 c₀ hc).2 n).trans
        ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc n).symm, fun s => up.antisymm ?_⟩
    obtain ⟨j, hj⟩ := ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc _).1 le_rfl
    obtain ⟨α, n, hn, hα⟩ := exists_uniform_degree_ratio_rep (Sum.elim Z.β fun i => D.α (j i)) (Sum.elim Z.β' fun _ => D.α c₀) (by
      rintro (i | i)
      exacts [Z.deg i, (D.hom _ _).1])
    have a0 := (hα (co M T) (by rintro (i | i); exacts [(hZSpec.2 i).2, hc])).1
    have hyPos : monomialMap α (co M T) ≠ 0 := fun e => a0 (congrFun e _)
    obtain ⟨S, h1, h2⟩ := exists_complex_dual_basis Z
    rw [add_comm]
    refine (((k.hRK _ _ K _ _ hyPos hyPos).1 none a0 _).2 ⟨fun i => some (finSumFinEquiv.symm i),
      AlgebraicIndependent.comp (x := fun i => monomialMap α (co M T) (some i) / monomialMap α (co M T) none)
        (algebraic_independent_iff_eval_eq_zero.2 fun R o e => eq_zero_of_vanish_nonzero_torus hj o fun t ht => ?_) _ finSumFinEquiv.symm.injective⟩).trans
      (ratio_rank_le_of_dependence k.hRK x0 hyPos fun i j => is_algebraic_of_mem2 (homogeneous_monomial_ratio_mem hn x0 (ratio_mem_ratioField K _) i j))
    choose a ha using fun i => (⟨_, ex_log_div (div_ne_zero (ht i) (div_ne_zero (hZSpec.2 i).1 (hZSpec.2 i).2))⟩ : ∃ a, ex a = _)
    have m := (h1 _).2 ⟨a, rfl⟩
    have hBoundT := monomial_translate_eq_exp_mul (M := M) l b1 hT (isSymm_of_mem_span2 D.symm m)
    have w := (generated_lie_orbit_eq_grid_translates l D.symm hT).ge ⟨_, m, rfl⟩
    obtain ⟨a1, a2⟩ := hα (co M (T + idempotent_combination_mul g (∑ j, a j • S j))) (by
      rintro (i | i) <;> rw [hBoundT]
      exacts [mul_ne_zero (ex_ne_zero _) (hZSpec.2 i).2, mul_ne_zero (ex_ne_zero _) hc])
    rw [← eval_ratio_vanish_transfer (X := siegelBlockMatrices g r) (θ := fun x => monomialMap α (co M x)) ⟨w.1, fun f h => (s w).2 f (formsOver_comp_subset _ hn K h)⟩
      a1 some o e]
    congr 2
    funext i
    refine .symm ((a2 i).trans ?_)
    rcases i with i | i
    · rw [Sum.elim_inl, Sum.elim_inl, hBoundT, hBoundT, h2, add_comm, ex_add, mul_assoc, mul_div_mul_left _ _ (ex_ne_zero _),
        mul_div_assoc, ha]
      exact div_mul_cancel₀ _ (div_ne_zero (hZSpec.2 i).1 (hZSpec.2 i).2)
    · exact ratio_eq_of_proportional (pu T hT _ w) _ _
  · have fwd : ∀ γ, FixesLowVectors γ → ∀ f ∈ D.coordForm, ∃ f' ∈ D.coordForm, ∀ T ∈ siegelBlockMatrices g r, f T = 0 ↔ f' (act2 γ.1 T) = 0 := by
      rintro γ hγ _ ⟨m, P, hP, -, rfl⟩
      obtain ⟨e, e0, h⟩ := b.mono
      obtain ⟨π, ζ, h1, h2, h3⟩ := h γ hγ
      choose ι hι using D.perm (π none)
      refine ⟨_, ⟨_, bind₁ (fun i => C (normExponent ζ (D.α i))⁻¹ * X (ι i)) P, hP.aeval _ fun i => isHomogeneous_C_mul_X _ _,
        fun _ => trivial, rfl⟩, fun T hT => ?_⟩
      obtain ⟨s, -, hs⟩ := h3 T hT
      have s0 : s ≠ 0 := fun z => co_ne_zero b (arithmeticAction_mem_of_terms G l hγ hT) (funext fun i => by
        simpa [z] using hs (i.1, (π i.1).symm i.2))
      have : (fun i => eval (D.θ (act2 γ.1 T)) (C (normExponent ζ (D.α i))⁻¹ * X (ι i))) = s ^ N • D.θ T := funext fun i => by
        rw [map_mul, eval_C, eval_X, inv_mul_eq_iff_eq_mul₀ (monomial_ne_zero_iff.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
        change normExponent _ _ = _ * (_ * normExponent _ _)
        rw [hι, monomial_mapDomain, ← hN i, ← monomial_smul_eq_pow_degree, ← monomial_mul_pointwise]
        congr 1
        funext k
        rw [← h2 k.1]
        exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)
      simp only [eval_bind, this, toFiltration_smul2 hP]
      simp [s0]
    refine ⟨fun T T' h => ⟨h.1, h.2 ▸ arithmeticAction_mem_of_terms G l hγ h.1⟩, fun T h => ⟨_, h, rfl⟩, fun T h =>
      ⟨_, arithmeticAction_mem_of_terms G l (fixes_low_inv l hγ) h, by simpa using (arithmetic_action_inv_apply2 G l (fixes_low_inv l hγ) h).symm⟩, fun f h =>
        (fwd γ hγ f h).imp fun f' a => ⟨a.1, fun T T' h => h.2 ▸ a.2 T h.1⟩, fun f h =>
        (fwd _ (fixes_low_inv l hγ) f h).imp fun f' a => ⟨a.1, fun T T' h => ?_⟩⟩
    rw [h.2, a.2 _ (arithmeticAction_mem_of_terms G l hγ h.1), arithmetic_action_inv_apply2 G l hγ h.1]

end MixedShimura2.C
