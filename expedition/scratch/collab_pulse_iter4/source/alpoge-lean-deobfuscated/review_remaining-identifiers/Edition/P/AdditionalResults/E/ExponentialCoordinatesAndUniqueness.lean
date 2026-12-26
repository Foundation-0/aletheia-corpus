/- Reading edition
Uses local étale coordinates and derivative transformations to establish exponential
kernel lattice properties, existence across complex embeddings, and uniqueness of additive
maps from their derivatives.
-/

import P.AdditionalResults.A.AnalyticChartsForAbelianVarieties
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace Hypotheses.ComplexUniformization

open AbelianVarietyArithmetic Filter Topology CategoryTheory AlgebraicGeometry TorsionInertia ComplexPoints MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : ComplexSubfield} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {A : AbelianVariety3 F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure IsHolomorphicAtIdentity (u : E → CoordinateFamily A σ) : Prop where
  zero : u 0 = 0
  holomorphic : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).schemeHom ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).schemeHom ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z => ev (u z).schemeHom V s) 0

theorem holomorphic_at_identity_of_exp {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I → ℂ) →+ CoordinateFamily A σ}
    (h : IsNormalizedExponential t u) : IsHolomorphicAtIdentity u :=
  ⟨u.map_zero, fun W s hs => have := (h.holomorphic W s).1.mem_nhds hs
    ⟨this, (h.holomorphic W s).2.differentiableAt this⟩⟩

theorem IsHolomorphicAtIdentity.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E → CoordinateFamily A σ}
    (h : IsHolomorphicAtIdentity u) (L : E' →L[ℂ] E) : IsHolomorphicAtIdentity fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.holomorphic W s hs).1,
      DifferentiableAt.comp (g := fun z => ev (u z).schemeHom W s) 0 (L.map_zero ▸ (h.holomorphic W s hs).2)
        L.differentiableAt⟩⟩

namespace EtaleIdentityChart

variable (C : EtaleIdentityChart A n)

noncomputable def t (l : Fin n) : C.S := algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def s (l : Fin n) : Γ(A.X.left, C.U) := (C.sec (C.t l)).choose

theorem eval_coordinate_section {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    ev (specMapOfRingHom w ≫ hasCompatibleGaloisLift C.θ) C.U (C.s l) = w (C.t l) :=
  ((top_le_preimage_and_ev_spec_map C.le w).2 _).trans (congrArg w (C.sec (C.t l)).choose_spec)

theorem one_eq_translate_comp {R : Type} [CommRing R] [Algebra F R] :
    (1 : affineSpecOver F R ⟶ A.X) = translateWitt ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [specOverMap_comp, Category.assoc, ← C.one, MonObj.comp_one]

theorem zero_point_eq_chart_origin (σ : F →+* ℂ) : (0 : CoordinateFamily A σ).schemeHom = specMapOfRingHom (σ.comp C.o.toRingHom) ≫ hasCompatibleGaloisLift C.θ :=
  letI := σ.toAlgebra
  congrArg hasCompatibleGaloisLift C.one_eq_translate_comp

theorem zero_mem_iff_chart_origin_mem : ⊤ ≤ (0 : CoordinateFamily A σ).schemeHom ⁻¹ᵁ V ↔ ⊤ ≤ (specMapOfRingHom C.o.toRingHom ≫ hasCompatibleGaloisLift C.θ) ⁻¹ᵁ V := by
  rw [C.zero_point_eq_chart_origin]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := exists_local_fraction_for_section _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [specMap_comp3, Category.assoc] using (top_le_preimage_and_ev_spec_map h σ).1

theorem exists_differentiable_chart_lift {u : E → CoordinateFamily A σ} (h : IsHolomorphicAtIdentity u) : ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0, (u x).schemeHom = specMapOfRingHom (Z x) ≫ hasCompatibleGaloisLift C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).schemeHom ⁻¹ᵁ C.U → (u x).schemeHom = specMapOfRingHom w ≫ hasCompatibleGaloisLift C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).schemeHom ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ := exists_factorization_of_range_subset (hasCompatibleGaloisLift C.θ) (u x).schemeHom (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := exists_algHom_of_factorization C.θ (P := (u x).hom) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).schemeHom ⁻¹ᵁ C.U := h.zero ▸ C.zero_point_eq_chart_origin σ ▸ (top_le_preimage_and_ev_spec_map C.le _).1
  have h3 := (h.holomorphic _ 0 h0).1.mono h2
  refine ⟨Z, ringHom_eq_of_chart_comp_eq (hasCompatibleGaloisLift C.θ) ((h2 0 h0).symm.trans (h.zero ▸ C.zero_point_eq_chart_origin σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.holomorphic _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (top_le_preimage_and_ev_spec_map C.le _).2])

theorem exists_matrix_derivative_relation {I : Type} [Fintype I] (h0 : ⊤ ≤ (specMapOfRingHom C.o.toRingHom ≫ hasCompatibleGaloisLift C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → CoordinateFamily A σ), IsHolomorphicAtIdentity u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => ev (u z).schemeHom C.U (C.s l)) L 0 ∧
        HasFDerivAt (fun z i => ev (u z).schemeHom V (t i)) M 0 ∧ ∀ v, M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => exists_section_deriv_coefficients (fun a => derivation_span_of_standard_etale (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, hzMem14, hMulVec8, hLiftEq28⟩ := C.exists_differentiable_chart_lift h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((hMulVec8 (C.t l)).hasFDerivAt).congr_of_eventuallyEq
    (hLiftEq28.mono fun x hx => by simp only [hx, eval_coordinate_section]), hasFDerivAt_pi.2 fun i =>
    ((eventually_mem_and_eval_diff_at_zero _ hMulVec8 (by simpa only [z0, specMap_comp3, Category.assoc] using (top_le_preimage_and_ev_spec_map h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (hLiftEq28.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 hzMem14 hMulVec8, mulVec, dotProduct, EtaleIdentityChart.t]

theorem exists_universal_exponential (σ : F →+* ℂ) : ∃ u : (Fin n → ℂ) →+ CoordinateFamily A σ, IsNormalizedExponential C.s u ∧ DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ CoordinateFamily A σ)
      (L : E →L[ℂ] Fin n → ℂ), IsHolomorphicAtIdentity w → HasFDerivAt (fun z l => ev (w z).schemeHom C.U (C.s l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, hoEq⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = translateWitt o ≫ C.θ := hoEq ▸ C.one_eq_translate_comp
  obtain ⟨e₀, a1, a2, a3⟩ := exists_analytic_etale_chart (n := n) o
  have hE0Zero : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have hSymmZero : e₀.symm 0 = o := by rw [← hE0Zero, e₀.left_inv a1]
  obtain ⟨e, e1, e2, hChart⟩ : ∃ e : OpenPartialHomeomorph (affineSpecOver F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (translateWitt w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = translateWitt (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (openEmbedding_affine_chart C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (openEmbedding_affine_chart C.θ), fun _ => rfl⟩
  have hGeneral : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : affineSpecOver F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      translateWitt (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (translateWitt (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ := exists_local_chart_transition C.θ h (congrArg hasCompatibleGaloisLift (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hZ (g (C.t l))).div ((hZ f).pow (k (C.t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.t l)))).congr ?_
    filter_upwards [(hZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsChart2 e := ⟨e1, by rw [ho, e2, hE0Zero], by
    simp only [hChart, mul_affine_points]
    refine hGeneral _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← mul_affine_points, Prod.fst_zero, Prod.snd_zero, hSymmZero, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := compact_space_of_proper (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := ComplexPoints.reduction_main A
  obtain ⟨u, u1, hLeMul, hMonodromy, ⟨k, hAdjoint, hRemaining2, hControl12⟩, u4⟩ := exists_exponential_of_compact_group hc hd
  have hDiffAt : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [hRemaining2]; exact (a3 a).differentiableAt)
      hControl12.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ hasCompatibleGaloisLift (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ hasCompatibleGaloisLift (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (hasCompatibleGaloisLift (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := exists_affine_chart_at_point (u z).toMul
    have hEventuallyEq : ∀ᶠ x in 𝓝 0, hasCompatibleGaloisLift (u (z + x)).toMul = specMapOfRingHom (productMap w (e₀.symm (k x))).toRingHom ≫
        hasCompatibleGaloisLift ((translateWitt includeLeft ≫ κ) * (translateWitt includeRight ≫ C.θ)) := hAdjoint.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, hChart, mul_affine_points]; rfl
    obtain ⟨hEventMem, hEvalDiff⟩ := eventually_mem_and_eval_diff_at_zero (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (hDiffAt b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← hEventuallyEq.self_of_nhds, add_zero]; exact hz) s
    have hTendsto : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(hTendsto.eventually (hEventuallyEq.and hEventMem)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ hEvalDiff)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((hTendsto.eventually hEventuallyEq).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, hLeMul, hMonodromy,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : CoordinateFamily A σ => ⊤ ≤ P.schemeHom ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.zero_point_eq_chart_origin σ ▸ (top_le_preimage_and_ev_spec_map C.le _).1)
  · refine (hControl12.add_const fun l => o (C.t l)).congr_of_eventuallyEq ?_
    filter_upwards [hAdjoint, (hRemaining2 ▸ hControl12.continuousAt.tendsto :).eventually
      (hE0Zero ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [hChart] at h1
    refine (congrArg (fun P => ev (hasCompatibleGaloisLift P) C.U (C.s l)) h1).trans ((C.eval_coordinate_section _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, hzMem14, hMulVec8, hLiftEq28⟩ := C.exists_differentiable_chart_lift hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, hzMem14 x⟩
    have hHomEq : ∀ᶠ x in 𝓝 0, (w x).hom = translateWitt (Z' x) ≫ C.θ :=
      hLiftEq28.mono fun x hx => Over.OverMorphism.ext hx
    have hZ0Eq : Z' 0 = o := hoEq ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (hHomEq.mono fun x hx => hx.symm) ?_
      rw [ho, ← hZ0Eq]
      exact ((continuous_affine_point_map C.θ).tendsto _).comp (tendsto_iff_forall_eval.2 fun a => (hMulVec8 a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.t l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [hLiftEq28, hHomEq] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, eval_coordinate_section]
      rfl

end EtaleIdentityChart

theorem det_unit_and_eq_inv_mul_vec {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem reduction_main {t : Fin (dim A) → Γ(A.X.left, V)} {u : (Fin (dim A) → ℂ) →+ CoordinateFamily A σ}
    (h : IsNormalizedExponential t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (dim A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (dim A) → ℂ) →+ CoordinateFamily A τ, IsNormalizedExponential t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ CoordinateFamily A σ)
      (M : E →L[ℂ] Fin (dim A) → ℂ), IsHolomorphicAtIdentity w → HasFDerivAt (fun z i => ev (w z).schemeHom V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := nonempty_etale_chart_of_dim A
  have h0 := C.zero_mem_iff_chart_origin_mem.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.exists_matrix_derivative_relation h0 t
  obtain ⟨L, M, l1, hLBound, hMSpec⟩ := hc σ _ u (holomorphic_at_identity_of_exp h)
  obtain rfl := h.deriv.unique hLBound
  obtain ⟨c1, c2⟩ := det_unit_and_eq_inv_mul_vec hMSpec
  obtain ⟨u₀, -, hRemaining2, hControl12, hu0Spec⟩ := C.exists_universal_exponential σ
  have e := hu0Spec _ u L (holomorphic_at_identity_of_exp h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((hMSpec _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (hMSpec _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (hControl12.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (hMSpec v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.exists_universal_exponential τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, hMem116, hComp31⟩ := hc τ _ _ ((holomorphic_at_identity_of_exp v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l => ev (v z).schemeHom C.U (C.s l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.holomorphic W s).1.preimage N.continuous,
        (v1.holomorphic W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.zero_mem_iff_chart_origin_mem.2 h0, hMem116.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)⟩
    rw [hComp31, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, hMem116, hComp31⟩ := hc σ _ w hw
    rw [hu0Spec E w L' hw m1, e, hM.unique hMem116, c2, hComp31, (inv σ _).1]

end Hypotheses.ComplexUniformization
