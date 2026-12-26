/- Reading edition
Shows that functions or maps commuting locally with a contracting semisimple element are
constant or linear, and transfers proportionality and consistency of power families under
matrix actions.
-/

import P.SpecialPoints.V.VectorFieldChainRuleAndCorrespondences

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial
open PureShimura2 PureShimura2.Datum2 PureShimura2.scaleFactor5 PureShimura2.scaleFactor5.ChartVectorFieldCalculus Matrix Complex Filter Topology
open Siegel2 (NonzeroScalarProportional)
open EntrywiseAnalyticAt (domainActionMatrix hasFamilySizeWithAdvice)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)

section
variable {D : Datum2} {K : LocalAlgebraicChart D} (H : PointCountHypotheses) {k w r M : ℕ} {θ θ' θ₂ : Vec2 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : Vec2 D.n ℝ → Vec2 D.n ℝ} {J J₂ f f' : ComplexFunction2 D}
  {x y : Vec2 D.n ℝ} {z z' : ℂ × Vec2 D.n ℂ} {ξ : Vec2 D.n ℂ} {d d₂ : HasBoundedDuplicationModel D} {g e : SquareMatrix D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : IntGL D.n}
theorem rigidity_of_contracting (li : AnalyticDilationRigidity) (Λ : SquareMatrix r ℂ) {O : ValuationSubring ℂ} {π : ℂ} (p0 : π ≠ 0) (p1 : O.valuation π < 1)
    (s : ⊤ ≤ Submodule.span ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}) :
    (∀ (f : _ → ℂ) a, AnalyticAt ℂ f 0 → f 0 ≠ 0 → (∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) → ∀ᶠ v in 𝓝 0, f v = f 0) ∧
      ∀ Φ, AnalyticAt ℂ Φ 0 → (∀ᶠ v in 𝓝 0, Φ (Λ *ᵥ v) = Λ *ᵥ Φ v) → ∃ L : Vec2 r ℂ →L[ℂ] Vec2 r ℂ, Φ =ᶠ[𝓝 0] L := by
  obtain ⟨t, t1, t2, hSpan⟩ := exists_linearIndependent ℂ {v | ∃ l, O.valuation l = O.valuation π ∧ Λ *ᵥ v = l • v}
  let b₀ := Module.Basis.mk hSpan (by rwa [Subtype.range_coe, t2])
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin r) ℂ (Vec2 r ℂ), ∀ i, b i ∈ t := ⟨b₀.reindex (b₀.indexEquiv (Pi.basisFun ℂ _)), by simp [b₀]⟩
  choose l l1 routing_lower_bound using fun i => t1 (hb i)
  let T := b.equivFunL
  have e : ∀ v, T.symm (l * v) = Λ *ᵥ T.symm v := fun v => by
    refine (b.equivFun_symm_apply _).trans (.trans ?_ (congrArg _ (b.equivFun_symm_apply v).symm))
    simp [mulVec_sum, mulVec_smul, routing_lower_bound, smul_smul, mul_comm]
  have z : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' _ _ (map_zero _)
  have k := fun (f : _ → ℂ) a (u : AnalyticAt ℂ f 0) (v : ∀ᶠ v in 𝓝 0, f (Λ *ᵥ v) = a * f v) => li r l (f ∘ T.symm) O π a p0 p1 l1
    (u.comp_of_eq (T.symm.analyticAt 0) (map_zero _)) (((T.symm.continuous.tendsto' _ _ (map_zero _)).eventually v).mono fun v m =>
      (congrArg f (e v)).trans m)
  refine ⟨fun f a u n v => (z.eventually ((k f a u v).1 ?_)).mono fun v m => by simpa using m, fun Φ u v => ⟨T.symm.toContinuousLinearMap ∘L
    .pi (fun i => fderiv ℂ ((fun v => T (Φ v) i) ∘ T.symm) 0) ∘L T.toContinuousLinearMap, (z.eventually (eventually_all.2 fun i =>
      (k (fun v => T (Φ v) i) (l i) (analyticAt_pi_iff.1 ((T.analyticAt _).comp u) i) (v.mono fun v m => ?_)).2 (l1 i))).mono fun v m =>
        T.eq_symm_apply.2 (funext fun i => by simpa using m i)⟩⟩
  · simpa [n] using v.self_of_nhds.symm
  · rw [m, ← T.symm_apply_apply (Φ v), ← e, T.apply_symm_apply, T.apply_symm_apply]; rfl
theorem map_mul_map_inv_eq_one (a : hasFamilySizeWithAdvice D g) : g.map ofReal * g⁻¹.map ofReal = 1 := by rw [← genericFiberMap, mul_nonsing_inv g a.1.1]; simp
theorem proportional_of_power_proportional {κ : Type} {j a : ℕ} {u : _ → κ → ℂ} (a0 : 0 < a) (p : HasScaledHomogeneousExpansion D (fun z => σ z = z) j θ (hVertical D a u)) (hx : x ∈ D.X) (hy : y ∈ D.X)
    (n : u x ≠ 0) : NonzeroScalarProportional (σ ∘ θ y) (θ x) → NonzeroScalarProportional (σ ∘ u y) (u x) := fun ⟨s, _, e⟩ => by
  obtain ⟨t, P, t0, p⟩ := p
  refine proportional_of_products_eq (t := t * s ^ j / σ t) a0 n fun I => ((p I).2.2 x hx).trans ?_
  have := (map_prod σ _ _).symm.trans ((congrArg σ ((p I).2.2 y hy)).trans ((map_mul _ _ _).trans
    (congrArg _ (MvPolynomial.map_eval (σ : ℂ →+* ℂ) _ _))))
  rw [show MvPolynomial.map _ (P I) = P I from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p I).2.1 m)] at this
  erw [this, e, ← hom (p I).1, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero σ).2 t0)]
  rfl
theorem consistency_of_power_family {κ : Type} {a : ℕ} {u u' : _ → κ → ℂ} (j : K.IsComponentwiseRelated d k u u') : K.IsComponentwiseRelated d (k * a) (hVertical D a u) (hVertical D a u') := fun I => by
  simpa [hVertical] using jetCorrespondence_homogeneous_eval K d j (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun l _ => MvPolynomial.isHomogeneous_X ℂ (I l))
include H
theorem exists_consistency_pow {κ : Type} {j : ℕ} {u : _ → κ → ℂ} (h : K.IsComponentwiseRelated d k θ θ') (e : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ θ' y = J y • θ (ψ y))
    (p : HasScaledHomogeneousExpansion D (fun z => d.σ z = z) j θ u) : ∃ t : ℂ, t ≠ 0 ∧ K.IsComponentwiseRelated d (k * j) u fun y i => t * J y ^ j * u (ψ y) i := by
  obtain ⟨t, P, t0, p⟩ := p
  refine ⟨d.σ t / t, div_ne_zero ((map_ne_zero _).2 t0) t0, fun i => ((monomialProduct H (ModularDescentOfCorrespondences.jetCorrespondence_congr H.hBlockEnd (ModularDescentOfCorrespondences.jetCorrespondence_smul H.hBlockEnd (jetCorrespondence_homogeneous_eval K d h (p i).1) t)
    (fun x m => ((p i).2.2 x m).symm) fun _ _ => rfl)).2.2 _).2 (e.mono fun y m => ?_)⟩
  rw [show MvPolynomial.map _ (P i) = P i from MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map _ _ m).trans ((p i).2.1 m)]
  simp only [Pi.smul_apply, smul_eq_mul, m.2, (p i).2.2 _ m.1]
  erw [← hom (p i).1]
  field_simp
theorem target_matches (a : d₂.σ = d.σ) (b : d₂.y = d.y) (c : d₂.y' = d.y') (e : d₂.h = d.h) (j : K.J d₂ k f f') : K.J d k f ((d₂.s / d.s) ^ k • f') := by
  obtain ⟨u, u1, hLeMul, hMonodromy, u4, hComparison, hSix⟩ := (H.hBlockEnd D K d).2.2.2.2.2.1 _ (div_ne_zero d₂.ok.2.2.2.1 d.ok.2.2.2.1)
  rw [mul_div_cancel₀ _ d.ok.2.2.2.1] at hComparison
  obtain rfl : d₂ = u := by cases d₂; cases u; simp_all
  exact (hSix _ _ _).1 j
theorem scalar_consistency_of_power {a : ℕ} {t : ℂ} (a0 : 0 < a) (t0 : t ≠ 0) (j : K.IsComponentwiseRelated d k θ θ') (u : K.IsComponentwiseRelated d (k * a) (hVertical D a θ) fun y I => t * hVertical D a θ y I)
    (h : ∀ i, isChartAnalyticAt D (θ · i) d.y') (n : θ d.y' ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧ K.IsComponentwiseRelated d k θ fun y => s • θ y := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have c := fun f o => ((H.it D f).2.1 _ d.ok.2.1 o).1.tendsto
  have v := ((eventually_all.2 fun I => ((monomialProduct H (consistency_of_power_family j I)).2.2 _).1 (u I)).and ((c _ (h i)).eventually_ne n)).mono fun y m =>
    And.intro m (show (θ' y i / θ y i) ^ a = t by simpa [hVertical, div_pow, div_eq_iff (pow_ne_zero a m.2)] using m.1 fun _ => i)
  have z : ∀ {y}, (θ' y i / θ y i) ^ a = t → θ' y i / θ y i ≠ 0 := fun e o => t0 (by rw [← e, o, zero_pow a0.ne'])
  refine ⟨_, z (v.self_of_nhdsWithin d.ok.2.1).2, fun l => ((monomialProduct H (j l)).2.2 _).2 ((v.and (eventually_eq_of_pow_eq a0 ((c _ (monomialProduct H (j i)).2.1).div (c _ (h i)) n)
    (v.mono fun _ m => m.2))).mono fun y m => ?_)⟩
  obtain ⟨s, -, e⟩ := proportional_of_products_eq a0 (fun o => z m.1.2 (by rw [o]; simp)) m.1.1.1
  simp only [← m.2, Pi.div_apply, e, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ m.1.1.2]
theorem matrix_action_holomorphic (d : HasBoundedDuplicationModel D) (K : LocalAlgebraicChart D) (a : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) (h : isChartAnalyticAt D f (g *ᵥ y)) : isChartAnalyticAt D (certificateBoxes D g k f) y :=
  let ⟨_, _, e, _, _, j⟩ := exists_translation_datum (K := K) H d a hy; e ▸ (monomialProduct H (j k f h)).1
theorem paddedTensor.modularAction (l : paddedTensor K k θ θ' ψ J x) (d : HasBoundedDuplicationModel D) (a : hasFamilySizeWithAdvice D g) : ∃ J', paddedTensor K k (fun y i => certificateBoxes D g k (θ · i) y) θ' (g⁻¹ *ᵥ ψ ·) J' x ∧
    ∀ᶠ y in 𝓝[D.X] x, ∀ w f, slashAction w ψ J f y = slashAction w (g⁻¹ *ᵥ ψ ·) J' (certificateBoxes D g w f) y := by
  have b := ((H.cn D).2.1 g a).1
  have m := b.2 _ l.mem_hom_iff_intertwines
  have e : ∀ᶠ y in 𝓝[D.X] x, ∀ w f, slashAction w ψ J f y = slashAction w (g⁻¹ *ᵥ ψ ·) (slashAction 1 ψ J (certificateBoxes D g⁻¹ 1 1)) (certificateBoxes D g w f) y := l.e.mono fun y u w f => by
    rw [slashAction, ← scaleFactor5.K.slash_one_apply H.cn (k := w) (f := f) u.1, ← mul_nonsing_inv g a.1.1, ← scaleFactor5.K.slash_slash_eq_slash_mul H.cn g b u.1]
    simp only [slashAction, certificateBoxes, Pi.one_apply]
    ring
  refine ⟨_, ⟨l.m, l.holomorphic (matrix_action_holomorphic H d K b l.mem_hom_iff_intertwines ⟨1, analyticAt_const, .of_forall fun _ => rfl⟩), fun i => ?_, (l.e.and e).mono fun y u =>
    ⟨b.2 _ u.1.1, funext fun i => (congrFun u.1.2 i).trans (u.2 k (θ · i))⟩, mul_ne_zero (pow_ne_zero _ l.n)
      (one_div_ne_zero (pow_ne_zero _ (scaleFactor5.K.spliceComm H.cn b l.mem_hom_iff_intertwines).1))⟩, e⟩
  convert l.holomorphic (w := 0) (matrix_action_holomorphic (k := 0) (f := (K.cd · i)) H d K b l.mem_hom_iff_intertwines ((chartAnalytic_iff_analyticAt K m).2 ((analyticAt_pi_iff.1 analyticAt_id i).congr
    (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ m).1) fun v o => (congrFun (K.bij.1 v o).2 i).symm)))) using 2
  simp [slashAction, certificateBoxes]
theorem exists_linearizing_data (K : LocalAlgebraicChart D) {α} (hx : x ∈ D.X) (n : FormAlgebra D x α) : ∃ g β, hasFamilySizeWithAdvice D g ∧ hasFamilySizeWithAdvice D β ∧ g *ᵥ D.y₀ = x ∧ β *ᵥ D.y₀ = D.y₀ ∧ realMatrix α * g = g * β ∧
    (∀ u a, isChartAnalyticAt D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀) ∧
    ∀ φ : _ → Vec2 D.n ℝ, (∀ i, isChartAnalyticAt D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : Vec2 K.N ℂ →L[ℂ] Vec2 K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y) := by
  obtain ⟨v, -, e, -⟩ := ((H.gp D).2.2.2.2 _ base_point_mem_domain).2.2.1 x hx
  obtain ⟨g, a, rfl⟩ : ∃ g, hasFamilySizeWithAdvice D g ∧ x = g *ᵥ D.y₀ := ⟨_, L.exp_ad_preserves_domain D v, e⟩
  obtain ⟨q, -, f, O, π, p0, p1, s⟩ := n
  have m : ∀ {g h}, hasFamilySizeWithAdvice D g → hasFamilySizeWithAdvice D h → hasFamilySizeWithAdvice D (g * h) := fun u v =>
    ⟨⟨by rw [det_mul]; exact u.1.1.mul v.1.1, L.harm.mul u.1.2 v.1.2⟩, fun y o => by rw [← mulVec_mulVec]; exact u.2 _ (v.2 y o)⟩
  have b := m ((H.cn D).2.1 g a).1 (m (scaleFactor5.K.isGood_realMatrix_of_rational q.1) a)
  have hFix : (g⁻¹ * (realMatrix α * g)) *ᵥ D.y₀ = D.y₀ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, show realMatrix α *ᵥ _ = _ from f, mulVec_mulVec, nonsing_inv_mul g a.1.1, one_mulVec]
  have hMulCancel : g⁻¹ * (realMatrix α * g) * g⁻¹ = g⁻¹ * realMatrix α := by rw [← mul_assoc, mul_nonsing_inv_cancel_right _ _ a.1.1]
  refine ⟨g, _, a, b, rfl, hFix, (mul_nonsing_inv_cancel_left _ _ a.1.1).symm, ?_⟩
  generalize g⁻¹ * (realMatrix α * g) = β at *
  have hEq := (L.complexify_mulVec2 β _).symm.trans (congrArg permutationTags hFix)
  have c : ∀ y ∈ D.X, K.cd (β *ᵥ y) = (K.A * β.map ofReal * K.B) *ᵥ K.cd y := fun y o => by
    rw [← unitA_B_mulVec K (K.cd _), (K.bij.2 _ (b.2 y o)).2.2, ModPFrobenius.CayleyParametrization.coordinate_equivariance (isAutomorphism_map_ofReal b.1).2 (map_mul_map_inv_eq_one b) hEq (L.complexify_mulVec2 β y).symm, ← mulVec_mulVec,
      ← mulVec_mulVec, (K.bij.2 y o).2.2]; rfl
  have z : K.cd D.y₀ = 0 := K.op.2.2.2.1 (((K.bij.2 _ base_point_mem_domain).2.2.trans coeff_monomial_sum_of_not_mem).trans (mulVec_zero _).symm)
  have z' : K.pt 0 = D.y₀ := z ▸ (K.bij.2 _ base_point_mem_domain).2.1
  have o : ∀ᶠ v in 𝓝 0, K.cd (K.pt v) = v ∧ K.pt ((K.A * β.map ofReal * K.B) *ᵥ v) = β *ᵥ K.pt v :=
    mem_of_superset (K.op.1.mem_nhds (z ▸ (K.bij.2 _ base_point_mem_domain).1)) fun v o => let ⟨p, q⟩ := K.bij.1 v o
      ⟨q, (congrArg K.pt ((c _ p).trans (congrArg _ q)).symm).trans (K.bij.2 _ (b.2 _ p)).2.1⟩
  obtain ⟨l1, routing_lower_bound⟩ := rigidity_of_contracting H.li (K.A * β.map ofReal * K.B) p0 p1 fun w _ => by
    have := (s.trans (iSup₂_le fun l u v o => (Submodule.mem_comap (f := (K.A * g⁻¹.map ofReal).mulVecLin)).2 (Submodule.subset_span
      (s := {v | ∃ l, O.valuation l = O.valuation π ∧ (K.A * β.map ofReal * K.B) *ᵥ v = l • v}) ⟨l, u, by
        rw [mulVecLin_apply, ← mulVec_smul, ← show ratMatrixToComplex D α *ᵥ v = _ from Module.End.mem_eigenspace_iff.1 o, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc _ K.B, ← Matrix.mul_assoc K.B, K.exists_fourth_roots.2, Matrix.mul_assoc, ← mul_assoc, (ModPFrobenius.CayleyParametrization.equivariant_conj_projectors (isAutomorphism_map_ofReal b.1).2 hEq).1, ← K.exists_fourth_roots.2,
          mul_assoc, ← genericFiberMap, hMulCancel, genericFiberMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, K.exists_fourth_roots.1, Matrix.one_mul, ratMatrixToComplex]⟩)))
      ⟨g.map ofReal *ᵥ K.B *ᵥ w, rfl⟩
    rwa [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec _ (D.pm _), ← (ModPFrobenius.CayleyParametrization.equivariant_conj_projectors (isAutomorphism_map_ofReal a.1).2 (L.complexify_mulVec2 g _).symm).1,
      ← mulVec_mulVec _ _ (D.pm _), proj_basepoint_B_mulVec, mulVec_mulVec, Matrix.mul_assoc _ _ (g.map ofReal), mul_eq_one_comm.1 (map_mul_map_inv_eq_one a), Matrix.mul_one, mulVec_mulVec, K.exists_fourth_roots.1,
      one_mulVec] at this
  simp only [Ab.eventually_nhdsWithin_iff_chart K.toThetaCoordinateChange base_point_mem_domain, chartAnalytic_iff_analyticAt K base_point_mem_domain, z]
  refine ⟨fun u t p n q => z' ▸ l1 _ t p (z'.symm ▸ n :) ((q.and o).mono fun v m => (congrArg u m.2.2).trans m.1), fun φ p q =>
    (routing_lower_bound _ (analyticAt_pi_iff.2 p) ((q.and o).mono fun v m => ?_)).imp fun L u => (u.and o).mono fun v m => m.2.1.symm ▸ m.1⟩
  rw [m.2.2, m.1.2, c _ m.1.1]
theorem rigidity_from_chart_input (c2 : LocalChartsExist) : LocalConstancyOfEigenfunction := fun D α u a c hc n h n0 e => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨g, β, p, q, rfl, -, s, l, -⟩ := exists_linearizing_data H K hc n
  have b := ((H.cn D).2.1 g p).1
  have i : ∀ v, g *ᵥ g⁻¹ *ᵥ v = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv g p.1.1, one_mulVec]
  have t := tendsto_matrix_action_within b hc
  rw [mulVec_mulVec, nonsing_inv_mul g p.1.1, one_mulVec] at t
  simpa [certificateBoxes, i] using t.eventually (l (certificateBoxes D g 0 u) a (matrix_action_holomorphic H ⟨.refl ℂ, _, _, 1, 1, hc, hc, ⟨by simp, by simp⟩, one_ne_zero, by
    simpa using FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.antiholoProj_idempotent (EntrywiseAnalyticAt.P.point2 hc)⟩ K p base_point_mem_domain h) (by simpa [certificateBoxes] using n0) (((tendsto_matrix_action_within p base_point_mem_domain).eventually e).mono fun y m => by
      simpa [certificateBoxes, ← s] using (congrArg u (mulVec_mulVec y (realMatrix α) g)).symm.trans m))
end

end PureShimuraBounds2.ThetaCoordinateBounds.CoordPolynomial
