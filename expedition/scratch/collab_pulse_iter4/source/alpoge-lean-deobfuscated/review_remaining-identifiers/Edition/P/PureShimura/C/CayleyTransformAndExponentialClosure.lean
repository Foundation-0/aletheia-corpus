/- Reading edition
Studies the Cayley transform (1−A)⁻¹(1+A), proving algebraic identities, functoriality and
continuity, and uses it to show exponentials of doubled matrices lie in closed monoids
containing nearby Cayley images.
-/

import P.PureShimura.W.WeightBlockDecomposition
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.R.RationalIsogenyCongruenceLemmas
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
import P.PureShimura.S.SpecialPointsInProductDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius.AuxiliaryHypothesis
open Matrix Filter Topology PureShimura2.L PureShimura2.MatrixGroup
open NormedSpace (exp)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice)

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸))
include cl
theorem exp_mem_of_hasDerivAt_curve {c : ℝ → 𝔸} {X : 𝔸} (d : HasDerivAt c X 0) (e : c 0 = exp 0) (m : ∀ᶠ t in 𝓝 0, c t ∈ C) : exp X ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  have t := (tendsto_nat_floor_div_atTop.comp tendsto_inv_nhdsGT_zero).smul k
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [(m.and ((e ▸ d.continuousAt.tendsto).eventually h.eventually_right_inverse)).filter_mono nhdsWithin_le_nhds,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul, a.2]
  exact pow_mem a.1 _
theorem exp_two_mem_of_cayley_near_zero {A : 𝔸} (m : ∀ᶠ t : ℝ in 𝓝 0, Ring.inverse (1 - t • A) * (1 + t • A) ∈ C) : exp (A + A) ∈ C := by
  have a := (hasDerivAt_id (0 : ℝ)).smul_const A
  have b := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : 𝔸ˣ)).comp_hasDerivAt_of_eq 0 (a.const_sub 1) (by simp)
  exact exp_mem_of_hasDerivAt_curve cl (by simpa using b.fun_mul (a.const_add 1)) (by simp) m
end

section
variable {n : ℕ} {L : LieLattice2 n} {R S : Type} [CommRing R] [CommRing S] {A : SquareMatrix n R}
def constantFamily2 (A : SquareMatrix n R) : SquareMatrix n R := (1 - A)⁻¹ * (1 + A)
variable (L R) in
def AdSandwichVanishing : Prop := ∀ x u v, ad L R x *ᵥ ad L R (ad L R x *ᵥ u) *ᵥ ad L R x *ᵥ v = 0
theorem ad_map_comp (τ : R →+* S) (v : Vec2 n R) : ad L S (τ ∘ v) = (ad L R v).map τ := by ext; simp [ad, Matrix.sum_apply]
theorem AdSandwichVanishing.down2 (h : AdSandwichVanishing L S) (τ : R →+* S) (i : Function.Injective τ) : AdSandwichVanishing L R := fun x u v => funext fun k => i (by
  have m : ∀ a b : Vec2 n R, ad L S (τ ∘ a) *ᵥ (τ ∘ b) = τ ∘ (ad L R a *ᵥ b) := fun a b => funext fun k => by
    rw [ad_map_comp]; exact (τ.map_mulVec _ _ k).symm
  have := congrFun (h (τ ∘ x) (τ ∘ u) (τ ∘ v)) k
  simp only [m] at this
  exact this.trans (map_zero τ).symm)
theorem one_sub_mul_cayley (u : IsUnit (1 - A).det) : (1 - A) * constantFamily2 A = 1 + A := mul_nonsing_inv_cancel_left _ _ u
theorem one_sub_mul_left_cancel (u : IsUnit (1 - A).det) {B C : SquareMatrix n R} (h : (1 - A) * B = (1 - A) * C) : B = C :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel h
theorem cayley_mul_cayley_neg (u : IsUnit (1 - A).det) (u' : IsUnit (1 - -A).det) : constantFamily2 A * constantFamily2 (-A) = 1 := one_sub_mul_left_cancel u (by
  rw [← mul_assoc, one_sub_mul_cayley u, ← sub_neg_eq_add, one_sub_mul_cayley u', mul_one, sub_eq_add_neg])
theorem cayley_commute (u : IsUnit (1 - A).det) {B : SquareMatrix n R} (h : B * A = A * B) : constantFamily2 A * B = B * constantFamily2 A := one_sub_mul_left_cancel u (by
  rw [← mul_assoc, one_sub_mul_cayley u, ← mul_assoc, show (1 - A) * B = B * (1 - A) by rw [sub_mul, mul_sub, h, one_mul, mul_one],
    mul_assoc, one_sub_mul_cayley u, add_mul, mul_add, h, one_mul, mul_one])
theorem det_one_sub_map (τ : R →+* S) : (1 - A.map τ).det = τ (1 - A).det := by rw [τ.map_det, map_sub, map_one]; rfl
theorem cayley_map (u : IsUnit (1 - A).det) (τ : R →+* S) : (constantFamily2 A).map τ = constantFamily2 (A.map τ) := by
  have u' : IsUnit (1 - A.map τ).det := det_one_sub_map τ ▸ u.map τ
  have := congrArg τ.mapMatrix (one_sub_mul_cayley u)
  rw [map_mul, map_sub, map_add, map_one] at this
  exact one_sub_mul_left_cancel u' (this.trans (one_sub_mul_cayley u').symm)
theorem cayley_ad_preserves_structure (h : AdSandwichVanishing L R) {x : Vec2 n R} (u : IsUnit (1 - ad L R x).det) : PureShimura2.L.harm L (constantFamily2 (ad L R x)) := fun a => by
  have s : ∀ a, ∃ b, a = (1 - ad L R x) *ᵥ b := fun a => ⟨(1 - ad L R x)⁻¹ *ᵥ a, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  have r : constantFamily2 (ad L R x) * (1 - ad L R x) = 1 + ad L R x := (cayley_commute u (by noncomm_ring)).trans (one_sub_mul_cayley u)
  refine one_sub_mul_left_cancel u (ext_iff_mulVec.2 fun b => ?_)
  obtain ⟨a, rfl⟩ := s a
  obtain ⟨b, rfl⟩ := s b
  rw [← mul_assoc, one_sub_mul_cayley u, mulVec_mulVec a, r, ← mul_assoc, mulVec_mulVec b (_ * _ * _), mul_assoc (_ * _), r]
  simp only [← mulVec_mulVec, sub_mulVec, add_mulVec, one_mulVec, ad_add, ad_sub, mulVec_add, mulVec_sub, h x a b]
  rw [base_scale_input x a b]
  abel
end

theorem continuousAt_cayley {n : ℕ} {A : SquareMatrix n ℝ} (u : IsUnit (1 - A).det) : ContinuousAt constantFamily2 A :=
  ((continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt u.unit)).comp (f := fun A => 1 - A) (by fun_prop)).mul (by fun_prop)

open scoped Matrix.Norms.Operator in
theorem exp_two_mem_of_closed_cayley {n : ℕ} {C : Submonoid (SquareMatrix n ℝ)} (cl : IsClosed (C : Set (SquareMatrix n ℝ))) {A : SquareMatrix n ℝ}
    (m : ∀ᶠ t : ℝ in 𝓝 0, constantFamily2 (t • A) ∈ C) : exp (A + A) ∈ C := exp_two_mem_of_cayley_near_zero cl (by simpa only [constantFamily2, nonsing_inv_eq_ringInverse] using m)

theorem exp_ad_mem_closure_of_cayley (gp : SubdataAndModularForms.QuadraticFieldExtensionBound) {D : Datum2} (h : AdSandwichVanishing D.L ℂ) (S : Submonoid (SquareMatrix D.n ℝ)) (hS : ∀ x d, IsUnit (1 - ad D.L ℚ x).det →
    normProduct.IsBoundedIsogeny D D d (constantFamily2 (ad D.L ℚ x)) → (constantFamily2 (ad D.L ℚ x)).map (Rat.castHom ℝ) ∈ S) (v : Vec2 D.n ℝ) :
    exp (ad D.L ℝ v) ∈ closure (S : Set (SquareMatrix D.n ℝ)) := by
  have hr := h.down2 Complex.ofRealHom Complex.ofReal_injective
  have hq := hr.down2 (Rat.castHom ℝ) Rat.cast_injective
  have c : Continuous (ad D.L ℝ) := (adLinear D.L ℝ).continuous_of_finiteDimensional
  have hEventSymm : ∀ {p : Vec2 D.n ℝ → Prop}, (∀ᶠ x in 𝓝 0, p x) → ∀ᶠ x in 𝓝 0, p x ∧ p (-x) := fun e =>
    e.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually e)
  have e1 : ∀ᶠ x in 𝓝 0, IsUnit (1 - ad D.L ℝ x).det :=
    (((continuous_const.sub c).matrix_det.continuousAt (x := 0)).eventually_ne (by simp [ad_zero])).mono fun _ => Ne.isUnit
  have e2 : ∀ᶠ x in 𝓝 0, hasFamilySizeWithAdvice D (constantFamily2 (ad D.L ℝ x)) := by
    have t : Tendsto (fun x => constantFamily2 (ad D.L ℝ x)) (𝓝 0) (𝓝[{g | N.isAutomorphismMatrix D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [ad_zero, constantFamily2, Function.comp_def] using ((continuousAt_cayley e1.self_of_nhds).comp c.continuousAt).tendsto, (hEventSymm e1).mono fun x a =>
        ⟨isUnit_det_of_right_inverse (cayley_mul_cayley_neg a.1 (ad_neg (L := D.L) x ▸ a.2)), cayley_ad_preserves_structure hr a.1⟩⟩
    exact (t.eventually ((gp D).2.2.2.1 _ univ_mem)).mono fun x ⟨w, _, e⟩ => e ▸ ((gp D).2.2.1 _ ((gp D).2.1 w)).1
  have hNearClosure : ∀ᶠ x in 𝓝 0, constantFamily2 (ad D.L ℝ x) ∈ S.topologicalClosure := by
    refine (hEventSymm (e1.and e2)).eventually_nhds.mono fun x a => mem_closure_of_frequently_of_tendsto
      (((mem_closure_iff_frequently.1 (DenseRange.piMap (fun _ => Rat.denseRange_cast (𝕜 := ℝ)) x)).and_eventually a).mono ?_)
      ((continuousAt_cayley a.self_of_nhds.1.1).comp c.continuousAt).tendsto
    rintro _ ⟨⟨q, rfl⟩, b⟩
    have k : ∀ q : Vec2 D.n ℚ, IsUnit (1 - ad D.L ℝ (Rat.castHom ℝ ∘ q)).det ∧ hasFamilySizeWithAdvice D (constantFamily2 (ad D.L ℝ (Rat.castHom ℝ ∘ q))) →
        IsUnit (1 - ad D.L ℚ q).det ∧ D.Hom D (constantFamily2 (ad D.L ℚ q)) := fun q b => by
      rw [ad_map_comp, det_one_sub_map, isUnit_map_iff] at b
      exact ⟨b.1, cayley_ad_preserves_structure hq b.1, (cayley_map b.1 (Rat.castHom ℝ) ▸ b.2.2 :)⟩
    obtain ⟨u, a1⟩ := k q b.1
    obtain ⟨u', a2⟩ := k (-q) (by rw [show Rat.castHom ℝ ∘ (-q) = -(Rat.castHom ℝ ∘ q) from funext fun _ => map_neg _ _]; exact b.2)
    rw [ad_neg] at u' a2
    obtain ⟨d, hd⟩ := PureShimura2.isBoundedMeasurable2.exists_denomIso_of_inverse_homs a1 a2 (mul_eq_one_comm.1 (cayley_mul_cayley_neg u u')) (cayley_mul_cayley_neg u u')
    have := hS q d u hd
    rwa [cayley_map u, ← ad_map_comp] at this
  have := exp_two_mem_of_closed_cayley S.isClosed_topologicalClosure (A := ad D.L ℝ ((2 : ℝ)⁻¹ • v)) (by
    simp only [← ad_smul]
    exact ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ ((2 : ℝ)⁻¹ • v))).eventually hNearClosure)
  rwa [← ad_add, ← two_smul ℝ, smul_inv_smul₀ two_ne_zero] at this

theorem centralizerOrbitVanishing_of_inputs (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) (ch : N.BoundedFrobeniusPrime) (gp : SubdataAndModularForms.QuadraticFieldExtensionBound) (progression2 : Lattice3.BoundedWeightEigenbasis) : CentralizerOrbitVanishing :=
    fun D 𝔱 ρ C M T o m one M0 hInit is => by
  have hBaseMem : D.y₀ ∈ D.X := one.1.1.1
  obtain ⟨x, hx, rat⟩ : ∃ x, o.pr x = D.y₀ ∧ m.CoordinatesIn AlgNumbers x := by
    obtain ⟨a, e, h, -⟩ := is.hVertical
    obtain ⟨s, hs⟩ := h (o.sec D.y₀)
    rw [(o.sc _ hBaseMem).1, show normProduct.translateWitt (D := D) (D' := D) 1 D.y₀ = D.y₀ by simp [normProduct.translateWitt]] at hs
    by_cases z : ∀ i, T.ev (o.sec D.y₀) (m.z i) = 0
    · exact ⟨_, (o.sc _ hBaseMem).1, fun i => z i ▸ zero_mem _⟩
    obtain ⟨i₀, z⟩ := not_forall.1 z
    refine ⟨(Units.mk0 _ z)⁻¹ • o.sec D.y₀, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc _ hBaseMem).1, fun i => ?_⟩
    rw [show T.ev _ (m.z i) = _ * T.ev _ (m.z i) from m.hOneLeZ2 i _ _, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_div, hs i, hs i₀,
      mul_div_mul_left _ _ (left_ne_zero_of_mul (hs i₀ ▸ z)), ← Finset.prod_div_distrib]
    exact prod_mem fun j _ => LinearGroup.SubmoduleModel.theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C M0 hInit (progression2 D _ 𝔱 one.1).1 _ _
  refine ⟨x, hx, rat, fun d f hf h => ?_⟩
  have hPrMem : ∀ x, o.pr x ∈ D.X := fun x => o.im.1.le ⟨x, rfl⟩
  have hOneLeZ2 : ∀ x, T.ev x f = 0 ↔ T.ev (o.sec (o.pr x)) f = 0 := fun x => by
    obtain ⟨s, e⟩ := (o.im.2 _ x).1 (o.sc _ (hPrMem x)).1
    nth_rewrite 1 [e]
    rw [show T.ev (s • _) f = _ * T.ev _ f from hf s _, mul_eq_zero_iff_left (pow_ne_zero d s.ne_zero)]
  have cont : ContinuousOn (fun y => T.ev (o.sec y) f) D.X := by
    obtain ⟨A, a, b⟩ := T.exists_finite_valuation_conditions f
    obtain ⟨N, p, q⟩ := (o.op A).1 a
    obtain ⟨φ, c, e⟩ := ((o.coordForm N d (fun y => T.ev (o.sec y) f) p).2 ⟨1, fun _ => 1, fun _ => f, fun _ => ⟨hf, fun g γ r e => b g (q g γ r e)⟩,
      fun y _ => by simp⟩).1.1
    exact (c.continuousOn.comp ((ch D).1 _ hBaseMem).1 (Set.mapsTo_image _ _)).congr e
  let S := ((Submonoid.centralizer {normProduct.queryKey ρ.ω}).comap o.mat).map ((Rat.castHom ℝ).mapMatrix.toMonoidHom.comp o.mat)
  by_contra hAtZero3
  refine (T.ind {f} ((linearIndepOn_singleton_iff AlgNumbers).2 hAtZero3)).ne_zero rfl (funext fun x' => (hOneLeZ2 x').2 ?_)
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ hBaseMem).2.2.1 _ (hPrMem x')
  have a := exp_ad_mem_closure_of_cayley gp (IsIntegralAutomorph.ad_sandwich_eq_zero ρ.wt) S (fun q d u k => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨d, k⟩
    refine ⟨g, ?_, congrArg (·.map (Rat.castHom ℝ)) hg⟩
    rintro _ rfl
    rw [hg]
    refine (cayley_commute u ?_).symm
    simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.lieCenter.2.1 (Pi.single i 1))
    rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by
      simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl] at this
    exact this) v
  have b : o.pr x' ∈ closure {y ∈ D.X | T.ev (o.sec y) f = 0} := e ▸ map_mem_closure (f := (· *ᵥ D.y₀))
    (continuous_id.matrix_mulVec continuous_const) a (by
      rintro _ ⟨g, k, rfl⟩
      have e : o.pr (g • x) = _ := hx ▸ o.eqv g x
      exact (e ▸ ⟨hPrMem _, (hOneLeZ2 _).1 (h g (k _ rfl).symm)⟩ : normProduct.translateWitt (o.mat g) D.y₀ ∈ {y ∈ D.X | T.ev (o.sec y) f = 0}))
  exact ((cont _ (hPrMem x')).mono fun _ h => h.1).eq_const_of_mem_closure b fun _ h => h.2

end PureShimura2.ModPFrobenius.AuxiliaryHypothesis
