import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# A syndetic set plus a set carrying Hartman uniformly distributed averages is thick

This replaces the appeal to Griesmer's sumset theorem in the completeness criterion.
The proof uses a correspondence principle and the spectral measure of a unitary operator.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate CompactlySupported

namespace Erdos349

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral measure of a vector for a normal operator. -/
lemma exists_spectral_measure (U : H →L[ℂ] H) (hU : IsStarNormal U) (v : H) :
    ∃ σ : Measure (spectrum ℂ U), IsFiniteMeasure σ ∧
      ∀ g : C(spectrum ℂ U, ℂ), ‖cfcHom (R := ℂ) hU g v‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂σ := by
  set Φ := cfcHom (R := ℂ) hU with hΦ
  have key : ∀ g : C(spectrum ℂ U, ℂ), ‖Φ g v‖ ^ 2 = (⟪v, Φ (star g * g) v⟫_ℂ).re := by
    intro g
    rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
      mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  let ι : C_c(spectrum ℂ U, ℝ) → C(spectrum ℂ U, ℂ) := fun f =>
    ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  let Λ₀ : C_c(spectrum ℂ U, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (⟪v, Φ (ι f) v⟫_ℂ).re
      map_add' := fun f g => by
        have : ι (f + g) = ι f + ι g := by
          ext z; simp [ι]
        rw [this, map_add, add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun c f => by
        have : ι (c • f) = (c : ℂ) • ι f := by
          ext z; simp [ι]
        rw [this, map_smul, smul_apply, inner_smul_right]
        simp [Complex.mul_re] }
  have hpos : ∀ f, 0 ≤ f → 0 ≤ Λ₀ f := by
    intro f hf
    let k : C(spectrum ℂ U, ℂ) :=
      ⟨fun z => (Real.sqrt (f z) : ℂ),
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp f.continuous)⟩
    have hk : ι f = star k * k := by
      ext z
      have h0 : 0 ≤ f z := hf z
      simp [ι, k, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
    change 0 ≤ (⟪v, Φ (ι f) v⟫_ℂ).re
    rw [hk, ← key]
    positivity
  let Λ : C_c(spectrum ℂ U, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ hpos
  refine ⟨RealRMK.rieszMeasure Λ, ?_, fun g => ?_⟩
  · unfold RealRMK.rieszMeasure
    infer_instance
  let f : C_c(spectrum ℂ U, ℝ) :=
    ⟨⟨fun z => ‖g z‖ ^ 2, by fun_prop⟩, HasCompactSupport.of_compactSpace _⟩
  have hf : ι f = star g * g := by
    ext z
    change ((‖g z‖ ^ 2 : ℝ) : ℂ) = conj (g z) * g z
    rw [Complex.conj_mul']
    push_cast
    ring
  calc ‖Φ g v‖ ^ 2 = Λ f := by
        rw [key, ← hf]
        rfl
    _ = ∫ z, ‖g z‖ ^ 2 ∂(RealRMK.rieszMeasure Λ) := (RealRMK.integral_rieszMeasure Λ f).symm

end Spectral

section Ergodic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S T : Ω → Ω}

/-- If `E` carries Hartman uniformly distributed averages of translates of the indicator of
`B`, then there is an almost invariant set of positive measure inside `E`. -/
lemma exists_invariant_subset {ι : Type*} (hS : MeasurePreserving S μ μ)
    (hT : MeasurePreserving T μ μ) (hST : ∀ x, S (T x) = x) (hTS : ∀ x, T (S x) = x)
    {B E : Set Ω} (hB : MeasurableSet B) (hBpos : 0 < μ B) (hE : MeasurableSet E)
    (I : ℕ → Finset ι) (y : ℕ → ι → ℕ) (hI : ∀ r, (I r).Nonempty)
    (hy : ∀ r, ∀ w ∈ I r, ∀ x, S^[y r w] x ∈ B → x ∈ E)
    (hart : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 →
      Tendsto (fun r => ((I r).card : ℂ)⁻¹ * ∑ w ∈ I r, z ^ (y r w)) atTop (𝓝 0)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 0 < μ G ∧ G ≤ᵐ[μ] E ∧ T ⁻¹' G =ᵐ[μ] G := by
  classical
  let U₀ : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ S hS
  let V₀ : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ T hT
  have coeU : ∀ g : Lp ℂ 2 μ, (U₀ g : Ω → ℂ) =ᵐ[μ] g ∘ S := fun g =>
    Lp.coeFn_compMeasurePreserving g hS
  have coeV : ∀ g : Lp ℂ 2 μ, (V₀ g : Ω → ℂ) =ᵐ[μ] g ∘ T := fun g =>
    Lp.coeFn_compMeasurePreserving g hT
  have hUV : ∀ g, U₀ (V₀ g) = g := by
    intro g
    apply Lp.ext
    refine (coeU _).trans ?_
    refine (hS.quasiMeasurePreserving.ae_eq_comp (coeV g)).trans ?_
    exact Eventually.of_forall fun x => by simp [hTS]
  set U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := U₀.toContinuousLinearMap with hUdef
  have hUapp : ∀ g, U g = U₀ g := fun g => rfl
  have hUnit : U ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
    have h1 : star U * U = 1 := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self U).1 (fun g => U₀.norm_map g)
    refine ⟨h1, ?_⟩
    have h2 : U * V₀.toContinuousLinearMap = 1 := by
      ext1 g
      exact hUV g
    have h3 : star U = V₀.toContinuousLinearMap := by
      calc star U = star U * (U * V₀.toContinuousLinearMap) := by rw [h2, mul_one]
        _ = V₀.toContinuousLinearMap := by rw [← mul_assoc, h1, one_mul]
    rw [h3, h2]
  have hN : IsStarNormal U := isStarNormal_of_mem_unitary hUnit
  have hsp : ∀ z : spectrum ℂ U, ‖(z : ℂ)‖ = 1 := fun z => by
    have := spectrum.subset_circle_of_unitary hUnit z.2
    simpa using this
  set f : Lp ℂ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ) with hf
  obtain ⟨σ, hσ, hnorm⟩ := exists_spectral_measure U hN f
  set Φ := cfcHom (R := ℂ) hN with hΦ
  let Z : C(spectrum ℂ U, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩
  have hZ : Φ Z = U := cfcHom_id (R := ℂ) hN
  let p : ℕ → C(spectrum ℂ U, ℂ) := fun r =>
    ((I r).card : ℂ)⁻¹ • ∑ w ∈ I r, Z ^ (y r w)
  have hp : ∀ r z, p r z = ((I r).card : ℂ)⁻¹ * ∑ w ∈ I r, (z : ℂ) ^ (y r w) := by
    intro r z
    simp [p, Z]
  have hcard : ∀ r, ((I r).card : ℂ) ≠ 0 := fun r => by
    exact_mod_cast (hI r).card_pos.ne'
  have hpbound : ∀ r z, ‖p r z‖ ≤ 1 := by
    intro r z
    have hpos : (0 : ℝ) < (I r).card := by exact_mod_cast (hI r).card_pos
    have hs : ‖∑ w ∈ I r, (z : ℂ) ^ (y r w)‖ ≤ (I r).card := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_pow, hsp z]
    rw [hp, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hpos]
    simpa using hs
  have hplim : ∀ z : spectrum ℂ U, Tendsto (fun r => p r z) atTop
      (𝓝 (if (z : ℂ) = 1 then 1 else 0)) := by
    intro z
    split_ifs with h
    · have : (fun r => p r z) = fun _ => 1 := by
        funext r
        rw [hp, h]
        simp [hcard r]
      rw [this]
      exact tendsto_const_nhds
    · simp_rw [hp]
      exact hart _ (hsp z) h
  have dct : ∀ (g : ℕ → C(spectrum ℂ U, ℂ)) (C : ℝ), (∀ n z, ‖g n z‖ ≤ C) →
      (∀ z, Tendsto (fun n => g n z) atTop (𝓝 0)) →
      Tendsto (fun n => ‖Φ (g n) f‖) atTop (𝓝 0) := by
    intro g C hC hg
    have h1 : Tendsto (fun n => ∫ z, ‖g n z‖ ^ 2 ∂σ) atTop (𝓝 (∫ _, (0 : ℝ) ∂σ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => C ^ 2)
        (fun n => (by fun_prop : Continuous fun z => ‖g n z‖ ^ 2).aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall fun z => ?_)
        (Eventually.of_forall fun z => ?_)
      · rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC n z) 2
      · simpa using (hg z).norm.pow 2
    have h2 : Tendsto (fun n => ‖Φ (g n) f‖ ^ 2) atTop (𝓝 0) := by
      simp only [hnorm]; simpa using h1
    have h3 := h2.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h3
  set A : ℕ → Lp ℂ 2 μ := fun r => Φ (p r) f with hA
  have hCauchy : CauchySeq A := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    by_contra hcon
    push Not at hcon
    choose m hm n hn hmn using hcon
    have h := dct (fun N => p (m N) - p (n N)) 2 (fun N z => ?_) (fun z => ?_)
    · have h' : ∀ N, ε ≤ ‖Φ (p (m N) - p (n N)) f‖ := by
        intro N
        rw [map_sub, sub_apply, ← dist_eq_norm]
        exact hmn N
      have : ε ≤ 0 := ge_of_tendsto' h h'
      linarith
    · refine (norm_sub_le _ _).trans ?_
      linarith [hpbound (m N) z, hpbound (n N) z]
    · have hm' : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
      have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
      simpa using ((hplim z).comp hm').sub ((hplim z).comp hn')
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hCauchy
  -- the limit is invariant
  have hUh : U h = h := by
    have h1 : Tendsto (fun r => U (A r) - A r) atTop (𝓝 (U h - h)) :=
      ((U.continuous.tendsto _).comp hh).sub hh
    have h2 : Tendsto (fun r => ‖Φ ((Z - 1) * p r) f‖) atTop (𝓝 0) := by
      refine dct _ 2 (fun r z => ?_) (fun z => ?_)
      · have hz : ‖(z : ℂ) - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [hsp z, norm_one]
          norm_num
        change ‖((z : ℂ) - 1) * p r z‖ ≤ 2
        rw [norm_mul]
        nlinarith [hpbound r z, norm_nonneg (p r z), norm_nonneg ((z : ℂ) - 1)]
      · change Tendsto (fun r => ((z : ℂ) - 1) * p r z) atTop (𝓝 0)
        have h3 := (hplim z).const_mul ((z : ℂ) - 1)
        split_ifs at h3 with h4
        · simp [h4]
        · simpa using h3
    have h5 : ∀ r, Φ ((Z - 1) * p r) f = U (A r) - A r := by
      intro r
      simp only [map_mul, map_sub, map_one, hZ, mul_apply_eq_comp,
        sub_apply, hA]
      rfl
    have h6 : Tendsto (fun r => U (A r) - A r) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact h2.congr fun r => by rw [h5]
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h6)
  have hAsum : ∀ r, A r = ((I r).card : ℂ)⁻¹ • ∑ w ∈ I r, (U ^ (y r w)) f := by
    intro r
    simp only [hA, p, map_smul, map_sum, map_pow, hZ, smul_apply,
      FunLike.coe_sum, Finset.sum_apply]
  have hUnh : ∀ n, (U ^ n) h = h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, hUh, ih]
  have hinner : ⟪h, f⟫_ℂ = ⟪h, h⟫_ℂ := by
    have h1 : ∀ r, ⟪h, A r⟫_ℂ = ⟪h, f⟫_ℂ := by
      intro r
      have h2 : ∀ n, ⟪h, (U ^ n) f⟫_ℂ = ⟪h, f⟫_ℂ := by
        intro n
        have h3 : ∀ a b, ⟪(U ^ n) a, (U ^ n) b⟫_ℂ = ⟪a, b⟫_ℂ := by
          intro a b
          induction n generalizing a b with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
            exact U₀.inner_map_map a b
        conv_lhs => rw [← hUnh n]
        exact h3 _ _
      rw [hAsum, inner_smul_right, inner_sum]
      simp_rw [h2]
      rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (hcard r)]
    have h4 : Tendsto (fun r => ⟪h, A r⟫_ℂ) atTop (𝓝 ⟪h, h⟫_ℂ) :=
      (innerSL ℂ h).continuous.tendsto _ |>.comp hh
    simp_rw [h1] at h4
    exact tendsto_nhds_unique tendsto_const_nhds h4
  have hh0 : h ≠ 0 := by
    intro h0
    have h1 : ∀ r, ⟪f, A r⟫_ℂ = ((I r).card : ℂ)⁻¹ * ∑ w ∈ I r, ⟪f, (U ^ (y r w)) f⟫_ℂ := by
      intro r
      rw [hAsum, inner_smul_right, inner_sum]
    -- use the adjoint invariance of constants
    set c : Lp ℂ 2 μ := Lp.const 2 μ (1 : ℂ) with hc
    have hUc : U c = c := by
      apply Lp.ext
      refine (coeU c).trans ?_
      refine (hS.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ (1 : ℂ))).trans ?_
      exact (Lp.coeFn_const 2 μ (1 : ℂ)).symm
    have hcf : ⟪c, f⟫_ℂ = (μ.real B : ℂ) := by
      rw [← inner_conj_symm, hf, L2.inner_indicatorConstLp_one]
      have : ∫ x in B, c x ∂μ = ∫ _ in B, (1 : ℂ) ∂μ :=
        setIntegral_congr_ae hB ((Lp.coeFn_const 2 μ (1 : ℂ)).mono fun x hx _ => hx)
      rw [this]
      simp
    have h2 : ∀ r, ⟪c, A r⟫_ℂ = (μ.real B : ℂ) := by
      intro r
      have h3 : ∀ n, ⟪c, (U ^ n) f⟫_ℂ = ⟪c, f⟫_ℂ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp]
          conv_lhs => rw [← hUc]
          rw [hUapp, hUapp, U₀.inner_map_map, ih]
      rw [hAsum, inner_smul_right, inner_sum]
      simp_rw [h3]
      rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (hcard r), hcf]
    have h4 : Tendsto (fun r => ⟪c, A r⟫_ℂ) atTop (𝓝 ⟪c, h⟫_ℂ) :=
      (innerSL ℂ c).continuous.tendsto _ |>.comp hh
    simp_rw [h2, h0, inner_zero_right] at h4
    have h5 : (μ.real B : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds h4
    have h6 : μ.real B = 0 := by exact_mod_cast h5
    exact hBpos.ne' ((measureReal_eq_zero_iff).1 h6)
  -- the support of the limit
  have hmeas : Measurable (h : Ω → ℂ) := (Lp.stronglyMeasurable h).measurable
  set G : Set Ω := {x | h x ≠ 0} with hG
  have hGm : MeasurableSet G := (hmeas (measurableSet_singleton 0)).compl
  have hGpos : 0 < μ G := by
    rw [pos_iff_ne_zero]
    intro h0
    apply hh0
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
    rw [Filter.EventuallyEq, ae_iff]
    exact h0
  have hGinv : T ⁻¹' G =ᵐ[μ] G := by
    have h1 : V₀ h = h := by
      have h2 : V₀ (U₀ h) = h := by
        apply Lp.ext
        refine (coeV _).trans ?_
        refine (hT.quasiMeasurePreserving.ae_eq_comp (coeU h)).trans ?_
        exact Eventually.of_forall fun x => by simp [hST]
      rwa [← hUapp, hUh] at h2
    have h3 : (h : Ω → ℂ) ∘ T =ᵐ[μ] h := by
      have := coeV h
      rw [h1] at this
      exact this.symm
    refine h3.mono fun x hx => ?_
    change (h (T x) ≠ 0) = (h x ≠ 0)
    simp only [Function.comp] at hx
    rw [hx]
  have hGE : G ≤ᵐ[μ] E := by
    have hvan : ∀ r, ∫ x in Eᶜ, ⟪(1 : ℂ), A r x⟫_ℂ ∂μ = 0 := by
      intro r
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have h1 : ∀ n, ((U ^ n) f : Ω → ℂ) =ᵐ[μ] f ∘ S^[n] := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp]
          refine (coeU _).trans ?_
          refine (hS.quasiMeasurePreserving.ae_eq_comp ih).trans ?_
          exact Eventually.of_forall fun x => by simp
      have h2 : ∀ w ∈ I r, ∀ᵐ x ∂μ, x ∈ Eᶜ → ((U ^ (y r w)) f : Ω → ℂ) x = 0 := by
        intro w hw
        have h3 : ∀ᵐ x ∂μ, f (S^[y r w] x) = B.indicator (fun _ => (1 : ℂ)) (S^[y r w] x) :=
          (hS.iterate (y r w)).quasiMeasurePreserving.ae
            (indicatorConstLp_coeFn (hs := hB) (hμs := measure_ne_top μ B) (p := 2)
              (c := (1 : ℂ)))
        filter_upwards [h1 (y r w), h3] with x hx hx' hxE
        rw [hx]
        change f (S^[y r w] x) = 0
        rw [hx', Set.indicator_of_notMem]
        exact fun hmem => hxE (hy r w hw x hmem)
      have h4 : (A r : Ω → ℂ) =ᵐ[μ] fun x =>
          ((I r).card : ℂ)⁻¹ * ∑ w ∈ I r, ((U ^ (y r w)) f : Ω → ℂ) x := by
        rw [hAsum]
        refine (Lp.coeFn_smul _ _).trans ?_
        filter_upwards [Lp.coeFn_finsetSum (I r) (fun w => (U ^ (y r w)) f)] with x hx
        rw [Pi.smul_apply, hx, smul_eq_mul, Finset.sum_apply]
      filter_upwards [h4, (eventually_all_finset (I r)).2 h2] with x hx hx' hxE
      rw [hx, Finset.sum_eq_zero fun w hw => hx' w hw hxE]
      simp
    have hlim : ∫ x in Eᶜ, ⟪(1 : ℂ), h x⟫_ℂ ∂μ = 0 := by
      set d : Lp ℂ 2 μ := indicatorConstLp 2 hE.compl (measure_ne_top μ _) (1 : ℂ)
      have h1 : ∀ g : Lp ℂ 2 μ, ⟪d, g⟫_ℂ = ∫ x in Eᶜ, ⟪(1 : ℂ), g x⟫_ℂ ∂μ := fun g => by
        rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
      have h2 : Tendsto (fun r => ⟪d, A r⟫_ℂ) atTop (𝓝 ⟪d, h⟫_ℂ) :=
        (innerSL ℂ d).continuous.tendsto _ |>.comp hh
      simp_rw [h1, hvan] at h2
      rw [← h1]
      rw [h1]
      exact tendsto_nhds_unique h2 tendsto_const_nhds
    have hnonneg : ∀ᵐ x ∂μ, 0 ≤ (h x).re ∧ (h x).im = 0 := by
      -- every average is a nonnegative real function, hence so is the limit
      set K : Set (Lp ℂ 2 μ) := {g | ∀ s : Set Ω, ∀ hs : MeasurableSet s,
        0 ≤ (⟪indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ), g⟫_ℂ).re ∧
          (⟪indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ), g⟫_ℂ).im = 0} with hK
      have hKc : IsClosed K := by
        simp only [hK, Set.ofPred_forall]
        refine isClosed_iInter fun s => isClosed_iInter fun hs => ?_
        exact (isClosed_le continuous_const
            (Complex.continuous_re.comp (innerSL ℂ _).continuous)).inter
          (isClosed_eq (Complex.continuous_im.comp (innerSL ℂ _).continuous) continuous_const)
      have hUf : ∀ n (s : Set Ω) (hs : MeasurableSet s),
          ⟪indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ), (U ^ n) f⟫_ℂ
            = (μ.real (s ∩ S^[n] ⁻¹' B) : ℂ) := by
        intro n s hs
        have h1 : (U ^ n) f = indicatorConstLp 2 ((hS.iterate n).measurable hB)
            (measure_ne_top μ _) (1 : ℂ) := by
          induction n with
          | zero => simp [hf]
          | succ n ih =>
            rw [pow_succ', mul_apply_eq_comp, ih]
            apply Lp.ext
            refine (coeU _).trans ?_
            refine (hS.quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn).trans ?_
            refine Filter.EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm
            refine Eventually.of_forall fun x => ?_
            simp only [Function.comp, Set.indicator, Set.mem_preimage,
              Function.iterate_succ_apply]
        rw [h1, L2.inner_indicatorConstLp_eq_setIntegral_inner]
        have h2 : ∫ x in s, ⟪(1 : ℂ), (indicatorConstLp 2 ((hS.iterate n).measurable hB)
              (measure_ne_top μ _) (1 : ℂ)) x⟫_ℂ ∂μ
            = ∫ x in s, (S^[n] ⁻¹' B).indicator (fun _ => (1 : ℂ)) x ∂μ := by
          refine setIntegral_congr_ae hs ?_
          refine (indicatorConstLp_coeFn (hs := (hS.iterate n).measurable hB)
            (hμs := measure_ne_top μ _) (p := 2) (c := (1 : ℂ))).mono fun x hx _ => ?_
          rw [hx]
          simp
        rw [h2, setIntegral_indicator ((hS.iterate n).measurable hB)]
        simp
      have hAK : ∀ r, A r ∈ K := by
        intro r s hs
        have h1 : ⟪indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ), A r⟫_ℂ
            = ((((I r).card : ℝ)⁻¹ * ∑ w ∈ I r, μ.real (s ∩ S^[y r w] ⁻¹' B) : ℝ) : ℂ) := by
          rw [hAsum, inner_smul_right, inner_sum]
          simp_rw [hUf _ s hs]
          push_cast
          rfl
        rw [h1, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => measureReal_nonneg), rfl⟩
      have hhK : h ∈ K := hKc.mem_of_tendsto hh (Eventually.of_forall hAK)
      have hint : Integrable (h : Ω → ℂ) μ := (Lp.memLp h).integrable one_le_two
      have hset : ∀ s : Set Ω, MeasurableSet s →
          0 ≤ (∫ x in s, h x ∂μ).re ∧ (∫ x in s, h x ∂μ).im = 0 := by
        intro s hs
        have := hhK s hs
        rwa [L2.inner_indicatorConstLp_one] at this
      have hre : 0 ≤ᵐ[μ] fun x => (h x).re := by
        refine ae_nonneg_of_forall_setIntegral_nonneg hint.re fun s hs _ => ?_
        exact (hset s hs).1.trans_eq (integral_re hint.restrict).symm
      have him : (fun x => (h x).im) =ᵐ[μ] 0 := by
        refine Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hint.im fun s hs _ => ?_
        exact (integral_im hint.restrict).trans (hset s hs).2
      filter_upwards [hre, him] with x hx hx'
      exact ⟨hx, hx'⟩
    have hint : Integrable (h : Ω → ℂ) μ := (Lp.memLp h).integrable one_le_two
    have hzero : ∀ᵐ x ∂μ.restrict Eᶜ, (h x).re = 0 := by
      have h1 : ∫ x in Eᶜ, (h x).re ∂μ = 0 := by
        have h2 : ∫ x in Eᶜ, h x ∂μ = 0 := by
          refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hlim
          simp
        have h3 := integral_re (𝕜 := ℂ) (μ := μ.restrict Eᶜ) hint.restrict
        rw [h2] at h3
        simpa using h3
      exact (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_ae (hnonneg.mono fun x hx => hx.1)) hint.re.restrict).1 h1
    rw [ae_restrict_iff' hE.compl] at hzero
    filter_upwards [hzero, hnonneg] with x hx hx' hxG
    by_contra hxE
    exact hxG (Complex.ext (hx hxE) hx'.2)
  exact ⟨G, hGm, hGpos, hGE, hGinv⟩

end Ergodic

section Correspondence

private def shiftL (ω : ℤ → Bool) : ℤ → Bool := fun k => ω (k + 1)

private def shiftR (ω : ℤ → Bool) : ℤ → Bool := fun k => ω (k - 1)

private lemma shiftL_iterate (n : ℕ) (ω : ℤ → Bool) (k : ℤ) :
    shiftL^[n] ω k = ω (k + n) := by
  induction n generalizing ω k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shiftL, add_assoc]

private lemma shiftR_iterate (n : ℕ) (ω : ℤ → Bool) (k : ℤ) :
    shiftR^[n] ω k = ω (k - n) := by
  induction n generalizing ω k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [shiftR, Nat.cast_add, Nat.cast_one]
    ring_nf

private lemma continuous_shiftL : Continuous shiftL :=
  continuous_pi fun k => continuous_apply (k + 1)

private lemma continuous_shiftR : Continuous shiftR :=
  continuous_pi fun k => continuous_apply (k - 1)

private lemma isClopen_coord (k : ℤ) : IsClopen {ω : ℤ → Bool | ω k = true} :=
  (isClopen_discrete {true}).preimage (continuous_apply (A := fun _ : ℤ => Bool) k)

/-- **Thick sumsets.** If `X` has bounded gaps and there are uniform averages over elements of
`Y` whose Fourier transforms tend to zero off the trivial character, then `X + Y` contains
arbitrarily long intervals. -/
theorem thick_add {ι : Type*} {X Y : Set ℕ} {g : ℕ}
    (hX : ∀ n, ∃ x ∈ X, n ≤ x ∧ x ≤ n + g)
    (I : ℕ → Finset ι) (y : ℕ → ι → ℕ) (hI : ∀ r, (I r).Nonempty)
    (hy : ∀ r, ∀ w ∈ I r, y r w ∈ Y)
    (hart : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 →
      Tendsto (fun r => ((I r).card : ℂ)⁻¹ * ∑ w ∈ I r, z ^ (y r w)) atTop (𝓝 0))
    (L : ℕ) : ∃ n, ∀ k ≤ L, ∃ x ∈ X, ∃ t ∈ Y, n + k = x + t := by
  classical
  let x₀ : ℤ → Bool := fun k => decide (0 ≤ k ∧ k.toNat ∈ X)
  have hx₀ : ∀ k, x₀ k = true ↔ 0 ≤ k ∧ k.toNat ∈ X := fun k => by simp [x₀]
  let orb : ℕ → (ℤ → Bool) := fun n => shiftL^[n] x₀
  let ν : ℕ → ProbabilityMeasure (ℤ → Bool) := fun N =>
    ⟨∑ n ∈ Finset.range (N + 1), ((N + 1 : ℕ) : ENNReal)⁻¹ • Measure.dirac (orb n), ⟨by
      simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simp) (by simp)⟩⟩
  have hνint : ∀ (N : ℕ) (f : (ℤ → Bool) → ℝ), Continuous f →
      ∫ ω, f ω ∂(ν N : Measure (ℤ → Bool))
        = ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), f (orb n) := by
    intro N f hf
    change ∫ ω, f ω ∂(∑ n ∈ Finset.range (N + 1),
      ((N + 1 : ℕ) : ENNReal)⁻¹ • Measure.dirac (orb n)) = _
    rw [integral_finsetSum_measure, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    · intro n _
      exact (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).smul_measure
        (by simp)
  set F : Ultrafilter ℕ := Ultrafilter.of atTop with hF
  have hFtop : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.ultrafilter_le_nhds (F.map ν) (by simp)
  have hlim : Tendsto ν F (𝓝 μ) := hμ
  have hint : ∀ f : (ℤ → Bool) → ℝ, Continuous f →
      Tendsto (fun N => ∫ ω, f ω ∂(ν N : Measure (ℤ → Bool))) F
        (𝓝 (∫ ω, f ω ∂(μ : Measure (ℤ → Bool)))) := by
    intro f hf
    have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim)
      (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
    simpa using this
  set m : Measure (ℤ → Bool) := (μ : Measure (ℤ → Bool)) with hm
  have hT : MeasurePreserving shiftL m m := by
    refine ⟨continuous_shiftL.measurable, ?_⟩
    have : IsFiniteMeasure (m.map shiftL) := Measure.isFiniteMeasure_map m shiftL
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map continuous_shiftL.measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    have h1 := hint (fun ω => f (shiftL ω)) (f.continuous.comp continuous_shiftL)
    have h2 := hint f f.continuous
    have h3 : Tendsto (fun N => ∫ ω, f (shiftL ω) ∂(ν N : Measure (ℤ → Bool))
        - ∫ ω, f ω ∂(ν N : Measure (ℤ → Bool))) F (𝓝 0) := by
      refine Tendsto.mono_left ?_ hFtop
      refine squeeze_zero_norm (a := fun N : ℕ => 2 * ‖f‖ * (1 / ((N : ℝ) + 1))) (fun N => ?_) ?_
      · rw [hνint N (fun ω => f (shiftL ω)) (f.continuous.comp continuous_shiftL), hνint N (⇑f) f.continuous,
          ← mul_sub, ← Finset.sum_sub_distrib]
        have h4 : ∀ n, f (shiftL (orb n)) = f (orb (n + 1)) := fun n => by
          simp only [orb, Function.iterate_succ_apply']
        simp_rw [h4]
        rw [Finset.sum_range_sub (fun n => f (orb n)), norm_mul, norm_inv,
          Real.norm_natCast]
        have h5 : ‖f (orb (N + 1)) - f (orb 0)‖ ≤ 2 * ‖f‖ := by
          refine (norm_sub_le _ _).trans ?_
          linarith [f.norm_coe_le_norm (orb (N + 1)), f.norm_coe_le_norm (orb 0)]
        have h6 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
        refine (mul_le_mul_of_nonneg_left h5 h6).trans_eq ?_
        push_cast
        ring
      · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * ‖f‖)
    exact sub_eq_zero.1 (tendsto_nhds_unique (h1.sub h2) h3)
  have hS : MeasurePreserving shiftR m m := by
    refine ⟨continuous_shiftR.measurable, ?_⟩
    conv_lhs => rw [← hT.map_eq]
    rw [Measure.map_map continuous_shiftR.measurable continuous_shiftL.measurable]
    have : shiftR ∘ shiftL = id := by
      funext ω k
      simp [shiftR, shiftL]
    rw [this, Measure.map_id]
  set B : Set (ℤ → Bool) := {ω | ω 0 = true} with hBdef
  have hBm : MeasurableSet B := (isClopen_coord 0).isOpen.measurableSet
  have hBpos : 0 < m B := by
    set K : Set (ℤ → Bool) := ⋃ j ∈ Finset.range (g + 1), shiftL^[j] ⁻¹' B with hK
    have hKc : IsClosed K := by
      refine isClosed_biUnion_finset fun j _ => ?_
      exact (isClopen_coord 0).isClosed.preimage (continuous_shiftL.iterate j)
    have hKν : ∀ N, (ν N : Measure (ℤ → Bool)) K = 1 := by
      intro N
      have h1 : ∀ n, orb n ∈ K := by
        intro n
        obtain ⟨x, hx, h1, h2⟩ := hX n
        simp only [hK, Set.mem_iUnion, Finset.mem_range]
        refine ⟨x - n, by omega, ?_⟩
        change shiftL^[x - n] (shiftL^[n] x₀) 0 = true
        rw [shiftL_iterate, shiftL_iterate, hx₀]
        have h3 : (0 : ℤ) + ((x - n : ℕ) : ℤ) + n = x := by omega
        rw [h3]
        simpa using hx
      change (∑ n ∈ Finset.range (N + 1),
        ((N + 1 : ℕ) : ENNReal)⁻¹ • Measure.dirac (orb n)) K = 1
      simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
        Measure.dirac_apply_of_mem (h1 _), smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simp) (by simp)
    have h1 : 1 ≤ m K := by
      have := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hKc
      simpa [hKν, hm] using this
    rw [pos_iff_ne_zero]
    intro h0
    have h2 : m K = 0 := by
      rw [hK]
      refine (measure_biUnion_null_iff (Finset.range (g + 1)).countable_toSet).2 fun j _ => ?_
      rw [(hT.iterate j).measure_preimage hBm.nullMeasurableSet, h0]
    rw [h2] at h1
    exact one_ne_zero (le_antisymm h1 zero_le)
  set E : Set (ℤ → Bool) := ⋃ t ∈ Y, {ω | ω (-(t : ℤ)) = true} with hEdef
  have hEo : IsOpen E := isOpen_biUnion fun t _ => (isClopen_coord _).isOpen
  have hyE : ∀ r, ∀ w ∈ I r, ∀ ω, shiftR^[y r w] ω ∈ B → ω ∈ E := by
    intro r w hw ω hω
    simp only [hEdef, Set.mem_iUnion]
    refine ⟨y r w, hy r w hw, ?_⟩
    change shiftR^[y r w] ω 0 = true at hω
    rwa [shiftR_iterate, zero_sub] at hω
  have hST : ∀ ω, shiftR (shiftL ω) = ω := fun ω => by
    funext k
    simp [shiftR, shiftL]
  have hTS : ∀ ω, shiftL (shiftR ω) = ω := fun ω => by
    funext k
    simp [shiftR, shiftL]
  obtain ⟨G, -, hGpos, hGE, hGinv⟩ := exists_invariant_subset hS hT hST hTS hBm hBpos
    hEo.measurableSet I y hI hyE hart
  set W : Set (ℤ → Bool) := ⋂ k ∈ Finset.range (L + 1), shiftL^[k] ⁻¹' E with hW
  have hWo : IsOpen W :=
    isOpen_biInter_finset fun k _ => hEo.preimage (continuous_shiftL.iterate k)
  have hWpos : 0 < m W := by
    have h1 : ∀ k, G ≤ᵐ[m] shiftL^[k] ⁻¹' E := by
      intro k
      have h2 : shiftL^[k] ⁻¹' G =ᵐ[m] G := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ, Set.preimage_comp]
          exact (hT.quasiMeasurePreserving.preimage_ae_eq ih).trans hGinv
      exact h2.symm.le.trans (((hT.iterate k).quasiMeasurePreserving.preimage_mono_ae hGE))
    have h3 : G ≤ᵐ[m] W := by
      have := (eventually_all_finset (Finset.range (L + 1))).2 fun k _ => h1 k
      filter_upwards [this] with ω hω hG
      simp only [hW, Set.mem_iInter]
      exact fun k hk => hω k hk hG
    exact hGpos.trans_le (measure_mono_ae h3)
  have hev : ∃ N, 0 < (ν N : Measure (ℤ → Bool)) W := by
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hWo
    have h2 := hWpos.trans_le h1
    obtain ⟨N, hN⟩ := (eventually_lt_of_lt_liminf h2).exists
    exact ⟨N, hN⟩
  obtain ⟨N, hN⟩ := hev
  have : ∃ n, orb n ∈ W := by
    by_contra h
    push Not at h
    apply hN.ne'
    change (∑ n ∈ Finset.range (N + 1),
      ((N + 1 : ℕ) : ENNReal)⁻¹ • Measure.dirac (orb n)) W = 0
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [Measure.dirac_apply' _ hWo.measurableSet, Set.indicator_of_notMem (h n)]
    simp
  obtain ⟨n, hn⟩ := this
  refine ⟨n, fun k hk => ?_⟩
  have h1 : orb n ∈ shiftL^[k] ⁻¹' E := by
    simp only [hW, Set.mem_iInter] at hn
    exact hn k (Finset.mem_range.2 (by omega))
  simp only [hEdef, Set.mem_preimage, Set.mem_iUnion] at h1
  obtain ⟨t, ht, h2⟩ := h1
  change shiftL^[k] (shiftL^[n] x₀) (-(t : ℤ)) = true at h2
  rw [shiftL_iterate, shiftL_iterate, hx₀] at h2
  refine ⟨_, h2.2, t, ht, ?_⟩
  omega

end Correspondence

end Erdos349
