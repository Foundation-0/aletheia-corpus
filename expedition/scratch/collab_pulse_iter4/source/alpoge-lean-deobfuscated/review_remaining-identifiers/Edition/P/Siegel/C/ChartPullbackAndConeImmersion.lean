/- Reading edition
Shows small symmetric perturbations stay in Siegel space and uses this to prove pullbacks
along a locus chart are holomorphic and a scaled cone map has injective derivative.
-/

import Mathlib
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem eventually_add_smul_mem_siegel {τ Δ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (hΔ : Δ.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, τ + t • Δ ∈ siegelProof g := by
  have hq : ∀ᶠ t : ℂ in 𝓝 0, ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1,
      0 < u ⬝ᵥ ((τ + t • Δ).map im *ᵥ u) := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun u hu => ?_
    have hc : Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ ((τ + p.1 • Δ).map im *ᵥ p.2) :=
      continuous_snd.dotProduct
        (((continuous_const.add (continuous_fst.smul continuous_const)).matrix_map
          continuous_im).matrix_mulVec continuous_snd)
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have h0 : 0 < u ⬝ᵥ ((τ + (0 : ℂ) • Δ).map im *ᵥ u) := by
      simpa using hτ.2.dotProduct_mulVec_pos hu0
    exact continuousAt_const.eventually_lt hc.continuousAt h0
  filter_upwards [hq] with t ht
  have hsym : (τ + t • Δ).IsSymm := hτ.1.add (hΔ.smul t)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hsym.eq]
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, hn.ne']
    have hpos := mul_pos hn (mul_pos hn (ht _ hu))
    have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [star_trivial, e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact hpos

theorem chart_pullback_and_cone_immersion : ChartPullbackAndThetaConeImmersion := by
  intro g M 𝒯 hL X τ₀ m D Φ hX hC
  obtain rfl := hC.val
  have hmaps : Set.MapsTo (fun w i j => Φ w i j) D {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ siegelProof g} :=
    fun w hw => hX (hC.commutant_bound_of_pow_sub ▸ Set.mem_image_of_mem Φ hw)
  refine ⟨fun u hu => hu.comp hC.holomorphic hmaps, fun s hs => ?_⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  have hD : D ∈ 𝓝 (0 : Fin m → ℂ) := hC.op.mem_nhds hC.zero
  have hPhiZero : Φ 0 ∈ siegelProof g := hmaps hC.zero
  set φ : (Fin m → ℂ) → Fin g → Fin g → ℂ := fun w i j => Φ w i j
  set φ' := fderiv ℂ φ 0
  have hφ : HasFDerivAt φ φ' 0 := ((hC.holomorphic 0 hC.zero).differentiableAt hD).hasFDerivAt
  let transp : (Fin g → Fin g → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => Fin g → ℂ) j)
  have hswap : φ' = transp.comp φ' := by
    refine hφ.unique ((transp.hasFDerivAt.comp 0 hφ).congr_of_eventuallyEq ?_)
    filter_upwards [hD] with w hw
    funext i j
    exact ((hX (hC.commutant_bound_of_pow_sub ▸ Set.mem_image_of_mem Φ hw) : Φ w ∈ siegelProof g).1.apply i j).symm
  have hN : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i => thetaConstantAtLevel M (Matrix.of τ) i)
      {τ | Matrix.of τ ∈ siegelProof g} := differentiableOn_pi.2 hB.holomorphic
  obtain ⟨L, hDeriv⟩ : ∃ L, HasFDerivWithinAt (fun τ : Fin g → Fin g → ℂ => fun i => thetaConstantAtLevel M (Matrix.of τ) i)
      L {τ | Matrix.of τ ∈ siegelProof g} (φ 0) := ⟨_, (hN _ hPhiZero).hasFDerivWithinAt⟩
  have hG : HasFDerivAt (fun w => thetaConstantAtLevel M (Φ w)) (L.comp φ') 0 :=
    hDeriv.comp_hasFDerivAt 0 hφ (eventually_of_mem hD hmaps)
  let tailCLM : (Fin (m + 1) → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hG' : HasFDerivAt (fun w => thetaConstantAtLevel M (Φ w)) (L.comp φ') (tailCLM 0) := by rwa [map_zero]
  have hF := ((hasFDerivAt_apply (0 : Fin (m + 1)) (0 : Fin (m + 1) → ℂ)).const_add s).smul
    (hG'.comp (0 : Fin (m + 1) → ℂ) tailCLM.hasFDerivAt)
  have hF' : HasFDerivAt (fun w : Fin (m + 1) → ℂ => (s + w 0) • thetaConstantAtLevel M (Φ (Fin.tail w)))
      ((s + (0 : Fin (m + 1) → ℂ) 0) • (L.comp φ').comp tailCLM +
        (ContinuousLinearMap.proj 0).smulRight (thetaConstantAtLevel M (Φ (tailCLM 0)))) 0 := hF
  rw [hF'.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hwi : ∀ i, s * L (φ' (tailCLM w)) i + w 0 * thetaConstantAtLevel M (Φ 0) i = 0 := by
    intro i
    have := congrFun hw i
    simpa [tailCLM, map_zero] using this
  set Δ' : Fin g → Fin g → ℂ := φ' (tailCLM w)
  have hsym : (Matrix.of Δ').IsSymm := by
    ext i j
    exact (congrArg (fun F : (Fin m → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) => F (tailCLM w) i j) hswap).symm
  have hLineDeriv : HasDerivAt (fun t : ℂ => φ 0 + t • Δ') Δ' 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ').const_add (φ 0)
  have hEventuallyIn : ∀ᶠ t : ℂ in 𝓝 0, φ 0 + t • Δ' ∈ {τ : Fin g → Fin g → ℂ | Matrix.of τ ∈ siegelProof g} :=
    eventually_add_smul_mem_siegel hPhiZero hsym
  have hDerivWithin2 : HasFDerivWithinAt (fun τ : Fin g → Fin g → ℂ => fun i => thetaConstantAtLevel M (Matrix.of τ) i)
      L {τ | Matrix.of τ ∈ siegelProof g} ((fun t : ℂ => φ 0 + t • Δ') 0) := by simpa using hDeriv
  have hComp := hDerivWithin2.comp_hasDerivAt 0 hLineDeriv hEventuallyIn
  have hΔ : Matrix.of Δ' = 0 := by
    refine hB.theta_tangent_eq_zero_of_proportional (Φ 0) hPhiZero (Matrix.of Δ') (-w 0 / s) hsym fun i => ?_
    have hi := (hasDerivAt_pi.1 hComp i).deriv
    have hL : L Δ' i = -w 0 / s * thetaConstantAtLevel M (Φ 0) i := by
      rw [div_mul_eq_mul_div, eq_div_iff hs]
      linear_combination hwi i
    exact hi.trans hL
  have hZero : tailCLM w = 0 := hC.theta_tangent_eq_zero_of_proportional (hΔ.trans (map_zero φ').symm)
  have hw0 : w 0 = 0 := by
    obtain ⟨T, hT, hTSub⟩ := hB.ratIndicator _ hPhiZero
    obtain ⟨i, hiMem⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    have h := hwi i
    rw [show Δ' = 0 from hΔ, map_zero, Pi.zero_apply, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_right (Finset.prod_ne_zero_iff.1 hTSub i hiMem)
  funext k
  refine Fin.cases hw0 (fun k => ?_) k
  exact congrFun hZero k

end Siegel2
