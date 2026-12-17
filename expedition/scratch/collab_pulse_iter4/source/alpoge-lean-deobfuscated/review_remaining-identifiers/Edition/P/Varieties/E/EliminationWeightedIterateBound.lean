/- Reading edition
Uses scale transfer, which multiplies iterated norms by powers of a scalar, together with
chart derivatives and localization to prove the elimination weighted iterate bound.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.V.ValuationIntegralityAndHeightScaling
import P.Varieties.G.GramMatricesAndLinearCoordinateChange

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces2
namespace ProjectiveVarieties2

theorem ScaleData2.norm_iteratedDerivativeVector_smul {σ : ChartIndexData} {k A J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {p j : ℕ} (ϑ : IteratedDerivativeFamily σ J')
    (δ : Fin p → Derivation k A A) (G' : J' → Poly2 σ.N' A) (P : PatchPolynomials σ A) (φ : A →ₐ[k] ℂ) (v : Fin j → Fin p → ℂ) (c : ℂ) :
    ‖iteratedDerivativeVector ϑ δ G' P φ fun i => c • v i‖ = ‖c‖ ^ j * ‖iteratedDerivativeVector ϑ δ G' P φ v‖ := by
  have e : ∀ w, derivationDirectional δ G' φ (c • w) = c • derivationDirectional δ G' φ w := fun w => by
    simp only [derivationDirectional, Finset.smul_sum, Pi.smul_apply, smul_assoc]
  simp only [iteratedDerivativeVector, e]
  rw [MultilinearMap.map_smul_univ _ fun _ => c, Finset.prod_const, Finset.card_fin, norm_smul, norm_pow]

theorem elimination_weighted_iterate_bound_proof : DirectionsIncluded → LocalAnalyticChartExists → chartDerivativeAndLocalization → HolomorphicSpecialization → eliminationWeightedIterateBound := by
  intro o hSetup sl co s N n d u u' e
  obtain ⟨B₂, e₂, prodB, ha⟩ := e.arch
  obtain ⟨ε, -, hε⟩ := (o.components3 s N d).1
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν F G' P g st mu hMuProp
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, hConstBound, hs⟩ := hSetup k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ hRLarge hRhoPos hc => ?_⟩
  have hOneLeSumNorm : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ hOneLeSumNorm fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear hOneLeSumNorm
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have hSlBound := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A (multiDegreeIndex s N d) J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ hMuProp
  have hCoTop := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have hThetaEq : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), iteratedFamilyDerivative ϑ (fun w => quarterMin (Φ w : A →+* ℂ) G') (fun w => P.quarterMin (Φ w : A →+* ℂ)) w v =
      iteratedDerivativeVector ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => hCoTop p δ (v i) w (v i) fun x => hSlBound x _)
  have mu' := ((o.linearSubst4 s N A F).2.2.2.1 d mu).1 g.val
  have cn := fun y => GramAndLinearCoordinateChange.vanish_iff_vanish_mulVec (Φ y : A →+* ℂ) g (((o.components3 s N d).2 A F mu).2.1 g)
  generalize linearSubst4 g.val F = F' at *
  have hEmbed := (o.linearSubst4 s N A F').2.2.2.2.2.1 ℂ (Φ w : A →+* ℂ)
  have eg : quarterMin (Φ w : A →+* ℂ) (components3 d F') = components3 d (map (Φ w : A →+* ℂ) F') :=
    _root_.funext fun j => MvPolynomial.ext _ _ fun α => by simp [quarterMin, coeff_map, hε]
  have cf : ∀ (v : Fin p → ℂ) j α, (derivationDirectional δ (components3 d F') (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i (F'.coeff (ε j α))) :=
    fun v j α => by simp [derivationDirectional, quarterMin, coeff_sum, coeff_map, hε, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have hNormInvRho : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 hRhoPos).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun y => g.val.map (Φ y : A →+* ℂ)) f1
    (fun i j => sh.2.1 (g.val i j)) (fun y _ => ⟨GramAndLinearCoordinateChange.det_map_ne_zero _ g, cn y⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (coeffEval F' (e.φ t))‖ / (B₂ * R ^ e₂)) hRLarge (by positivity) (fun b α => ⟨by
      rw [quarterMin, coeff_map, hε]
      exact (hc _).1, fun i => by
      refine (congrArg (fun G : multiDegreeIndex s N d → ComplexPolynomial N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => hSlBound x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, hNormInvRho]
      exact (inv_mul_le_one₀ hRhoPos).2 ((hc _).2 i)⟩) fun x hx x1 => by
      simp only [eg] at hx ⊢
      obtain ⟨ι, κ, h⟩ := ha t _ R (hEmbed.2.2.2.2 d mu') hRLarge (fun α => by rw [coeff_map]; exact (hc α).1) x hx x1
      rw [hEmbed.2.2.2.1] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [hThetaEq, hThetaEq, ScaleData2.norm_iteratedDerivativeVector_smul, hNormInvRho] at h
  refine (HeightLemma.mul_pow_le_of_scaled_bound p0 hRhoPos h).trans (le_of_eq ?_)
  congr 2
  ring

end ProjectiveVarieties2
