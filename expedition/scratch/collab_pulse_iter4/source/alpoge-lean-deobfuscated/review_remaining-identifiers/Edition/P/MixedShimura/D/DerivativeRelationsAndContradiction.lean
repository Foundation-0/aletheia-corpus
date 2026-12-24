/- Reading edition
Defines the relation linking theta derivative data to field elements, proves a positive
logarithm bound, and assembles bounded descent and flow hypotheses to derive a
contradiction from nonconstant deformations.
-/

import P.MixedShimura.P.PolynomialFlowForDeformedChartCoordinates
import P.MixedShimura.D.DerivationCompatibilityInBoundedData
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.ResidueBox
open Matrix Complex Siegel2 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

def isDerivativeRelation (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) (o : UpperIndex r) (ω : LayeredIndex g M → k) (d : LayeredIndex g M → LayeredIndex g M → k) : Prop :=
  ∃ w, (∀ b, (ω b : ℂ) = thetaRatioDirectionalDeriv M (tau2 T) c₀ 0 w b) ∧ ∀ c c', MixedShimura2.co M T (o, c) ≠ 0 → (d c c' : ℂ) = thetaRatioDirectionalDeriv M (tau2 T) c (localLift T o) w c'
theorem posLog_le_log_of_le {x E : ℝ} (hE : 1 ≤ E) (h0 : 0 ≤ x) (h : x ≤ E) : posLog x ≤ Real.log E := by
  rw [Real.posLog_eq_log_max_one h0]
  exact Real.log_le_log (by positivity) (max_le hE h)
theorem aeval_mem {ι G : Type} [Field G] [CharZero G] (K : Subfield G) {x : ι → G} (h : ∀ i, x i ∈ K)
    (P : MvPolynomial ι ℚ) : aeval x P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem abs_value_eq_one_of_valuation_eq_one {k : ComplexSubfield} (v : AbsoluteValue k ℝ) (V : ValuationSubring ℂ) (h : ∀ p : k, (p : ℂ) ∈ V ↔ v p ≤ 1) {z : k}
    (e : V.valuation (z : ℂ) = 1) : v z = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    simp at e
  have a := (h z⁻¹).1 ((V.valuation_le_one_iff _).1 (by
    rw [show ((z⁻¹ : k) : ℂ) = (z : ℂ)⁻¹ from rfl, map_inv₀, e, inv_one]))
  rw [map_inv₀] at a
  exact le_antisymm ((h z).1 ((V.valuation_le_one_iff _).1 e.le)) ((inv_le_one₀ (v.pos z0)).1 a)

variable {S : UltraHeightData} {D : GaussianFiltrationData S (UpperIndex r) (LayeredIndex g M) X} {T : ℕ → CoordinateFamily (g + r)} {𝒟 : LayeredIndex g M → LayeredIndex g M → LayeredIndex g M → frameCoordinateAndSubspaceBounds g M}
theorem shareChannel.weighted_monomial (L : shareChannel D T 𝒟) (χ m) {c : UpperIndex r → LayeredIndex g M} (h : MixedShimura2.co M (T m) (none, c none) ≠ 0) : (D.weighted_monomial χ c m : ℂ) =
    ∏ μ, (MixedShimura2.co M (T m) (some μ, c (some μ)) / MixedShimura2.co M (T m) (none, c none)) ^ D.e χ (some μ) := by
  have e := prod_div_zpow_of_sum_eq_zero (fun o => MixedShimura2.co M (T m) (o, c o)) _ (L.sum χ) h
  rw [Fintype.prod_option, div_self h, _root_.one_zpow, one_mul] at e
  rw [e]
  change algebraMap (S.k m) ℂ (D.l χ m * (∏ o, D.x o (c o) ^ D.e χ o) m) = _
  rw [Finset.prod_apply, map_mul, map_prod]
  refine (congrArg (· * _) (L.l χ m)).trans (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun o _ => ?_))
  rw [Pi.pow_apply, map_zpow₀, ← mul_zpow]
  exact congrArg (· ^ _) ((congrArg (_ * ·) (L.x o _ m)).trans (mul_div_cancel₀ _ (L.ne m o)))

theorem shareChannel.bounded_descent_of_flatness (L : shareChannel D T 𝒟) (tan : TangentDerivationLiftStatement g M) (exists_bounded_coefficient_matrix : LocalDerivativeMatrixBound) (h4 : 4 ∣ M) (hM : 0 < M) {𝔲 : Sub r} (ho : ↑D.k₀ = S.o)
    (alg : ∀ x, IsAlgebraic D.k₀ (weightGapBound S x) → weightGapBound S x ∈ D.k₀) (hundred_le_lam : ∀ a ∈ D.K, a ∈ S.CoordPolynomial) (pos : ∃ j, D.gen j ∉ D.k₀)
    (wt : (∀ m, @LaurentPoly (S.k m) (S.binaryEquiv m) (D.isGood m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0))
    (nz : ∀ j m m', MixedShimura2.co M (T m) j ≠ 0 → MixedShimura2.co M (T m') j ≠ 0) (rel : ∀ m, D.Rel m = isDerivativeRelation (D.c₀ none) (T m) (S.k m))
    (isGood : ∀ m, D.isGood m = DiagonalTorsion M 𝔲 (T m)) (pp : ∀ χ, IsBalancedRelation 𝔲 (D.e χ)) : D.withinBounds where
  o := ho
  alg := alg
  hundred_le_lam := hundred_le_lam
  pos := pos
  one := L.one2
  nz o c m m' h := L.coe_x_inr_ne_zero.2 (nz _ _ _ (L.coe_x_inr_ne_zero.1 h))
  lNe χ m h := Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (L.ne m o)) ((L.l χ m).symm.trans (congrArg _ h))
  constantLift := L.constantLift
  wt := wt
  hFirstCond := ⟨_, fun o c b => aeval_mem D.K.toSubfield (embedding_forall_of_components (· ∈ D.K) (D.K.algebraMap_mem ⟨_, L.constantLift.1⟩)
    (fun e => ⟨D.K.algebraMap_mem ⟨_, L.constantLift.2 e⟩, D.K.algebraMap_mem ⟨_, inv_mem (L.constantLift.2 e)⟩⟩) (fun _ => zero_mem _)
    fun e => GaussianFiltrationData.gen_mem_field (.inl (o, e))) _, fun δ => (L.exists_ratio_derivation_lift tan δ).elim fun _ G => L.hFirstCond G⟩
  hSum8 δ h o c hc := (L.exists_ratio_derivation_lift tan δ).elim fun _ G => L.hSum8 G h o fun m => nz _ _ _ (L.coe_x_inr_ne_zero.1 hc)
  lift14 δ o ω d h1 h2 := by
    obtain ⟨Δ, G⟩ := L.exists_ratio_derivation_lift tan δ
    have a1 := eventually_all.2 fun b => Germ.coe_eq.1 ((h1 b).trans (L.logDeriv2 G o b))
    have a2 := eventually_all.2 fun c => eventually_all.2 fun c' => eventually_imp_distrib_left.2
      fun h : ∀ m, MixedShimura2.co M (T m) (o, c) ≠ 0 => Germ.coe_eq.1 ((h2 c c').trans (L.derivation_ratio_eq_germ G o h c'))
    filter_upwards [a1, a2] with m a1 a2
    rw [rel]
    exact ⟨_, a1, fun c c' h => a2 c c' fun m' => nz _ _ _ h⟩
  uniformBound := by
    obtain ⟨n, hn⟩ := exists_bounded_coefficient_matrix g M h4 hM
    refine ⟨n * (2 + Fintype.card (LayeredIndex g M) * 2), fun m v E o c hE h2 hu hc hb => ?_⟩
    have hEPos : 0 < E := zero_lt_one.trans_le hE.1
    obtain ⟨A, a1, a2⟩ := hn (tau2 (T m)) (L.mem m).2 (S.k m) (D.c₀ none) c (localLift (T m) o) (D.u · m)
      (fun c' => D.x o c' m / D.x o c m) v (Real.log E) (L.ζ m ▸ (D.ζ m).2) (co_none_eq_theta_constant2 (M := M) (L.mem m).1 _ ▸ L.ne m none)
      (L.thetaValue_ne_zero.2 (L.coe_x_inr_ne_zero.1 hc)) (fun c' => ⟨L.u c' m, L.coord_ratio_cast_eq_theta_ratio o c c' m, hb c'⟩) (Real.log_nonneg hE.1)
      (by rw [Real.exp_log hEPos]; exact hE.2)
    refine ⟨A, fun b c' => (a1 b c').trans ?_, fun ω d h b => ?_⟩
    · have hEBound := posLog_le_log_of_le hE.1 (v.nonneg _) h2
      have hSumLeCardNsmul := Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ =>
        add_le_add (posLog_le_log_of_le hE.1 (v.nonneg _) (hu e).1) (posLog_le_log_of_le hE.1 (v.nonneg _) (hu e).2)
      rw [nsmul_eq_mul, Finset.card_univ] at hSumLeCardNsmul
      rw [← Real.le_log_iff_exp_le (pow_pos hEPos _), Real.log_pow, Nat.cast_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl hEBound) hSumLeCardNsmul).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
      push_cast
      ring
    · rw [rel] at h
      obtain ⟨w, r1, r2⟩ := h
      refine Subtype.ext ((r1 b).trans ((a2 w b).trans ((map_sum (algebraMap (S.k m) ℂ) _ _).trans
        (Finset.sum_congr rfl fun c' _ => ?_)).symm))
      rw [← r2 c c' (L.coe_x_inr_ne_zero.1 hc)]
      rfl
  tor m v c χ V hb hV h := by
    refine abs_value_eq_one_of_valuation_eq_one v V hV ?_
    by_contra hn
    rw [L.weighted_monomial χ m (L.coe_x_inr_ne_zero.1 (hb none).1)] at hn
    refine h (isGood m ▸ ⟨_, c, fun Z hDataZ => ?_, fun o c' => ?_, hn⟩)
    · have := (pp χ).2 Z hDataZ
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (V.valuation_le_one_iff _).2 ((hV _).2 ((hb o).2 c'))
      rwa [L.coe_div_eq_co_ratio, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (L.coe_x_inr_ne_zero.1 (hb o).1)))] at this

theorem shareChannel.fin (L : shareChannel D T 𝒟) (hD : D.withinBounds) [Nonempty (LayeredIndex g M)] (h0 : GlobalSections2) (hGlobal3 : DerivationHeightStatement) (hTransfer43 : DeterminantRatioDichotomy) (flow : SolutionCurveVanishing)
    (tan : TangentDerivationLiftStatement g M) (K : Subfield ℂ) (hK : ∀ a ∈ K, germRingHom2 S.𝒰 (fun _ => a) ∈ D.k₀)
    (h : ∀ m (Δ : CoordinateFamily (g + r)) (Z : CoordinateFamily r), Δ.IsSymm → tau2 Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (PreservesUpper g r M ⊕ X) K,
      (∀ m, aeval (hNormSmul D.c₀ D.e (T m)) f = 0) → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (hNormSmul D.c₀ D.e (arithmetic_action_preserves_curve (T m) Δ Z s)) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), hNormSmul D.c₀ D.e (arithmetic_action_preserves_curve (T m) Δ Z s) j = hNormSmul D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.exists_nonzero_compatible_derivation h0 hGlobal3 hTransfer43
  obtain ⟨Δ, G⟩ := L.exists_ratio_derivation_lift tan δ
  obtain ⟨Z, hDataZ, tr, ev⟩ := L.exists_symmetric_flow_preserving_relations G flow K hK h1 h2
  have := derivation_eq_of_mem_liftRing (d := 0) (tr j) (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq
    (h m _ _ (G.1 m).1 (G.1 m).2 (hDataZ m) hm j))
  simp only [deform_at_zero, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (germ_eq_of_coe_eq (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (germ_eq_of_coe_eq (L.l χ))).trans this)

end MixedShimura2.Special2.ResidueBox
