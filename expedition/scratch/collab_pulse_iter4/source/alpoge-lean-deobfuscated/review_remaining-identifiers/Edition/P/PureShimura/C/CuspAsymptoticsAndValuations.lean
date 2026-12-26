/- Reading edition
Proves closure properties of algebraicity along a curve under polynomial evaluation and
integer shifts, relates cusp limits to valuations being below one, and derives the
unipotent monodromy valuation statement.
-/

import P.PureShimura.C.CurveThetaAlgebraicity
import P.Siegel.V.ValuationsAndThetaTransformations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply constant_one_admissible AlgebraicFunctionHasExpOrder)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Siegel2.uniformHeightOrSubspace.R (iff_analytic_mem_closure mul36 isIntegralAnalytic_sub tendsto_zero_of_pos_growth tendsto_mul_I eventually_mem_upperHalfPlane_comap_im comap_im_atTop_neBot valuation_lt_one_of_tendsto_zero)
open Siegel2.GaloisActionOnDomainPoints (ex_ne_zero ex_add)

section
variable {n : ℕ} {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem algebraic_along_curve_aeval {κ : Type} {F : ℂ → κ → ℂ} (h : ∀ k, isAlgebraicAlongCurve r y (F · k)) (P : MvPolynomial κ ℤ) :
    isAlgebraicAlongCurve r y fun u => aeval (F u) P := by
  refine iff_analytic_mem_closure.2 ⟨?_, fun u hu => Siegel2.FrobeniusProjectiveFiltration.aeval_mem _ (fun k => (iff_analytic_mem_closure.1 (h k)).2 u hu) P⟩
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using analyticOnNhd_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p k a => simp only [map_mul, aeval_X]; exact a.mul (h k).1
theorem int_shift_mem_domain (e : ℤ) {u : ℂ} (h : u ∈ upperHalf) : u + e ∈ upperHalf := by simpa [upperHalf] using h
theorem algebraic_along_curve_int_shift (h : isAlgebraicAlongCurve r y f) (e : ℤ) : isAlgebraicAlongCurve r y fun u => f (u + e) := iff_analytic_mem_closure.2
  ⟨fun u hu => AnalyticAt.comp (g := f) (h.1 _ (int_shift_mem_domain e hu)) (by fun_prop), fun u hu => by
    have := (iff_analytic_mem_closure.1 h).2 _ (int_shift_mem_domain e hu)
    rwa [show upperRay r y (u + e) = upperRay r y u by unfold upperRay; rw [Siegel2.GaloisActionOnDomainPoints.ex_add_int2 e rfl]] at this⟩
theorem eventually_ne_zero_of_exp_asymptotic {q : ℚ} (h : hasExpAsymptotic f q) : ∀ᶠ u in comap im atTop, f u ≠ 0 :=
  let ⟨_, a, b⟩ := h; (b.eventually_ne a).mono fun _ k => left_ne_zero_of_mul k

variable (pu : AlgebraicFunctionHasExpOrder) (o : IsAdaptedPoint r y u₀ O) (h : isAlgebraicAlongCurve r y f)
include pu o h
theorem valuation_lt_one_iff_limit_zero {c : ℂ} (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c)) : O.valuation (f u₀) < 1 ↔ c = 0 := by
  refine ⟨fun a => ?_, fun a => valuation_lt_one_of_tendsto_zero pu o h (a ▸ z)⟩
  by_cases h0 : f u₀ = 0
  · exact tendsto_nhds_unique_of_eventuallyEq z tendsto_const_nhds ((tendsto_mul_I.eventually eventually_mem_upperHalfPlane_comap_im).mono fun _ => o.2.1 f h h0 _)
  obtain ⟨q, -, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  exact tendsto_nhds_unique z (tendsto_zero_of_pos_growth b (not_le.1 fun k => a.not_ge
    ((map_one _).ge.trans ((o.2.2 _ _ _ _ (constant_one_admissible r y).1 h (constant_one_admissible r y).2 b).2 k))))
theorem eventually_ne_zero4 (h0 : f u₀ ≠ 0) : ∀ᶠ u in comap im atTop, f u ≠ 0 := let ⟨_, _, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩; eventually_ne_zero_of_exp_asymptotic b
variable (h' : isAlgebraicAlongCurve r y f') (h0 : f' u₀ ≠ 0)
include h' h0
theorem conv (l : O.valuation (f u₀) ≤ O.valuation (f' u₀)) :
    ∃ c, Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 c) := by
  by_cases h1 : f u₀ = 0
  · exact ⟨0, tendsto_const_nhds.congr' (eventually_mem_upperHalfPlane_comap_im.mono fun u k => by simp [o.2.1 f h h1 u k])⟩
  obtain ⟨q, -, a⟩ := pu _ r y f h ⟨u₀, o.1, h1⟩
  obtain ⟨q', -, a'⟩ := pu _ r y f' h' ⟨u₀, o.1, h0⟩
  obtain ⟨s, rfl, s0⟩ : ∃ s, q = q' + s ∧ 0 ≤ s :=
    ⟨_, (add_sub_cancel _ _).symm, sub_nonneg.2 ((o.2.2 _ _ _ _ h h' a a').1 l)⟩
  obtain ⟨c, e⟩ : ∃ c, Tendsto (fun u => Siegel2.ex (s * u)) (comap im atTop) (𝓝 c) := by
    rcases s0.eq_or_lt with rfl | s0
    · exact ⟨Siegel2.ex 0, by simpa only [Rat.cast_zero, zero_mul] using tendsto_const_nhds⟩
    refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap.const_mul_atTop (r := 2 * Real.pi * s) (by positivity))).congr fun t => ?_)⟩
    simp [Siegel2.GaloisActionOnDomainPoints.norm_ex2, mul_assoc]
  obtain ⟨_, -, a⟩ := a
  obtain ⟨_, b, a'⟩ := a'
  refine ⟨_, ((a.mul e).div a' b).congr fun u => ?_⟩
  rw [Pi.div_apply, Rat.cast_add, add_mul, ex_add, ← div_div, div_mul_cancel₀ _ (ex_ne_zero _), div_div_div_cancel_right₀ (ex_ne_zero _)]
theorem valuation_lt_one_of_tendsto (z : Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 0)) : O.valuation (f u₀ / f' u₀) < 1 := by
  rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 h0)]
  by_contra! l
  have h1 := O.valuation.pos_iff.1 ((O.valuation.pos_iff.2 h0).trans_le l)
  obtain ⟨c, a⟩ := conv pu o h' h h1 l
  have := comap_im_atTop_neBot
  exact zero_ne_one ((zero_mul c).symm.trans (tendsto_nhds_unique_of_eventuallyEq (z.mul a) tendsto_const_nhds
    (((eventually_ne_zero4 pu o h h1).and (eventually_ne_zero4 pu o h' h0)).mono fun u k => (div_mul_div_cancel₀ k.2).trans (div_self k.1))))
omit h0 in
theorem shift (e : ℤ) : (f u₀ = 0 ↔ f (u₀ + e) = 0) ∧
    (f u₀ / f' u₀ ∈ O → O.valuation (f (u₀ + e) / f' (u₀ + e) - f u₀ / f' u₀) < 1) := by
  have z : ∀ {f}, isAlgebraicAlongCurve r y f → (f u₀ = 0 ↔ f (u₀ + e) = 0) := fun h => ⟨fun a => o.2.1 _ h a _ (int_shift_mem_domain e o.1),
    fun a => by simpa using o.2.1 _ (algebraic_along_curve_int_shift h e) a _ (int_shift_mem_domain (-e) o.1)⟩
  refine ⟨z h, fun a => ?_⟩
  by_cases h0 : f' u₀ = 0
  · simp [h0, (z h').1 h0]
  have h1 := mt (z h').2 h0
  obtain ⟨c, b⟩ := conv pu o h h' h0 (by rwa [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h0)] at a)
  have := (b.comp (show Tendsto (· + (e : ℂ)) (comap im atTop) (comap im atTop) from tendsto_comap_iff.2
    (tendsto_comap.congr fun u => by simp))).sub b
  rw [sub_self c] at this
  rw [div_sub_div _ _ h1 h0]
  refine (valuation_lt_one_of_tendsto pu o (isIntegralAnalytic_sub (mul36 (algebraic_along_curve_int_shift h e) h') (mul36 (algebraic_along_curve_int_shift h' e) h)) (mul36 (algebraic_along_curve_int_shift h' e) h')
    (mul_ne_zero h1 h0) (this.congr' ?_) :)
  filter_upwards [eventually_ne_zero4 pu o (algebraic_along_curve_int_shift h' e) h1, eventually_ne_zero4 pu o h' h0] with u k k' using div_sub_div (f (u + e)) (f u) k k'
end

theorem wittVariables {n l : ℕ} (hl : l.Prime) {A : SquareMatrix n ℤ} (h : IsNilpotent (A - 1)) : ∃ k, gatherAt l A ^ l ^ k = 1 := by
  obtain ⟨k, e⟩ := h.map (Int.castRingHom (ZMod l)).mapMatrix
  have := Fact.mk hl
  rcases n with _ | n
  · exact ⟨0, Subsingleton.elim _ _⟩
  replace e := pow_eq_zero_of_le (Nat.lt_pow_self hl.one_lt).le e
  rw [map_sub, map_one, sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at e
  exact ⟨k, e⟩

theorem main_step (hX : HasLocalProductExpansion.HolomorphicFunctionAxioms) (pu : AlgebraicFunctionHasExpOrder) : TranslationBoundsAndSubmoduleCriterion := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ r y β e M γ κ u₀ O m₀ l Y' Λ v v' h B o lp hListStep nil li => ?_⟩
  have hLimit := theta_value_algebraic_along_curve hX h B Λ
  rw [show (fun j => Λ.U I.c₀ (R.pt j (actFiber γ.1 (β u₀)).1)) = _ from funext (theta_coordinates_monodromy_transform h (B.2 _ o.1) γ.1)]
  intro U
  cases t : I.t
  · refine ⟨nofun, fun p => ?_⟩
    have k := hListStep _ (int_shift_mem_domain (-e) o.1)
    rw [show u₀ + (-e : ℤ) + e = u₀ by simp] at k
    obtain ⟨E, a, b⟩ := p (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) fun P Q => by
      have F := algebraic_along_curve_aeval (F := fun u => Sum.elim (β u).2 (Λ.slotDegree (Λ.ι (R.ρ false γ))⁻¹ (Λ.U I.c₀ (R.pt false (β u).1))))
        (Sum.forall.2 ⟨coordinate_algebraic_along_curve h B, fun a => hLimit _ _⟩)
      have := shift pu o (F P) (F Q) (-e)
      rwa [show (β (u₀ + _)).2 = _ from (congrArg Prod.snd k).symm, show Λ.slotDegree _ (Λ.U I.c₀ (R.pt false (β (u₀ + _)).1)) =
        Λ.slotDegree (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) (U false) from funext fun a => .symm ((congrFun ((congrArg
          (fun q : StepFiber g (Fin m) => Λ.U I.c₀ (R.pt false q.1)) k).trans (theta_coordinates_monodromy_transform h (B.2 _ (int_shift_mem_domain (-e) o.1)) M false)) _).trans
            (by simp [BoxOutputIndex.slotDegree]))] at this
    obtain ⟨k, c⟩ := wittVariables lp nil
    obtain ⟨i, c⟩ := exists_pow_eq_self_of_coprime (((lp.coprime_iff_not_dvd.2 a).symm.pow_right k).coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one (x := Λ.red (Λ.ι (R.ρ false (γ * M * γ.1⁻¹)))) (by
        rw [← map_pow, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, conj_pow, map_mul, map_mul, map_pow, Λ.level2 (R.ρ false M),
          c, mul_one, ← map_mul, mul_inv_cancel, map_one])))
    exact (congrArg (Commute · v) (c.trans (Λ.level2 _))).mp (b.pow_left i)
  obtain ⟨b, hTagged, hScaledLe, hTagCapacity⟩ := li t
  have lm : ∀ {j b}, HasTaggedMatrixLimit D (fun u => R.pt j (β u).1) b → C.θ 3 b I.c₀ ≠ 0 → ∀ a, Tendsto (fun t : ℝ =>
      Λ.U I.c₀ (R.pt j (β (t * Complex.I)).1) a) atTop (𝓝 (Λ.U I.c₀ b a)) := fun k z a =>
    (tendsto_function_of_tagged_limit hX h B k (Λ.holomorphic a)).div ((tendsto_function_of_tagged_limit hX h B k ((standardProductBasis C).holomorphic _)).pow _) (pow_ne_zero _ z)
  have key : ∀ g, IsTranslationBound Λ U O g ↔ g = Λ.ι (R.ρ true γ * κ * (R.ρ false γ)⁻¹) := fun g => by
    refine (forall_congr' fun a => valuation_lt_one_iff_limit_zero pu o (isIntegralAnalytic_sub (hLimit false _) (hLimit true _))
      ((lm hScaledLe hTagged _).sub (lm hTagCapacity (congruence_act_preserves_theta_ratio κ hScaledLe.1 hTagged).1 _))).trans ?_
    rw [theta_coordinates_congruence_transform κ hScaledLe.1 hTagged, map_mul, map_mul, map_inv, mul_assoc, ← inv_mul_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, eq_comm]
    exact ⟨fun k => Subtype.ext (Equiv.ext fun ω => Λ.sep b hScaledLe.1 _ _ fun a => (div_left_inj' (pow_ne_zero _ hTagged)).1
      (sub_eq_zero.1 (k (a, ω)))), fun k a => sub_eq_zero.2 (congrArg (Λ.slotDegree · (Λ.U I.c₀ b) a) k)⟩
  exact ⟨fun _ => ⟨_, (key _).2 rfl⟩, fun ⟨g, a, b⟩ => by rwa [(key g).1 a, Λ.level2] at b⟩

end PureShimura2.H.E
