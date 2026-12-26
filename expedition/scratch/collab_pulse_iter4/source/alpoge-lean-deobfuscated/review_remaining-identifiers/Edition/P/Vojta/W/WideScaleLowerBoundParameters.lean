/- Reading edition
Introduces rectangle-based parameter records with computably bounded fields and an error
ratio, and combines local estimates and layout definability to prove a wide-scale lower
bound on layout sizes.
-/

import P.Vojta.D.DefinableCurveDataAndCountability
import P.SurfaceInequalities.A.AdmissibleScaleParameterChoice

noncomputable section

namespace ArithmeticCore.Vojta

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers
open BogomolovMiyaokaYauTheory.HasDefinableGraph (valuationToAbsoluteValue)
open scoped Classical

namespace WideScaleLowerBound

structure LowerBoundParams where
  S : AuxiliaryParameters2
  (n J a n' : ℕ)
  (A₀ ε : ℝ)
  p : Fin n' → MvPolynomial (Fin S.s) ℤ
  hp : ∀ j, polynomialSize3 (p j) ≤ a
  le : S.s ≤ S.L ∧ S.r ≤ S.L ∧ n' ≤ S.L ∧ S.L' ≤ S.L * S.m * S.L + S.L
  le' : S.M ≤ S.L * S.L * (S.L + 1) * S.L ∧ S.M' ≤ S.L * S.L * (S.L' + 1) * S.L ∧ S.M₁ ≤ S.L * S.L * (S.L₁ + 1) * S.L

def LowerBoundParams.boundParameters (π : LowerBoundParams) : ℕ × ℝ × RealWithInverse :=
  (π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m + π.a, π.A₀, ofReal2 π.ε)

instance : HasSize LowerBoundParams := ⟨fun π => sz π.boundParameters⟩

def LowerBoundParams.scaledEpsilon (π : LowerBoundParams) : ℝ := π.ε / (Nat.card (IsEventuallyRegular π.S π.n) * (π.A₀ + 1) + 1)

theorem params_computably_bounded : ShiftChainCondition LowerBoundParams.S ∧ ShiftChainCondition LowerBoundParams.n ∧ ShiftChainCondition LowerBoundParams.J ∧ ShiftChainCondition LowerBoundParams.a ∧ ShiftChainCondition LowerBoundParams.n' ∧ ShiftChainCondition fun π : LowerBoundParams => π.scaledEpsilon⁻¹ := by
  have k : ShiftChainCondition LowerBoundParams.boundParameters := ShiftChainCondition.id' (α := LowerBoundParams)
  have t {f : LowerBoundParams → ℕ} (h : ∀ π : LowerBoundParams, f π ≤ π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m +
    π.a) : ShiftChainCondition f := k.fst2.of_le2 h
  have L : ShiftChainCondition fun π : LowerBoundParams => π.S.L := t fun _ => by omega
  have L₁ : ShiftChainCondition fun π : LowerBoundParams => π.S.L₁ := t fun _ => by omega
  have m : ShiftChainCondition fun π : LowerBoundParams => π.S.m := t fun _ => by omega
  have L' : ShiftChainCondition fun π : LowerBoundParams => π.S.L' := ShiftChainCondition.of_le2 (by fun_prop) fun π => π.le.2.2.2
  have M : ShiftChainCondition fun π : LowerBoundParams => π.S.M := ShiftChainCondition.of_le2 (by fun_prop) fun π => π.le'.1
  have M' : ShiftChainCondition fun π : LowerBoundParams => π.S.M' := ShiftChainCondition.of_le2 (by fun_prop) fun π => π.le'.2.1
  have M₁ : ShiftChainCondition fun π : LowerBoundParams => π.S.M₁ := ShiftChainCondition.of_le2 (by fun_prop) fun π => π.le'.2.2
  have n : ShiftChainCondition LowerBoundParams.n := t fun _ => by omega
  have S : ShiftChainCondition LowerBoundParams.S := ((((((k.fst2.add L).add L).add L').add M).add M').add M₁).of_sz_le fun π => by
    have := π.le
    rw [size_eq_sum, sz_nat, LowerBoundParams.boundParameters]
    omega
  refine ⟨S, n, t fun _ => by omega, t fun _ => by omega, L.of_le2 fun π => π.le.2.2.1, ?_⟩
  simp only [LowerBoundParams.scaledEpsilon, inv_div]
  exact (((fewOptimal_gridBoundary S n).2.nat_cast_real.real_mul (k.snd.fst2.real_add (.const 1))).real_add (.const 1)).bounded_div_val k.snd.snd

theorem is_member_top {k : Type} [Field k] {S : AuxiliaryParameters2} (z : AuxiliaryCoordinates2 k S) : z.HasEntriesIn (⊤ : Subfield k) := by
  simp [AuxiliaryCoordinates2.HasEntriesIn, LaurentFiltrations.HasEntriesIn]

theorem global_height_lower_bound (ol : AuxiliaryHypotheses) (gadgetVars : EffectiveFormInputs) (wl : CurveDefinabilityRules) (directionalRigidity : DirectionalRigidity) (gt : layoutLogRatioRule) (integerSteps2 : FiniteFieldOfDefinitionForAuxiliaryData) (hThreshold11 : IsAdmissible9.WeightsHaveSmallQuotient)
    (first_moment_nonneg_of_local_bounds : IsAdmissible9.AuxiliaryFirstMomentNonneg) : ∃ B : ℕ → ℕ, ShiftChainCondition B ∧ ∀ π : LowerBoundParams, 0 < π.scaledEpsilon → IsAdmissible9.LocalSpreadGain π.S.g π.S.n₀ π.S.n₁ π.S.A →
      ∀ (σ : Qbar →+* ℂ) (c : IsEventuallyRegular π.S π.n → Qbar) (z : AuxiliaryCoordinates2 Qbar π.S), HasCompatiblePlaneModel π.p (σ ∘ Sum.elim c (coordinates4 z)) →
        TangentFrame.ForallNumberField fun E _ _ _ => ∀ T : Ext E, (∀ i, IsInBaseField E (c i)) → z.HasEntriesIn (algebraMap E Qbar).fieldRange →
          HasFinitePlaceSupport T (fun v => z.volumeDeficit2 π.J v) ∧
            -(finrank ℚ E * (π.scaledEpsilon * ht c + B (sz π.boundParameters))) ≤ T.total_layout_size_le fun v => z.volumeDeficit2 π.J v := by
  obtain ⟨S, n, J, a, n', hInputSpec⟩ := params_computably_bounded
  obtain ⟨C, hTransfer, hC⟩ := gadgetVars.transfer LowerBoundParams (fun π => IsEventuallyRegular π.S π.n ⊕ Sigma2 π.S) (fun π => IsEventuallyRegular π.S π.n) (fun _ => .inl)
    (fun π => HasCompatiblePlaneModel π.p) (fewOptimal_gridBoundary S n) (definable_polynomial_data_relation gadgetVars wl S n n' a LowerBoundParams.p LowerBoundParams.hp) (fun π => uniform_box_bound_of_compatible_plane_model gadgetVars wl integerSteps2 directionalRigidity π.p) _ LowerBoundParams.scaledEpsilon
    (gt LowerBoundParams _ LowerBoundParams.S (fun π => (canonicalParameters2 π.S).map .inr) LowerBoundParams.J S J) hInputSpec
  obtain ⟨B, hBPos11, -, hB⟩ := hTransfer.bound
  refine ⟨B, hBPos11, fun π h0 hn σ c z hR E _ _ _ T hc hz => ?_⟩
  obtain ⟨h1, h2⟩ := hC π h0 (fun L τ hL x ⟨ht, C, _, _, X, e, _, f, Q, o, hx⟩ => by
    simp only [map_inr_eq_of_coord x _ hx]
    refine first_moment_nonneg_of_local_bounds _ ℂ C.K _ o L τ π.J π.n' π.p hL hn ht ?_
    obtain ⟨n, n0, h⟩ := (hThreshold11 ℂ ⊤ _ (assembleDatum (x ∘ .inl) X e f Q).toAuxiliaryCoordinates π.J (is_member_top _)).1
    have := (ol.term.area_mean_value_inequalities2 ℂ L ℂ τ hL (.id ℂ)).1 ⊤ _ h
    have h2 := (ol.point_bound_inputs.degreeSub.mean L ℂ τ hL).map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    simp only [ne_eq, Nat.cast_eq_zero, n0, not_false_eq_true, inv_mul_cancel_left₀] at h2
    exact h2) σ _ hR E T (by
      rintro (i | i)
      exacts [hc i, RingHom.mem_fieldRange.mp (coord_mem_of_is_member hz i)])
  refine ⟨h1, le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) h2⟩
  exact add_le_add le_rfl ((le_abs_self _).trans (hB π))

end WideScaleLowerBound

open WideScaleLowerBound BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9 in
theorem wide_scale_bound_of_inputs : wideScaleStatement := by
  intro ol gadgetVars wlo wf wl directionalRigidity en li gt
  have ⟨k, hKGood, v, hp, t, sp⟩ := ol
  have re := consequence_of_power_relation k.saturated_of_lift_base v.exists_order_set_card_eq_finrank
  have hInitBound := point_bounds_of_integral_inputs k.saturated_of_lift_base v.init3 re (weighted_norm_lower_bound_holds k.saturated_of_lift_base v re) (valued_estimate_of_regular k.saturated_of_lift_base v v.growth6 (coeff_valuation_estimate_holds v.poly) re)
  have no := matched_generated_of_point_bounds t.augmentedJacobian4 hInitBound
  have ce := delta_threshold_characterization_holds wlo.1 t hInitBound (leading_space_description_holds k.saturated_of_lift_base t re)
  have hReduced := spread_threshold_characterization_holds k.saturated_of_lift_base re
  have ta := tangent_span_of_jet_index t.augmentedJacobian4
  have hStage := product_formula_axioms_holds v.init3 hp
  have hBound := auxiliary_bound_of_branch_estimates t.augmentedJacobian4 hInitBound no ce hReduced hStage (branch_estimate_of_jet_index k.saturated_of_lift_base v.exists_order_set_card_eq_finrank t.augmentedJacobian4)
  have integerSteps2 := maps_integer_steps_holds wlo.1 sp hInitBound (exists_finite_coeff_parametrisation k.saturated_of_lift_base v.exists_order_set_card_eq_finrank) no
  obtain ⟨B, hBPos11, hB⟩ := WideScaleLowerBound.global_height_lower_bound ol gadgetVars wl directionalRigidity gt integerSteps2 (weights_have_small_quotient t (log_ratio_definability_holds t) (offdiag_height_bound_of_box_estimates t (log_ratio_definability_holds t)))
    (first_moment_nonneg_of_local_bounds k hKGood wlo.1 wlo.2.2.1 wf ce hReduced ta (row_schedule_of_counting k.saturated_of_lift_base) (volume_axioms_of_box_and_points k.degreeSub wlo.2.1 t hInitBound))
  refine ⟨fun x => B (sz x), (hBPos11.comp (ShiftChainCondition.size .id')).nat_cast_real, ?_⟩
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε a ha
  refine ⟨_, rfl, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf hL hV hb hs f hfSpec => ?_⟩
  have h (c : IsAdmissible9.UniformBoundInstance g n n₀ n₁ N L₁ J m s r n' A₀ p) (hE : ∀ t, IsInBaseField c.E (c.a t)) :
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) +
        (B (sz (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, ofReal2 ε)) : ℝ) + ε * c.h) := by
    have hN := c.fixed.card
    have hr := c.tower_submodules_polynomial_directions.1
    obtain ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := exists_datum_with_bounded_place_counts sp en no Qbar c.K g n₀ n₁ m s r N N _ L₁
      c.C.z c.X c.b c.e c.u c.fixed hm (vanishing_weights_of_index_le hN m).1 ((vanishing_weights_of_index_le hN m).2 _ hL) A c.q c.c
      fun ν => ⟨(c.hc ν).1, fun w hw => ((c.hc ν).2 w hw).1⟩
    obtain ⟨h1, h2⟩ := c.upper A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ _ rfl hD
    have le (L : ℕ) : s * s * (L + 1) * indexWeight c.X ≤ N * N * (L + 1) * N := by gcongr <;> omega
    let π : LowerBoundParams := ⟨⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩, n, J, a, n', A₀, ε, p, ha,
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl⟩,
      hM.trans (le _), hM'.trans (le _), hM₁.trans (le _)⟩
    obtain ⟨h3, h4⟩ := AuxiliaryFrameData.swap _ (fun ν w i => ∑ j, weightMatrix (S := π.S) c.a ν w i j • c.e w j) (fun ν w hw => by
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [weightMatrix, dite_eq_left hw]
      rfl) hD
    obtain ⟨τ, hR⟩ := exists_complex_embedding_of_on li (eventually_normalized_frame_data sp) (specialization_preserves_wellformed sp) ta (S := π.S) (c := c.a) (p := p) c.C.coeff_bounds2.1 c.tower_submodules_polynomial_directions
      ⟨model_of_box_coefficients c.C.coeff_bounds2, c.X, c.e, c.fixed, Sum.elim f f₁, Sum.elim Q (Sum.elim Q' Q₁), h3,
        congrArg coordinates4 h4.symm⟩
    obtain ⟨h5, hSix, h7⟩ := c.height_coeffs_le_bound hp (height_tuple_le_card_mul hp hStage) hA
    set κ : ℝ := Fintype.card (IsAdmissible9.AuxiliaryCoordinateIndex g n n₀ n₁ s r) * (A₀ + 1) with hκ
    have hKappaNonneg : 0 ≤ κ := by positivity
    have he : π.scaledEpsilon = ε / (κ + 1) := by rw [LowerBoundParams.scaledEpsilon, Nat.card_eq_fintype_card]
    obtain ⟨hBFirst, hBSecond⟩ := hB π (he ▸ by positivity) hn τ c.a _ hR c.E c.T hE h1
    rw [← mul_assoc, ← hκ] at h7
    have hDigitBound : π.scaledEpsilon * ht c.a ≤ ε * (c.C.H + 1 + c.h) := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h7.trans (by nlinarith)) hε.le
    have hScaledBound := mul_le_mul_of_nonneg_left hDigitBound (Nat.cast_nonneg (finrank ℚ c.E))
    have h12 := (add_le_add hBSecond le_rfl).trans (h2 hBFirst)
    change _ ≤ _ + _ * (_ + (B (sz π.boundParameters) : ℝ) + _)
    linarith
  have hDimBound : IsSectionBasis X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim Qbar K X m (hf.genus2 ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, hfSpec⟩
    rw [Set.finrank, hfSpec, h3 hm, hf.genus2, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := integerSteps2 Qbar K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (vanishing_weights_of_index_le hf.card m).1
    ((vanishing_weights_of_index_le hf.card m).2 _ hL) f f₁ hDimBound hV.1
  let a₀ : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) → Qbar :=
    Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b fun t => u t.1 t.2)
  refine ⟨Z' ∪ Z ∪ Finset.univ.image a₀, fun E _ _ _ T c q h' y l hlMem hc hq hu hy hl hvol hinf hfin => ?_⟩
  have h₀ (i) : IsInBaseField E (a₀ i) := hlMem _ (by simp)
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.total_layout_size_le y, T.total_layout_size_le l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩ ?_
  · have := (algebraMap E Qbar).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD hDCompat
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E Qbar).fieldRange (fun a ha => hlMem a (by simp [ha])) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD hDCompat
    subst hD
    have h4 := hBound E T ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l hDCompat
      le_rfl hDimBound hV (fun a ha => hlMem a (by simp [ha])) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩
  · rintro (t | t | t | t | t)
    exacts [h₀ (.inl t), h₀ (.inr (.inl t)), h₀ (.inr (.inr t)), ⟨_, rfl⟩, ⟨_, rfl⟩]

end ArithmeticCore.Vojta
