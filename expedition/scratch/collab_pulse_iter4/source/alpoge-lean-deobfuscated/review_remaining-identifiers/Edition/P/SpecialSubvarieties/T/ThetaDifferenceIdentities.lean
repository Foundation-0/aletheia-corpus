/- Reading edition
Gives explicit complex formulas for theta difference vectors and normalized coordinates in
a bounded derivative system, and shows a system vector vanishing at base coordinates is
entirely zero.
-/

import P.SpecialSubvarieties.P.PolynomialExpressibleAnalyticFunctions

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Matrix Complex Siegel2 MixedShimura2 Filter Topology
open MvPolynomial (aeval)
open GrowthBounds (ScaleAtLeast65536 slotDegree)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
open MixedShimura2.Special2 (ComplexSubfield weights5 thetaCharAtLevel thetaRatioDirectionalDeriv thetaDirectionalDerivLogDeriv)
open MixedShimura2.Special2.ResidueBox
open ZilberPink3.H (BoundedDyadicPoly permutationTags)

theorem HasBoundedPolynomialRepresentation.add {ι : Type} {y : ℂ → ι → ℂ} {Y : ℕ} {h h' : ℂ → ℂ} (a : HasBoundedPolynomialRepresentation y Y h) (b : HasBoundedPolynomialRepresentation y Y h') :
    HasBoundedPolynomialRepresentation y (Y + 1) fun s => h s + h' s :=
  let ⟨_, p, e⟩ := a; let ⟨_, q, e'⟩ := b
  ⟨_, HasPermutationExpansion.mono (HasPermutationExpansion.add p q) (Nat.le_succ _) (by rw [pow_succ, mul_two]), fun s => by rw [map_add, e, e']⟩

section
variable {g r M N : ℕ} {k : ComplexSubfield} {X α : Type} [Fintype X] [Fintype α] {D : KernelTestBounds g r M k X α} {δ : D.tailIndices → k} {Δ : CoordinateFamily (g + r)}

theorem KernelTestBounds.withinBounds.coe_thetaDiff_eq (ok : D.withinBounds N) (t : D.IsCompatibleTangentLift δ Δ) (φ : D.Φ → k) (c : NonvanishingCoordinateChoice M D.T) (χ : X) : (D.correctedLogDerivative δ φ c χ : ℂ) = φ (c, χ) -
    ∑ o, D.e χ o * (thetaDirectionalDerivLogDeriv M (tau2 D.T) (c.1 o) (localLift D.T o) (localLift Δ o) - thetaDirectionalDerivLogDeriv M (tau2 D.T) (D.c₀.1 none) 0 (localLift Δ o)) := by
  refine congrArg ((φ (c, χ) : ℂ) - ·) ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun o _ => ?_))
  rw [map_mul, map_intCast, (ok.aevalTower_aeval_scaled _ _ (localLift Δ o) (ok.thetaValue_ne_zero c o)).2, ← funext (ok.coe_linearForm_eq_thetaDeriv t o), ← funext (ok.hCoordOrOne c o),
    ← ok.coe_coordVector_eq, ← MvPolynomial.aeval_algebraMap_apply]
  rfl

theorem KernelTestBounds.withinBounds.x_mul_normalized_eq (ok : D.withinBounds N) (δ : D.tailIndices → k) (c : NonvanishingCoordinateChoice M D.T) (χ : X) :
    (D.x (c, .inr χ) : ℂ) * D.logarithmicCoordinate δ (c, χ) = δ (c, .inr χ) := mul_inv_cancel_left₀ (ok.coe_x_inr_ne_zero c χ) _

theorem KernelTestBounds.withinBounds.eq_zero_of_base_chart_eq_zero (ok : D.withinBounds N) (t : D.IsCompatibleTangentLift δ Δ) (h : ∀ j, (δ (D.c₀, j) : ℂ) = 0) : δ = 0 := by
  have z0 : ∀ o, localLift D.T o + (0 : ℂ) • localLift Δ o = localLift D.T o := fun o => by rw [zero_smul, add_zero]
  have a : ∀ o b, thetaRatioDirectionalDeriv M (tau2 D.T) (D.c₀.1 o) (localLift D.T o) (localLift Δ o) b = 0 := fun o b => ((t.2.2 D.c₀).1 (o, b)).symm.trans (h _)
  funext ⟨c, j⟩
  refine Subtype.ext (show (δ (c, j) : ℂ) = 0 from ?_)
  rcases j with ⟨o, b⟩ | χ
  · rw [(t.2.2 c).1, (ok.aevalTower_aeval_scaled _ _ (localLift Δ o) (ok.thetaValue_ne_zero c o)).1]
    simp only [ok.A o, a, mul_zero, Finset.sum_const_zero]
  · have b := (mul_eq_zero.1 ((ok.x_mul_normalized_eq δ D.c₀ χ).trans (h _))).resolve_left (ok.coe_x_inr_ne_zero _ χ)
    rw [(t.2.2 _).2] at b
    rw [← ok.x_mul_normalized_eq, (t.2.2 c).2, Eq.trans (Finset.sum_congr rfl fun o _ => ?_) b, mul_zero]
    have := ratio_inv_mul_deriv_eq_sub (τ := tau2 D.T) ok.mem.2 _ _ ((z0 o).symm ▸ ok.thetaValue_ne_zero D.c₀ o) ((z0 o).symm ▸ ok.thetaValue_ne_zero c o)
    rw [z0, a, mul_zero] at this
    rw [correctedThetaLogDeriv, correctedThetaLogDeriv, sub_eq_zero.1 this.symm]
end

theorem lie_envelope_dimension_of_flow (flow : derivationCurveVanishing) : LieEnvelopeDimensionCondition := by
  intro g r M k _ X α γ _ _ _ D N κ ok hκ Z Y δ Δ φ hPhiBound st t hκ' hφ
  have τ : tau2 D.T ∈ siegelProof g := ok.mem.2
  have hNGe : 65536 ≤ N := ok.hundred_le_lam
  have hScaleSpec := ok.card_le_of_withinBounds.2.2
  have hY : ∀ {a}, a ≤ 99 * N → a ≤ Y := fun l => (le_slotDegree_nine_of_le ok.hundred_le_lam l).trans (hPhiBound.trans ((GrowthBounds.exponent_le_slotDegree 4 Z).trans st.le))
  obtain ⟨S, s1, s2⟩ := symmetric_shift_proof g r M k X α γ D N κ ok hκ δ Δ φ t (Set.subset_union_left.trans hκ')
    (mem_relative_tangent_iff.2 (tangent_space_antitone (hPhiBound.trans (GrowthBounds.exponent_le_slotDegree 4 Z)) (mem_relative_tangent_iff.1 hφ)))
  have hΔ : Δ.IsSymm ∧ tau2 Δ = 0 := ⟨t.1, t.2.1⟩
  have z0 : ∀ o, localLift D.T o + (0 : ℂ) • localLift Δ o = localLift D.T o := fun o => by rw [zero_smul, add_zero]
  have n0 : ∀ o, thetaCharAtLevel M (tau2 D.T) (D.c₀.1 o) (localLift D.T o + (0 : ℂ) • localLift Δ o) ≠ 0 := fun o => (z0 o).symm ▸ ok.thetaValue_ne_zero D.c₀ o
  have ci := extendedCoords_comp_embed D.c₀.1 D.e ok.mem hΔ s1
  let y : ℂ → α ⊕ FlowVariable g r M X → ℂ := fun s => Sum.elim (permutationTags D.a) (intCast_mulVec_eq D.c₀.1 D.e D.T Δ S s)
  have hAtZero3 : ∀ χ, ∑ o, D.e χ o * correctedThetaLogDeriv M D.T Δ (D.c₀.1 o) o (halfQuadraticForm S o) 0 = D.logarithmicCoordinate δ (D.c₀, χ) := fun χ => by
    simp only [(t.2.2 _).2, correctedThetaLogDeriv, mul_zero, zero_mul]
  have hYInit : ∀ j, y 0 (.inr (flowCoordinateIndex j)) = D.x (D.c₀, j) ∧ HasDerivAt (y · (.inr (flowCoordinateIndex j))) (δ (D.c₀, j)) 0 := fun j => by
    have a : hNormSmul D.c₀.1 D.e (arithmetic_action_preserves_curve D.T Δ S 0) j = D.x (D.c₀, j) := by rw [deform_at_zero, ok.x]
    refine ⟨(congrFun (ci 0) j).trans a, ?_⟩
    rcases j with ⟨o, b⟩ | χ
    · exact (hasDerivAt_theta_ratio τ _ _ (n0 o) b).congr_deriv (by rw [z0]; exact ((t.2.2 _).1 (o, b)).symm)
    · exact (hasDerivAt_character_coord _ _ ok.mem hΔ s1 n0 χ).congr_deriv (by rw [a, hAtZero3, ok.x_mul_normalized_eq])
  have series_coeff_bound_of_generators := congrFun (ok.coe_coordVector_eq 0 0)
  have hConstVal : ∀ {j} {a : k}, a ∈ Set.range κ → (∀ s, y s j = a) → ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.logarithmicCoordinate δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := fun ⟨i, e⟩ h =>
    ⟨.inl i, (h 0).trans (congrArg Subtype.val e).symm, by rw [funext h]; exact hasDerivAt_const _ _⟩
  have E : ∀ j, ∃ i, y 0 j = Sum.elim κ (Sum.elim D.x (D.logarithmicCoordinate δ)) i ∧
      HasDerivAt (y · j) (Sum.elim (0 : γ → k) (Sum.elim δ φ) i : k) 0 := by
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact hConstVal (hκ ⟨.inl a, rfl⟩) fun _ => rfl
    · exact hConstVal (hκ ⟨.inr none, rfl⟩) fun _ => (series_coeff_bound_of_generators none).symm
    · fin_cases i
      · exact hConstVal (hκ ⟨.inr (some (0, c)), rfl⟩) fun _ => (series_coeff_bound_of_generators (some (0, c))).symm
      · exact hConstVal (hκ ⟨.inr (some (1, c)), rfl⟩) fun _ => (series_coeff_bound_of_generators (some (1, c))).symm
      · cases b
        · exact hConstVal (hκ ⟨.inr (some (2, c)), rfl⟩) fun _ => rfl
        · exact hConstVal (hκ' (.inl ⟨(o, c), rfl⟩)) fun _ => (ok.coe_linearForm_eq_thetaDeriv t o c).symm
      · exact ⟨.inr (.inl (D.c₀, .inl (o, c))), hYInit (.inl (o, c))⟩
    · exact ⟨.inr (.inl (D.c₀, .inr χ)), hYInit (.inr χ)⟩
    · refine ⟨.inr (.inr (D.c₀, χ)), hAtZero3 χ, (HasDerivAt.fun_sum fun o _ => (hasDerivAt_combinedStageValue ok.mem (n0 o) _).const_mul _).congr_deriv ?_⟩
      have a := (ok.coe_thetaDiff_eq t φ D.c₀ χ).symm.trans (s2 _ χ)
      simp only [z0, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Sum.elim_inr] at a ⊢
      linear_combination -a
    · exact hConstVal (hκ' (.inr ⟨χ, rfl⟩)) fun _ => (s2 _ χ).symm
  have p2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  have V : ∀ j, HasBoundedPolynomialRepresentation y 1 (y · j) := fun j => HasBoundedPolynomialRepresentation.coord3 ⟨j, fun _ => rfl⟩
  have F : ∀ j, ∃ h, HasBoundedPolynomialRepresentation y Y h ∧ ∀ s, (∀ o, thetaCharAtLevel M (tau2 D.T) (D.c₀.1 o) (localLift D.T o + s • localLift Δ o) ≠ 0) →
      HasDerivAt (y · j) ((2 ^ N)⁻¹ * h s) s := by
    have c0 : ∀ a : ℂ, ∃ h, HasBoundedPolynomialRepresentation y Y h ∧ ∀ s, (∀ o, thetaCharAtLevel M (tau2 D.T) (D.c₀.1 o) (localLift D.T o + s • localLift Δ o) ≠ 0) →
        HasDerivAt (fun _ => a) ((2 ^ N)⁻¹ * h s) s := fun a =>
      ⟨_, HasBoundedPolynomialRepresentation.int_of_nat_abs_le (n := 0) (Nat.zero_le _), fun s _ => (hasDerivAt_const s a).congr_deriv (by simp)⟩
    rintro (a | ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ)
    · exact c0 _
    · exact c0 _
    · fin_cases i
      iterate 3 exact c0 _
      obtain ⟨h, a1, a2⟩ := ok.exists_bounded_scaled_theta_derivative t (y := y) (by
          rintro (a | _ | ⟨i, c⟩)
          · exact ⟨.inl a, fun _ => rfl⟩
          · exact ⟨.inr (.inl (none, false, none)), fun _ => (series_coeff_bound_of_generators none).symm⟩
          · fin_cases i
            exacts [⟨.inr (.inl (none, false, some (0, c))), fun _ => (series_coeff_bound_of_generators (some (0, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (1, c))), fun _ => (series_coeff_bound_of_generators (some (1, c))).symm⟩,
              ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩, ⟨.inr (.inl (none, false, some (2, c))), fun _ => rfl⟩])
        (fun p => ⟨.inr (.inl (p.1, true, some (2, p.2))), fun _ => (ok.coe_linearForm_eq_thetaDeriv t p.1 p.2).symm⟩) o (D.c₀.1 o) c
        (z := fun s => localLift D.T o + s • localLift Δ o) fun e => ⟨.inr (.inl (o, false, some (3, e))), fun _ => rfl⟩
      exact ⟨h, a1.mono (hY (by omega)), fun s hs => (hasDerivAt_theta_ratio τ _ _ (hs o) c).congr_deriv (by
        rw [a2 s (hs o), inv_mul_cancel_left₀ p2])⟩
    · exact ⟨_, ((HasBoundedPolynomialRepresentation.eq_zero_of_zsmul_eq_zero (Y := N)).mul ((V (.inr (.inr (.inl χ)))).mul (V (.inr (.inr (.inr (.inl χ))))))).mono (hY (by omega)),
        fun s hs => (hasDerivAt_character_coord _ _ ok.mem hΔ s1 hs χ).congr_deriv (inv_mul_cancel_left₀ p2 _).symm⟩
    · refine ⟨_, (((HasBoundedPolynomialRepresentation.sum2 Finset.univ fun o => (HasBoundedPolynomialRepresentation.int_of_nat_abs_le ((ok.e χ).2 o)).mul (HasBoundedPolynomialRepresentation.scaled_aeval_rat (y := y)
        (w := fun s j => y s (.inr (.inl (o, true, j)))) (fun i => ⟨_, fun _ => rfl⟩) (ok.sq (D.c₀.1 o)).1)).mono
          (show _ ≤ 9 * N by rw [Finset.card_univ]; omega)).add
        (((HasBoundedPolynomialRepresentation.eq_zero_of_zsmul_eq_zero (Y := N)).mul (V (.inr (.inr (.inr (.inr χ)))))).mono (by omega))).mono (hY (by omega)),
        fun s hs => (has_deriv_at_flow_coordinate _ _ ok.mem hΔ s1 ok.aevalTower_aeval_scaled hs (.inr (.inr (.inl χ)))).congr_deriv ?_⟩
      simp only [mul_left_comm _ ((2 : ℂ) ^ N), ← Finset.mul_sum, ← mul_add]
      rw [mul_inv_cancel_left₀ p2]
      refine (map_add _ _ _).trans ?_
      rw [MvPolynomial.aeval_X, map_sum]
      simp only [map_mul, map_intCast, MvPolynomial.aeval_rename]
      rfl
    · exact c0 _
  choose e e1 e2 using E
  choose h h1 h2 using F
  choose P p1 hStep16 using h1
  have hYZero : y 0 = algebraMap k ℂ ∘ (Sum.elim κ (Sum.elim D.x (D.logarithmicCoordinate δ)) ∘ e) := funext e1
  have ev : ∀ f, algebraMap k ℂ (aeval (Sum.elim κ (Sum.elim D.x (D.logarithmicCoordinate δ)) ∘ e) f) = aeval (y 0) f := fun f =>
    hYZero ▸ (ring_hom_aeval_derivative (v := 0) (algebraMap k ℂ) f).1
  have K := flow _ k Z Y _ P (2 ^ N)⁻¹ (st.comp e ((Nat.le_add_left _ _).trans (ok.card.trans ((GrowthBounds.exponent_le_slotDegree 9 N).trans hPhiBound)))) p1
    (Set.mem_of_eq_of_mem (funext fun j => (algebraMap k ℂ).injective (by
      rw [ev, hStep16, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat]
      exact (mul_inv_cancel_left₀ p2 _).symm.trans (congrArg _ ((h2 j 0 n0).unique (e2 j)))))
      (Submodule.smul_mem _ ((2 : k) ^ N) (tangent_space_comp (mem_relative_tangent_iff.1 hφ) e))) y hYZero
    ((eventually_all.2 fun o => eventually_ne_zero_along_line τ _ (localLift Δ o) (ok.thetaValue_ne_zero D.c₀ o)).mono fun s hs => hasDerivAt_pi.2 fun j => by
      simp only [hStep16]; exact h2 j s hs)
  have hAevalRename : ∀ s f, aeval (y s) (MvPolynomial.rename (Sum.map id flowCoordinateIndex) f) =
      aeval (R := ℤ) (Sum.elim (permutationTags D.a) (hNormSmul D.c₀.1 D.e (arithmetic_action_preserves_curve D.T Δ S s))) f := fun s f => by
    rw [MvPolynomial.aeval_rename, ← ci]
    exact congrArg (aeval · f) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  have Q := ok.par Δ S t.1 t.2.1 s1 fun f sf hAtZero3 => by
    simp only [← hAevalRename]
    exact K _ (Condition.mono (rename6 sf _) (hY (by omega))) ((map_eq_zero _).1 ((ev _).trans (by rw [hAevalRename, deform_at_zero, hAtZero3])))
  exact ok.eq_zero_of_base_chart_eq_zero t fun j => (hYInit j).2.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq
    ((Q j).mono fun s hs => (congrFun (ci s) j).trans hs))

end ZilberPink3.matrixTracedHeight
