/- Reading edition
Builds an extended coordinate system and a polynomial vector field whose flow reproduces
chart coordinates along quadratic deformations, then uses a flow hypothesis to propagate
polynomial vanishing near zero.
-/

import P.MixedShimura.T.ThetaDeformationDerivationsOverUltraproducts
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.ResidueBox
open Matrix Complex Siegel2 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

theorem mul_add_eq_of_sub_eq {e w w' a b c : ℂ} (h : a - b = w) (h' : w' = w) : e * w' + e * (b + c) = e * (a + c) := by
  rw [h', ← h]; ring
abbrev FlowVariable (g r M : ℕ) (X : Type) := (UpperIndex r × Bool × Option (Fin 4 × LayeredIndex g M)) ⊕ X ⊕ X ⊕ X
section
variable (c₀ : UpperIndex r → LayeredIndex g M) (e : X → UpperIndex r → ℤ)
def intCast_mulVec_eq (T Δ : CoordinateFamily (g + r)) (S : CoordinateFamily r) (s : ℂ) : FlowVariable g r M X → ℂ :=
  Sum.elim (fun p => thetaPolynomialInputs (seq2 M) (valueRatio M (c₀ none) (tau2 T)) (cond p.2.1 (thetaRatioDirectionalDeriv M (tau2 T) (c₀ none) 0 (localLift Δ p.1)) 0)
      (fun c => thetaCharAtLevel M (tau2 T) c (localLift T p.1 + s • localLift Δ p.1) / thetaCharAtLevel M (tau2 T) (c₀ p.1) (localLift T p.1 + s • localLift Δ p.1)) p.2.2)
    (Sum.elim (fun χ => hNormSmul c₀ e (arithmetic_action_preserves_curve T Δ S s) (.inr χ)) (Sum.elim (fun χ => ∑ o, e χ o * correctedThetaLogDeriv M T Δ (c₀ o) o (halfQuadraticForm S o) s)
      fun χ => ∑ o, e χ o * (thetaDirectionalDerivLogDeriv M (tau2 T) (c₀ none) 0 (localLift Δ o) + 2 * Real.pi * I * (2 * halfQuadraticForm S o))))
def flipFirstBlock (𝒟 : LayeredIndex g M → LayeredIndex g M → LayeredIndex g M → frameCoordinateAndSubspaceBounds g M) (W : LayeredIndex g M → frameCoordinateAndSubspaceBounds g M) : FlowVariable g r M X → MvPolynomial (FlowVariable g r M X) ℚ :=
  Sum.elim (fun p => p.2.2.elim 0 fun i => ![0, 0, 0, ∑ b, MvPolynomial.rename (fun j => .inl (p.1, false, j))
      (𝒟 (c₀ p.1) i.2 b) * MvPolynomial.X (.inl (p.1, true, some (2, b)))] i.1)
    (Sum.elim (fun χ => MvPolynomial.X (.inr (.inl χ)) * MvPolynomial.X (.inr (.inr (.inl χ))))
      (Sum.elim (fun χ => ∑ o, e χ o * MvPolynomial.rename (fun j => .inl (o, true, j)) (W (c₀ o)) +
        MvPolynomial.X (.inr (.inr (.inr χ)))) fun _ => 0))
def flowCoordinateIndex : PreservesUpper g r M ⊕ X → FlowVariable g r M X := Sum.elim (fun p => .inl (p.1, true, some (3, p.2))) fun χ => .inr (.inl χ)
variable {T Δ : CoordinateFamily (g + r)} {S : CoordinateFamily r} (hT : T ∈ siegelBlockMatrices g r) (hΔ : Δ.IsSymm ∧ tau2 Δ = 0) (hS : S.IsSymm)
include hT hΔ hS
omit [Fintype X] in
theorem extendedCoords_comp_embed (s : ℂ) : intCast_mulVec_eq c₀ e T Δ S s ∘ flowCoordinateIndex = hNormSmul c₀ e (arithmetic_action_preserves_curve T Δ S s) := by
  funext j
  rcases j with ⟨o, c⟩ | χ
  · exact (theta_coord_ratio_deform_eq hT hΔ hS s o c _).symm
  · rfl
omit [Fintype X] hΔ hS in
theorem hasDerivAt_combinedStageValue {s : ℂ} {o : UpperIndex r} {c : LayeredIndex g M} (h : thetaCharAtLevel M (tau2 T) c (localLift T o + s • localLift Δ o) ≠ 0) (a : ℂ) :
    HasDerivAt (correctedThetaLogDeriv M T Δ c o a) (thetaDirectionalDerivLogDeriv M (tau2 T) c (localLift T o + s • localLift Δ o) (localLift Δ o) + 2 * Real.pi * I * (2 * a)) s :=
  (hasDerivAt_logDeriv_theta hT.2 _ _ h).add ((((((hasDerivAt_id s).const_mul 2).mul_const a).const_add _).const_mul _).congr_deriv
    (by rw [mul_one]))
omit [Fintype X] in
theorem hasDerivAt_character_coord {s : ℂ} (h : ∀ o, thetaCharAtLevel M (tau2 T) (c₀ o) (localLift T o + s • localLift Δ o) ≠ 0) (χ : X) :
    HasDerivAt (fun s => hNormSmul c₀ e (arithmetic_action_preserves_curve T Δ S s) (.inr χ))
      (hNormSmul c₀ e (arithmetic_action_preserves_curve T Δ S s) (.inr χ) * ∑ o, e χ o * correctedThetaLogDeriv M T Δ (c₀ o) o (halfQuadraticForm S o) s) s :=
  hasDerivAt_prod_zpow Finset.univ (fun o s => MixedShimura2.co M (arithmetic_action_preserves_curve T Δ S s) (o, c₀ o)) (e χ) _
    (fun o => by rw [(deform_mem_and_coord_eq hT hΔ.1 hΔ.2 hS s).2]; exact mul_ne_zero (h o) (GaloisActionOnDomainPoints.ex_ne_zero _)) fun o => hasDerivAt_theta_coord_deform hT hΔ hS (h o)
omit [Fintype X] in
theorem has_deriv_at_flow_coordinate {𝒟 W} (aevalTower_aeval_scaled : ThetaDerivativePolynomialIdentities (tau2 T) (c₀ none) 𝒟 W) {s : ℂ} (h : ∀ o, thetaCharAtLevel M (tau2 T) (c₀ o) (localLift T o + s • localLift Δ o) ≠ 0) (j) :
    HasDerivAt (fun s => intCast_mulVec_eq c₀ e T Δ S s j) (aeval (intCast_mulVec_eq c₀ e T Δ S s) (flipFirstBlock c₀ e 𝒟 W j)) s := by
  have z := (map_zero (aeval (R := ℚ) (intCast_mulVec_eq c₀ e T Δ S s))).symm
  rcases j with ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ
  · exact (hasDerivAt_const s _).congr_deriv z
  · fin_cases i
    iterate 3 exact (hasDerivAt_const s _).congr_deriv z
    refine (hasDerivAt_theta_ratio hT.2 _ _ (h o) c).congr_deriv (((aevalTower_aeval_scaled _ _ _ (h o)).1 c).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun b _ => ?_)).symm)
    rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
    rfl
  · refine (hasDerivAt_character_coord c₀ e hT hΔ hS h χ).congr_deriv ((map_mul _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  · refine (HasDerivAt.fun_sum fun o _ => (hasDerivAt_combinedStageValue hT (h o) _).const_mul _).congr_deriv ((map_add _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename]
    exact mul_add_eq_of_sub_eq (aevalTower_aeval_scaled _ _ (localLift Δ o) (h o)).2 (congrArg (fun x => aeval x (W (c₀ o))) (funext fun _ => rfl))
  · exact (hasDerivAt_const s _).congr_deriv z
end

variable {S : UltraHeightData} {D : GaussianFiltrationData S (UpperIndex r) (LayeredIndex g M) X} {T : ℕ → CoordinateFamily (g + r)} {𝒟 : LayeredIndex g M → LayeredIndex g M → LayeredIndex g M → frameCoordinateAndSubspaceBounds g M}
  {δ : D.BaseDerivation} {Δ : ℕ → CoordinateFamily (g + r)}
theorem shareChannel.exists_symmetric_flow_lift (L : shareChannel D T 𝒟) (G : RepresentsRatioDerivation T δ Δ) (h1 : ∀ o b, δ (D.SampleDomain δ o b) = 0) (h2 : ∀ χ, δ (D.correctedLogDerivative δ χ) = 0) :
    ∃ Z : ℕ → CoordinateFamily r, (∀ m, (Z m).IsSymm) ∧ ∀ j, (fun s m => intCast_mulVec_eq D.c₀ D.e (T m) (Δ m) (Z m) s j) ∈ derivationLiftSubring δ := by
  have k : ∀ o, ∃ a : ℕ → ℂ, (o = none → a = 0) ∧
      δ (germRingHom2 S.𝒰 fun m => correctedThetaLogDeriv M (T m) (Δ m) (D.c₀ o) o 0 0 - correctedThetaLogDeriv M (T m) (Δ m) (D.c₀ none) none 0 0) = germRingHom2 S.𝒰 fun m =>
        thetaDirectionalDerivLogDeriv M (tau2 (T m)) (D.c₀ o) (localLift (T m) o) (localLift (Δ m) o) + 2 * Real.pi * I * (2 * a m) -
          thetaDirectionalDerivLogDeriv M (tau2 (T m)) (D.c₀ none) (localLift (T m) none) (localLift (Δ m) none) := fun o => by
    by_cases e : o = none
    · subst e
      refine ⟨0, fun _ => rfl, ?_⟩
      simp only [Pi.zero_apply, mul_zero, add_zero, sub_self]
      exact map_zero δ
    · obtain ⟨κ, hκ⟩ := Quot.exists_rep
        (δ (germRingHom2 S.𝒰 fun m => correctedThetaLogDeriv M (T m) (Δ m) (D.c₀ o) o 0 0 - correctedThetaLogDeriv M (T m) (Δ m) (D.c₀ none) none 0 0))
      refine ⟨fun m => (2 * Real.pi * I)⁻¹ * (κ m - thetaDirectionalDerivLogDeriv M (tau2 (T m)) (D.c₀ o) (localLift (T m) o) (localLift (Δ m) o) +
        thetaDirectionalDerivLogDeriv M (tau2 (T m)) (D.c₀ none) (localLift (T m) none) (localLift (Δ m) none)) / 2, fun h => absurd h e,
        hκ.symm.trans (congrArg (germRingHom2 S.𝒰) (funext fun m => ?_))⟩
      rw [mul_div_cancel₀ _ two_ne_zero, mul_inv_cancel_left₀ two_pi_I_ne_zero]
      ring
  choose a a0 ha using k
  choose Z hDataZ hq using fun m => exists_symm_with_halfQuad (a · m) (congrFun (a0 none rfl) m)
  have z : ∀ m o, thetaCharAtLevel M (tau2 (T m)) (D.c₀ o) (localLift (T m) o + (0 : ℂ) • localLift (Δ m) o) ≠ 0 :=
    fun m o => by rw [zero_smul, add_zero]; exact L.thetaValue_ne_zero.2 (L.ne m o)
  have hLimEq : ∀ χ, germRingHom2 S.𝒰 (fun m => ∑ o, D.e χ o * correctedThetaLogDeriv M (T m) (Δ m) (D.c₀ o) o (halfQuadraticForm (Z m) o) 0) = D.germ_log_derivative δ (D.l χ) := fun χ => by
    rw [L.germ_log_derivative G, ← germ_map_intCast_sum_mul]
    refine congrArg _ (funext fun m => ?_)
    rw [sum_mul_sub_const_of_sum_eq_zero _ (L.sum χ)]
    simp only [correctedThetaLogDeriv, mul_zero, zero_mul]
  have hDeltaEq : ∀ χ, δ (D.germ_log_derivative δ (D.l χ)) = germRingHom2 S.𝒰 fun m => ∑ o, D.e χ o *
      (thetaDirectionalDerivLogDeriv M (tau2 (T m)) (D.c₀ o) (localLift (T m) o) (localLift (Δ m) o) + 2 * Real.pi * I * (2 * halfQuadraticForm (Z m) o)) := fun χ => by
    rw [L.germ_log_derivative G, map_sum]
    simp only [GaussianFiltrationData.interpolationSum, ha, hq]
    rw [← germ_map_intCast_sum_mul]
    exact congrArg _ (funext fun m => sum_mul_sub_const_of_sum_eq_zero _ (L.sum χ) _ _)
  refine ⟨Z, hDataZ, ?_⟩
  rintro (⟨o, b, i⟩ | χ | χ | χ)
  · refine L.chart_coords_mem_liftRing G o (fun m => cond b (thetaRatioDirectionalDeriv M (tau2 (T m)) (D.c₀ none) 0 (localLift (Δ m) o)) 0) (fun c => ?_) i
    cases b
    · exact map_zero δ
    · exact (congrArg δ (L.logDeriv2 G o c)).symm.trans (h1 o c)
  · have e : weightGapBound S (D.l χ) = germRingHom2 S.𝒰 fun m => hNormSmul D.c₀ D.e (arithmetic_action_preserves_curve (T m) (Δ m) (Z m) 0) (.inr χ) :=
      germ_eq_of_coe_eq fun m => by rw [deform_at_zero]; exact L.l χ m
    have n : weightGapBound S (D.l χ) ≠ 0 := (germ_eq_of_coe_eq (L.l χ)).trans_ne
      (germ_ne_zero_of_forall_ne_zero fun m => Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (L.ne m o))
    refine ⟨_, (congrArg δ e).symm.trans ?_, .of_forall fun m => hasDerivAt_character_coord _ _ (L.mem m) (G.1 m) (hDataZ m) (z m) χ⟩
    refine Eq.trans ?_ (map_mul (germRingHom2 S.𝒰) _ _).symm
    rw [← e, hLimEq, GaussianFiltrationData.germ_log_derivative, mul_inv_cancel_left₀ n]
  · refine ⟨_, (congrArg δ (hLimEq χ)).trans (hDeltaEq χ), .of_forall fun m =>
      (HasDerivAt.fun_sum fun o _ => (hasDerivAt_combinedStageValue (L.mem m) (z m o) _).const_mul _).congr_deriv ?_⟩
    simp only [zero_smul, add_zero]
  · suffices e : germRingHom2 S.𝒰 (fun m => ∑ o, D.e χ o * (thetaDirectionalDerivLogDeriv M (tau2 (T m)) (D.c₀ none) 0 (localLift (Δ m) o) +
        2 * Real.pi * I * (2 * halfQuadraticForm (Z m) o))) = D.correctedLogDerivative δ χ from
      ⟨0, ((congrArg δ e).trans (h2 χ)).trans (map_zero _).symm, .of_forall fun m => hasDerivAt_const _ _⟩
    rw [GaussianFiltrationData.correctedLogDerivative, hDeltaEq]
    simp only [fun o => L.product_theta_system G o (L.ne · o)]
    rw [← germ_map_intCast_sum_mul, ← map_sub]
    refine congrArg _ (funext fun m => ?_)
    rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring

theorem shareChannel.exists_symmetric_flow_preserving_relations (L : shareChannel D T 𝒟) (G : RepresentsRatioDerivation T δ Δ) (flow : SolutionCurveVanishing) (K : Subfield ℂ) (hK : ∀ a ∈ K, germRingHom2 S.𝒰 (fun _ => a) ∈ D.k₀)
    (h1 : ∀ o b, δ (D.SampleDomain δ o b) = 0) (h2 : ∀ χ, δ (D.correctedLogDerivative δ χ) = 0) : ∃ Z : ℕ → CoordinateFamily r, (∀ m, (Z m).IsSymm) ∧
      (∀ j, (fun s m => hNormSmul D.c₀ D.e (arithmetic_action_preserves_curve (T m) (Δ m) (Z m) s) j) ∈ derivationLiftSubring δ) ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ),
        ∀ f : MvPolynomial (PreservesUpper g r M ⊕ X) K, (∀ m, aeval (hNormSmul D.c₀ D.e (T m)) f = 0) →
          ∀ᶠ s in 𝓝 (0 : ℂ), aeval (hNormSmul D.c₀ D.e (arithmetic_action_preserves_curve (T m) (Δ m) (Z m) s)) f = 0 := by
  obtain ⟨Z, hDataZ, tr⟩ := L.exists_symmetric_flow_lift G h1 h2
  have ci := fun m => extendedCoords_comp_embed D.c₀ D.e (L.mem m) (G.1 m) (hDataZ m)
  have hDeriv : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (intCast_mulVec_eq D.c₀ D.e (T m) (Δ m) (Z m)) (fun j =>
      aeval (intCast_mulVec_eq D.c₀ D.e (T m) (Δ m) (Z m) s) (MvPolynomial.map (algebraMap ℚ K) (flipFirstBlock D.c₀ D.e 𝒟 D.W j))) s := fun m =>
    (eventually_all.2 fun o => eventually_ne_zero_along_line (L.mem m).2 _ (localLift (Δ m) o) (L.thetaValue_ne_zero.2 (L.ne m o))).mono fun s hs =>
      hasDerivAt_pi.2 fun j => (has_deriv_at_flow_coordinate _ _ (L.mem m) (G.1 m) (hDataZ m) (L.aevalTower_aeval_scaled m) hs j).congr_deriv
        (MvPolynomial.aeval_map_algebraMap K _ _).symm
  refine ⟨Z, hDataZ, fun j => ?_, (flow S.𝒰 K _ (fun m => intCast_mulVec_eq D.c₀ D.e (T m) (Δ m) (Z m) 0) _ (δ.restrictScalars ℤ)
    {f | ∀ m, aeval (intCast_mulVec_eq D.c₀ D.e (T m) (Δ m) (Z m) 0) f = 0} (fun a ha => GaussianFiltrationData.derivation_eq_zero_of_mem_base_field δ (hK a ha))
    (fun j => derivation_eq_of_mem_liftRing (tr j) (.of_forall fun m => hasDerivAt_pi.1 (hDeriv m).self_of_nhds j)) fun _ h => h).mono
      fun m hm f hf => ?_⟩
  · simp only [← ci]
    exact tr (flowCoordinateIndex j)
  · refine (hm _ (analyticAt_iff_eventually_differentiableAt.2 ((hDeriv m).mono fun s h => h.differentiableAt)) rfl (hDeriv m)
      (MvPolynomial.rename flowCoordinateIndex f) fun m => ?_).mono fun s h => ?_
    · rw [MvPolynomial.aeval_rename, ci, deform_at_zero, hf]
    · rwa [MvPolynomial.aeval_rename, ci] at h

end MixedShimura2.Special2.ResidueBox
