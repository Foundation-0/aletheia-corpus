/- Reading edition
Combines local holomorphic charts of the cone with a closure argument to show zero locus
points of its vanishing ideal with a nonvanishing theta monomial actually lie in the cone.
-/

import Mathlib
import P.SpecialSubvarieties.W.WeightedRayConeIdealPrimality
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
import P.Siegel.T.TranslateFinitenessForWeakLoci
import P.Siegel.T.ThetaLevelGroupStructure
import P.Siegel.H.HolomorphicChartsForWeakLoci
import P.Siegel.C.ChartPullbackAndConeImmersion
import P.Siegel.T.ThetaLogApproximationAndSeparation

set_option autoImplicit false
noncomputable section
namespace Siegel4.commonModelFieldGenerator
open Matrix Complex MvPolynomial Filter Topology Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {Δ : Subgroup (SubFamily g)}

private theorem coordinate_isModularForm {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hL : GradingRep g M 𝒯) (j : LayeredIndex g M) :
    IsBoundedThetaForm M 1 (fun τ => thetaConstantAtLevel M τ j) := by
  simpa [eval_X] using (theta_level_group_properties g M 𝒯 hL).2.2.2.2.2.2.2 1 (X j) (isHomogeneous_X ℂ j)

private theorem mem_of_mem_closure_of_prod_ne_zero {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hL : GradingRep g M 𝒯)
    {𝔩 : Lie g} {τ₀ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ₀) {κ : Type} [Fintype κ] (B : LayeredIndex g M ⊕ κ → ℕ)
    (U : LayeredIndex g M ⊕ κ → CoordinateFamily g → ℂ) (hU : ∀ i, IsRestrictedBoundedForm (lieLocus 𝔩 τ₀) Δ M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (hULeft : ∀ j τ, U (.inl j) τ = thetaConstantAtLevel M τ j) (hΔ : AdmissibleSubgroup M (lieLocus 𝔩 τ₀) Δ) (T : Finset (LayeredIndex g M)) (hT : T ∈ 𝒯)
    (x : LayeredIndex g M ⊕ κ → ℂ) (hx : x ∈ closure (cone2 B U (lieLocus 𝔩 τ₀)))
    (hProdNeZero7 : ∏ i ∈ T, x (.inl i) ≠ 0) : x ∈ cone2 B U (lieLocus 𝔩 τ₀) := by
  obtain ⟨hstab, -, -, hnz, -, -, -, -⟩ := theta_level_group_properties g M 𝒯 hL
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hb⟩ := hL
    exact hb.card T hT
  have hTNonempty : T.Nonempty := Finset.card_pos.1 (by rw [hcard]; positivity)
  set N := 4 ^ g
  set p : ℝ := ‖∏ i ∈ T, x (.inl i)‖
  set ε : ℝ := p / (2 * (‖fun j => x (.inl j)‖ ^ N + 1))
  have hp : 0 < p := norm_pos_iff.2 hProdNeZero7
  have hε : 0 < ε := by positivity
  obtain ⟨K₀, hKZeroProp, hK₀, hKZeroSpec⟩ := local_log_approximation_separation g M 𝒯 hL ε hε
  obtain ⟨K, hKW, hK, hKSpec⟩ := eq_of_comp_equiv_symm_eq hN hΔ hKZeroProp hK₀
  have hKs : K ⊆ siegelProof g := fun _ h => (hKW h).1
  obtain ⟨xs, hXsMem, hxs⟩ := mem_closure_iff_seq_limit.1 hx
  choose s hs τ hτ hTransformEq3 using hXsMem
  let F : (LayeredIndex g M ⊕ κ → ℂ) → ℝ := fun z => ‖∏ i ∈ T, z (.inl i)‖ - ε * ‖fun j => z (.inl j)‖ ^ N
  have hFc : Continuous F := by fun_prop
  have hFxPos : 0 < F x := by
    have hq : 0 ≤ ‖fun j => x (.inl j)‖ ^ N := by positivity
    have h2 : ε * ‖fun j => x (.inl j)‖ ^ N ≤ p / 2 := by
      rw [show ε * ‖fun j => x (.inl j)‖ ^ N =
          p / 2 * (‖fun j => x (.inl j)‖ ^ N / (‖fun j => x (.inl j)‖ ^ N + 1)) by
        simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    show 0 < p - ε * _
    linarith
  have hEventuallyFPos : ∀ᶠ n in atTop, 0 < F (xs n) := (hFc.tendsto x |>.comp hxs).eventually_const_lt hFxPos
  have hloc : ∀ n, 0 < F (xs n) → ∃ γ ∈ Δ, ∃ τ' ∈ K, τ n = act2 γ.1 τ' := by
    intro n hn
    have hLeftCoords : (fun j => xs n (.inl j)) = s n • thetaConstantAtLevel M (τ n) := by
      funext j
      simp [hTransformEq3 n (.inl j), hB, hULeft]
    have hLeftProduct : ∏ i ∈ T, xs n (.inl i) = s n ^ N * ratIndicator M T (τ n) := by
      simp only [hTransformEq3, hB, hULeft, pow_one, ratIndicator]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hsn : 0 < ‖s n‖ ^ N := by
      have := hs n
      positivity
    have hF : F (xs n) = ‖s n‖ ^ N * (‖ratIndicator M T (τ n)‖ - ε * ‖thetaConstantAtLevel M (τ n)‖ ^ N) := by
      show ‖∏ i ∈ T, xs n (.inl i)‖ - ε * ‖fun j => xs n (.inl j)‖ ^ N = _
      rw [hLeftProduct, hLeftCoords, norm_smul, norm_mul, norm_pow, mul_pow]
      ring
    have := pos_of_mul_pos_right (hF ▸ hn) hsn.le
    obtain ⟨γ, -, ρ, hρ, e⟩ := hKZeroSpec T hT (τ n) (hτ n).1 (by linarith)
    exact hKSpec γ⁻¹ _ (hτ n) (by rwa [e, inv_action_action _ (hKZeroProp hρ)])
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hEventuallyFPos
  choose γ hγ τ' hMem69 hττ' using fun n => hloc (n + N₀) (hN₀ _ (Nat.le_add_left _ _))
  have : FirstCountableTopology (CoordinateFamily g) := UniformSpace.firstCountableTopology (Fin g → Fin g → ℂ)
  obtain ⟨τ'', hLimitMemK, φ, hφ, hlim⟩ := hK.tendsto_subseq hMem69
  have hLimitMem2 := hKs hLimitMemK
  have hProportional : ∀ n, ∃ c : ℂ, c ≠ 0 ∧ thetaConstantAtLevel M (τ (n + N₀)) = c • thetaConstantAtLevel M (τ' n) := by
    intro n
    rw [hττ' n]
    exact (hstab (γ n)).1 (hΔ.le (hγ n)) (τ' n) (hKs (hMem69 n))
  choose c hc hcSpec3 using hProportional
  set t : ℕ → ℂ := fun n => s (n + N₀) * c n
  have hrep : ∀ n i, xs (n + N₀) i = t n ^ B i * U i (τ' n) := by
    intro n i
    rw [hTransformEq3, (hU i).inv (τ' n) (hKW (hMem69 n)) (τ (n + N₀)) (hτ _) (c n) ⟨⟨_, hγ n, hττ' n⟩, hcSpec3 n⟩, mul_pow]
    ring
  have hUTendsto : ∀ i, Tendsto (fun n => U i (τ' (φ n))) atTop (𝓝 (U i τ'')) := fun i =>
    ((hU i).holomorphic.continuousOn τ'' (hKW hLimitMemK)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKW (hMem69 _)⟩)
  have hxs' : Tendsto (fun n => xs (φ n + N₀)) atTop (𝓝 x) :=
    hxs.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hnz τ'' hLimitMem2)
  have hden : Tendsto (fun n => thetaConstantAtLevel M (τ' (φ n)) j) atTop (𝓝 (thetaConstantAtLevel M τ'' j)) := by
    simpa [hULeft] using hUTendsto (.inl j)
  have ht : Tendsto (fun n => t (φ n)) atTop (𝓝 (x (.inl j) / thetaConstantAtLevel M τ'' j)) := by
    refine ((tendsto_pi_nhds.1 hxs' (.inl j)).div hden hj).congr' ?_
    filter_upwards [hden.eventually_ne hj] with n hn
    show xs (φ n + N₀) (.inl j) / thetaConstantAtLevel M (τ' (φ n)) j = t (φ n)
    rw [hrep, hB, hULeft, pow_one, mul_div_assoc, div_self hn, mul_one]
  set σ := x (.inl j) / thetaConstantAtLevel M τ'' j
  have hCoordEq : ∀ i, x i = σ ^ B i * U i τ'' := fun i =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hxs' i)
      (((ht.pow (B i)).mul (hUTendsto i)).congr fun n => (hrep (φ n) i).symm)
  have hσ : σ ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hTNonempty
    exact hProdNeZero7 (Finset.prod_eq_zero hi (by rw [hCoordEq, h0, hB]; simp))
  exact ⟨σ, hσ, τ'', hKW hLimitMemK, hCoordEq⟩

private theorem exists_holomorphic_injective_parametrization {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hL : GradingRep g M 𝒯)
    {𝔩 : Lie g} {τ₀ : CoordinateFamily g} (hN : TorsionMatrixCompatibility 𝔩 τ₀) {κ : Type} [Fintype κ] (B : LayeredIndex g M ⊕ κ → ℕ)
    (U : LayeredIndex g M ⊕ κ → CoordinateFamily g → ℂ) (hU : ∀ i, IsRestrictedBoundedForm (lieLocus 𝔩 τ₀) Δ M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (hULeft : ∀ j τ, U (.inl j) τ = thetaConstantAtLevel M τ j) (x : LayeredIndex g M ⊕ κ → ℂ)
    (hx : x ∈ cone2 B U (lieLocus 𝔩 τ₀)) :
    ∃ (Φ : (Fin (hFinMod 𝔩 τ₀ + 1) → ℂ) → LayeredIndex g M ⊕ κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin (hFinMod 𝔩 τ₀ + 1) → ℂ) r, Φ w ∈ cone2 B U (lieLocus 𝔩 τ₀) := by
  obtain ⟨s, hs, τ, hτ, hRepresentation⟩ := hx
  obtain ⟨-, hWitnessExists, -⟩ := locus_structure_properties g 𝔩 τ₀ hN
  obtain ⟨witness, hws, hWitnessEq⟩ := hWitnessExists τ hτ
  have hWitnessSpec := exists_holomorphic_locus_chart g 𝔩 τ witness
  rw [hws, hWitnessEq] at hWitnessSpec
  obtain ⟨D, Φ, hC⟩ := hWitnessSpec
  obtain ⟨-, hinj⟩ := chart_pullback_and_cone_immersion g M 𝒯 hL (lieLocus 𝔩 τ₀) τ (hFinMod 𝔩 τ₀) D Φ (fun _ h => h.1) hC
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hC.op 0 hC.zero
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  set r := min r₁ ‖s‖ with hr
  have hr0 : 0 < r := lt_min hr₁ hs0
  set Ψ : (Fin (hFinMod 𝔩 τ₀ + 1) → ℂ) → LayeredIndex g M ⊕ κ → ℂ :=
    fun w i => (s + w 0) ^ B i * U i (Φ (Fin.tail w)) with hΨ
  have htail : ∀ w ∈ Metric.ball (0 : Fin (hFinMod 𝔩 τ₀ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hball
    rw [mem_ball_zero_iff] at hw ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_)
      (lt_of_lt_of_le hw (min_le_left _ _))
    exact norm_le_pi_norm w i.succ
  have hShiftNeZero : ∀ w ∈ Metric.ball (0 : Fin (hFinMod 𝔩 τ₀ + 1) → ℂ) r, s + w 0 ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff] at hw
    have h0 : w 0 = -s := by linear_combination h
    have : ‖w 0‖ < ‖s‖ := lt_of_le_of_lt (norm_le_pi_norm w 0) (lt_of_lt_of_le hw (min_le_right _ _))
    rw [h0, norm_neg] at this
    exact lt_irrefl _ this
  have hdiff : DifferentiableOn ℂ Ψ (Metric.ball 0 r) := by
    have hT : Differentiable ℂ (fun w : Fin (hFinMod 𝔩 τ₀ + 1) → ℂ => Fin.tail w) :=
      differentiable_pi.2 fun j => differentiable_apply j.succ
    refine differentiableOn_pi.2 fun i => ?_
    refine (((differentiable_const s).add (differentiable_apply 0)).pow (B i)).differentiableOn.mul ?_
    exact (differentiableOn_comp_chart hC (hU i).holomorphic).comp hT.differentiableOn htail
  refine ⟨Ψ, r, hr0, ?_, hdiff, ?_, ?_⟩
  · funext i
    have h0 : Fin.tail (0 : Fin (hFinMod 𝔩 τ₀ + 1) → ℂ) = 0 := rfl
    simp only [hΨ, h0, hC.val, hRepresentation, Pi.zero_apply, add_zero]
  · let π : (LayeredIndex g M ⊕ κ → ℂ) →L[ℂ] (LayeredIndex g M → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have hcomp : (fun w : Fin (hFinMod 𝔩 τ₀ + 1) → ℂ => (s + w 0) • thetaConstantAtLevel M (Φ (Fin.tail w))) = π ∘ Ψ := by
      funext w j
      simp [π, hΨ, hB, hULeft, smul_eq_mul]
    have hPsiDeriv : HasFDerivAt Ψ (fderiv ℂ Ψ 0) 0 :=
      (hdiff.differentiableAt (Metric.ball_mem_nhds 0 hr0)).hasFDerivAt
    have h := hinj s hs
    rw [hcomp, (π.hasFDerivAt.comp 0 hPsiDeriv).fderiv, ContinuousLinearMap.coe_comp] at h
    exact h.of_comp
  · intro w hw
    refine ⟨s + w 0, hShiftNeZero w hw, Φ (Fin.tail w), ?_, fun i => rfl⟩
    rw [← hC.commutant_bound_of_pow_sub]
    exact ⟨_, htail w hw, rfl⟩

theorem mem_cone_of_prod_ne_zero (hF : AlgebraicLocusFromLocalCharts) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hL : GradingRep g M 𝒯) {𝔩 : Lie g} {τ₀ : CoordinateFamily g}
    (hN : TorsionMatrixCompatibility 𝔩 τ₀) (hΔ : AdmissibleSubgroup M (lieLocus 𝔩 τ₀) Δ) {κ : Type} [Fintype κ] (b : κ → ℕ) (u : κ → CoordinateFamily g → ℂ)
    (hu : ∀ i, IsRestrictedBoundedForm (lieLocus 𝔩 τ₀) Δ M (b i) (u i)) : ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ
      (cone2 (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => thetaConstantAtLevel M τ i) u) (lieLocus 𝔩 τ₀))),
      (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) →
        x ∈ cone2 (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => thetaConstantAtLevel M τ i) u) (lieLocus 𝔩 τ₀) := by
  intro x hx ⟨T, hT, hProdNeZero7⟩
  set B : LayeredIndex g M ⊕ κ → ℕ := Sum.elim (fun _ => 1) b
  set U : LayeredIndex g M ⊕ κ → CoordinateFamily g → ℂ := Sum.elim (fun i τ => thetaConstantAtLevel M τ i) u
  have hU : ∀ i, IsRestrictedBoundedForm (lieLocus 𝔩 τ₀) Δ M (B i) (U i) := by
    rintro (j | i)
    exacts [restricted_of_isBoundedThetaForm (fun _ h => h.1) (coordinate_isModularForm hL j), hu i]
  have hB : ∀ j, B (.inl j) = 1 := fun _ => rfl
  have hULeft : ∀ j τ, U (.inl j) τ = thetaConstantAtLevel M τ j := fun _ _ => rfl
  have hAux := exists_algebraic_relation hL hN hΔ B U hU
  have hh : ∀ y : LayeredIndex g M ⊕ κ → ℂ, eval y (∏ i ∈ T, X (.inl i)) = ∏ i ∈ T, y (.inl i) := by
    intro y
    simp [map_prod]
  refine hF (LayeredIndex g M ⊕ κ) _ (∏ i ∈ T, X (.inl i)) (hFinMod 𝔩 τ₀ + 1) (cone2 B U (lieLocus 𝔩 τ₀)) hAux.1 rfl
    hAux.2 ?_ ?_ x hx (by rwa [hh])
  · intro y hy hyT
    rw [hh] at hyT
    exact mem_of_mem_closure_of_prod_ne_zero hL hN B U hU hB hULeft hΔ T hT y hy hyT
  · intro y hy _
    exact exists_holomorphic_injective_parametrization hL hN B U hU hB hULeft y hy

end Siegel4.commonModelFieldGenerator
