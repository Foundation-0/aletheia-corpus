import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
import ZilberPink.Siegel.WeaklySpecial.SymplecticAction
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
import ZilberPink.Siegel.WeaklySpecial.LocalFiniteness
import ZilberPink.Siegel.WeaklySpecial.ThetaTransformation
import ZilberPink.Siegel.WeaklySpecial.HolomorphicChart
import ZilberPink.Siegel.WeaklySpecial.ConeIrreducible
import ZilberPink.Siegel.WeaklySpecial.ConeImmersion
import ZilberPink.Siegel.WeaklySpecial.Properness

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.FillCriterion
open Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem aForm_one_thetaNull {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hL : Lvl g M 𝒯) (j : LevelCharacteristic g M) :
    IsThetaLikeForm M 1 (fun τ => thetaNull₂ M τ j) := by
  simpa [eval_X] using (A2_holds g M 𝒯 hL).2.2.2.2.2.2.2 1 (X j) (isHomogeneous_X ℂ j)

private theorem act_inv_act (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : act (γ⁻¹).1 (act γ.1 τ) = τ := by
  obtain ⟨h1, h2, h3, h4⟩ := L2_holds g
  have hmul : toQ (γ⁻¹).1 * toQ γ.1 = 1 := by
    have h : (γ⁻¹).1 * γ.1 = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]
      rfl
    have hm := Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℚ)
    simp only [Int.coe_castRingHom] at hm
    unfold toQ
    rw [← hm, h, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [h1, h1, ← ((h4 _ (h2 γ).1).2 τ hτ).2.2 _ (h2 γ⁻¹).1, hmul, (h3 τ).1]

private theorem mem_of_mem_closure {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hL : Lvl g M 𝒯)
    {𝔩 : Lie g} {τ₀ : Pt g} (hN : Nor 𝔩 τ₀) {κ : Type} [Fintype κ] (B : LevelCharacteristic g M ⊕ κ → ℕ)
    (U : LevelCharacteristic g M ⊕ κ → Pt g → ℂ) (hU : ∀ i, IsThetaLikeForm M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (hU1 : ∀ j τ, U (.inl j) τ = thetaNull₂ M τ j) (T : Finset (LevelCharacteristic g M)) (hT : T ∈ 𝒯)
    (x : LevelCharacteristic g M ⊕ κ → ℂ) (hx : x ∈ closure (cone B U (ws 𝔩 τ₀)))
    (hxT : ∏ i ∈ T, x (.inl i) ≠ 0) : x ∈ cone B U (ws 𝔩 τ₀) := by
  obtain ⟨hstab, -, -, hnz, -, -, -, -⟩ := A2_holds g M 𝒯 hL
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hb⟩ := hL
    exact hb.card T hT
  have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hcard]; positivity)
  set N := 4 ^ g
  set p : ℝ := ‖∏ i ∈ T, x (.inl i)‖
  set ε : ℝ := p / (2 * (‖fun j => x (.inl j)‖ ^ N + 1))
  have hp : 0 < p := norm_pos_iff.2 hxT
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKs, hK, hKT⟩ := properOffBoundary_holds g M 𝒯 hL ε hε
  obtain ⟨xs, hxsA, hxs⟩ := mem_closure_iff_seq_limit.1 hx
  choose s hs τ hτ hxsτ using hxsA
  let F : (LevelCharacteristic g M ⊕ κ → ℂ) → ℝ := fun z => ‖∏ i ∈ T, z (.inl i)‖ - ε * ‖fun j => z (.inl j)‖ ^ N
  have hFc : Continuous F := by fun_prop
  have hFx : 0 < F x := by
    have hq : 0 ≤ ‖fun j => x (.inl j)‖ ^ N := by positivity
    have h2 : ε * ‖fun j => x (.inl j)‖ ^ N ≤ p / 2 := by
      rw [show ε * ‖fun j => x (.inl j)‖ ^ N =
          p / 2 * (‖fun j => x (.inl j)‖ ^ N / (‖fun j => x (.inl j)‖ ^ N + 1)) by
        simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    show 0 < p - ε * _
    linarith
  have hev : ∀ᶠ n in atTop, 0 < F (xs n) := (hFc.tendsto x |>.comp hxs).eventually_const_lt hFx
  have hloc : ∀ n, 0 < F (xs n) → ∃ γ ∈ stab g M, ∃ τ' ∈ K, τ n = act γ.1 τ' := by
    intro n hn
    have hrow : (fun j => xs n (.inl j)) = s n • thetaNull₂ M (τ n) := by
      funext j
      simp [hxsτ n (.inl j), hB, hU1]
    have hprod : ∏ i ∈ T, xs n (.inl i) = s n ^ N * chi M T (τ n) := by
      simp only [hxsτ, hB, hU1, pow_one, chi]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hsn : 0 < ‖s n‖ ^ N := by
      have := hs n
      positivity
    have hF : F (xs n) = ‖s n‖ ^ N * (‖chi M T (τ n)‖ - ε * ‖thetaNull₂ M (τ n)‖ ^ N) := by
      show ‖∏ i ∈ T, xs n (.inl i)‖ - ε * ‖fun j => xs n (.inl j)‖ ^ N = _
      rw [hprod, hrow, norm_smul, norm_mul, norm_pow, mul_pow]
      ring
    have := pos_of_mul_pos_right (hF ▸ hn) hsn.le
    exact hKT T hT (τ n) (hτ n).1 (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  choose γ hγ τ' hτ'K hττ' using fun n => hloc (n + N₀) (hN₀ _ (Nat.le_add_left _ _))
  have : FirstCountableTopology (Pt g) := UniformSpace.firstCountableTopology (Fin g → Fin g → ℂ)
  obtain ⟨τ'', hτ''K, φ, hφ, hlim⟩ := hK.tendsto_subseq hτ'K
  have hτ''s := hKs hτ''K
  have hpar : ∀ n, ∃ c : ℂ, c ≠ 0 ∧ thetaNull₂ M (τ (n + N₀)) = c • thetaNull₂ M (τ' n) := by
    intro n
    rw [hττ' n]
    exact (hstab (γ n)).1 (hγ n) (τ' n) (hKs (hτ'K n))
  choose c hc hcpar using hpar
  set t : ℕ → ℂ := fun n => s (n + N₀) * c n
  have hrep : ∀ n i, xs (n + N₀) i = t n ^ B i * U i (τ' n) := by
    intro n i
    rw [hxsτ, (hU i).inv (τ' n) (hKs (hτ'K n)) (τ (n + N₀)) (hτ _).1 (c n) (hcpar n), mul_pow]
    ring
  have hUlim : ∀ i, Tendsto (fun n => U i (τ' (φ n))) atTop (𝓝 (U i τ'')) := fun i =>
    ((hU i).hol.continuousOn τ'' hτ''s).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKs (hτ'K _)⟩)
  have hxs' : Tendsto (fun n => xs (φ n + N₀)) atTop (𝓝 x) :=
    hxs.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hnz τ'' hτ''s)
  have hden : Tendsto (fun n => thetaNull₂ M (τ' (φ n)) j) atTop (𝓝 (thetaNull₂ M τ'' j)) := by
    simpa [hU1] using hUlim (.inl j)
  have ht : Tendsto (fun n => t (φ n)) atTop (𝓝 (x (.inl j) / thetaNull₂ M τ'' j)) := by
    refine ((tendsto_pi_nhds.1 hxs' (.inl j)).div hden hj).congr' ?_
    filter_upwards [hden.eventually_ne hj] with n hn
    show xs (φ n + N₀) (.inl j) / thetaNull₂ M (τ' (φ n)) j = t (φ n)
    rw [hrep, hB, hU1, pow_one, mul_div_assoc, div_self hn, mul_one]
  set σ := x (.inl j) / thetaNull₂ M τ'' j
  have hxσ : ∀ i, x i = σ ^ B i * U i τ'' := fun i =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hxs' i)
      (((ht.pow (B i)).mul (hUlim i)).congr fun n => (hrep (φ n) i).symm)
  have hσ : σ ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hTne
    exact hxT (Finset.prod_eq_zero hi (by rw [hxσ, h0, hB]; simp))
  have hmem : ∀ n, τ' n ∈ orb (stab g M) (ws 𝔩 τ₀) := fun n =>
    ⟨(γ n)⁻¹, inv_mem (hγ n), τ (n + N₀), hτ _, by rw [hττ' n, act_inv_act _ (hKs (hτ'K n))]⟩
  have hcl : τ'' ∈ closure (orb (stab g M) (ws 𝔩 τ₀)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hmem (φ n))
  obtain ⟨δ, hδ, ρ, hρ, hρe⟩ := ((translatesLocallyFinite_holds g 𝔩 τ₀ hN).2 (stab g M)).1 τ'' hτ''s hcl
  obtain ⟨d, hd, hdpar⟩ := (hstab δ).1 hδ ρ hρ.1
  refine ⟨σ * d, mul_ne_zero hσ hd, ρ, hρ, fun i => ?_⟩
  rw [hxσ i, hρe, (hU i).inv ρ hρ.1 (act δ.1 ρ) (hρe ▸ hτ''s) d hdpar, mul_pow, mul_assoc]

private theorem exists_immersion {M : ℕ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hL : Lvl g M 𝒯)
    {𝔩 : Lie g} {τ₀ : Pt g} (hN : Nor 𝔩 τ₀) {κ : Type} [Fintype κ] (B : LevelCharacteristic g M ⊕ κ → ℕ)
    (U : LevelCharacteristic g M ⊕ κ → Pt g → ℂ) (hU : ∀ i, IsThetaLikeForm M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (hU1 : ∀ j τ, U (.inl j) τ = thetaNull₂ M τ j) (x : LevelCharacteristic g M ⊕ κ → ℂ)
    (hx : x ∈ cone B U (ws 𝔩 τ₀)) :
    ∃ (Φ : (Fin (md 𝔩 τ₀ + 1) → ℂ) → LevelCharacteristic g M ⊕ κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin (md 𝔩 τ₀ + 1) → ℂ) r, Φ w ∈ cone B U (ws 𝔩 τ₀) := by
  obtain ⟨s, hs, τ, hτ, hxτ⟩ := hx
  obtain ⟨-, hL9, -⟩ := L9_holds g 𝔩 τ₀ hN
  obtain ⟨hNτ, hws, hmd⟩ := hL9 τ hτ
  have comp_eq_chart := exists_holomorphicChart_weaklySpecial g 𝔩 τ hNτ
  rw [hws, hmd] at comp_eq_chart
  obtain ⟨D, Φ, hC⟩ := comp_eq_chart
  obtain ⟨hhol, hinj⟩ := coneMap_isImmersion g M 𝒯 hL (ws 𝔩 τ₀) τ (md 𝔩 τ₀) D Φ (fun _ h => h.1) hC
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hC.op 0 hC.zero
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  set r := min r₁ ‖s‖ with hr
  have hr0 : 0 < r := lt_min hr₁ hs0
  set Ψ : (Fin (md 𝔩 τ₀ + 1) → ℂ) → LevelCharacteristic g M ⊕ κ → ℂ :=
    fun w i => (s + w 0) ^ B i * U i (Φ (Fin.tail w)) with hΨ
  have htail : ∀ w ∈ Metric.ball (0 : Fin (md 𝔩 τ₀ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hball
    rw [mem_ball_zero_iff] at hw ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_)
      (lt_of_lt_of_le hw (min_le_left _ _))
    exact norm_le_pi_norm w i.succ
  have hscal : ∀ w ∈ Metric.ball (0 : Fin (md 𝔩 τ₀ + 1) → ℂ) r, s + w 0 ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff] at hw
    have h0 : w 0 = -s := by linear_combination h
    have : ‖w 0‖ < ‖s‖ := lt_of_le_of_lt (norm_le_pi_norm w 0) (lt_of_lt_of_le hw (min_le_right _ _))
    rw [h0, norm_neg] at this
    exact lt_irrefl _ this
  have hdiff : DifferentiableOn ℂ Ψ (Metric.ball 0 r) := by
    have hT : Differentiable ℂ (fun w : Fin (md 𝔩 τ₀ + 1) → ℂ => Fin.tail w) :=
      differentiable_pi.2 fun j => differentiable_apply j.succ
    refine differentiableOn_pi.2 fun i => ?_
    refine (((differentiable_const s).add (differentiable_apply 0)).pow (B i)).differentiableOn.mul ?_
    exact (hhol (U i) (hU i).hol).comp hT.differentiableOn htail
  refine ⟨Ψ, r, hr0, ?_, hdiff, ?_, ?_⟩
  · funext i
    have h0 : Fin.tail (0 : Fin (md 𝔩 τ₀ + 1) → ℂ) = 0 := rfl
    simp only [hΨ, h0, hC.val, hxτ, Pi.zero_apply, add_zero]
  · let π : (LevelCharacteristic g M ⊕ κ → ℂ) →L[ℂ] (LevelCharacteristic g M → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have hcomp : (fun w : Fin (md 𝔩 τ₀ + 1) → ℂ => (s + w 0) • thetaNull₂ M (Φ (Fin.tail w))) = π ∘ Ψ := by
      funext w j
      simp [π, hΨ, hB, hU1, smul_eq_mul]
    have hΨ0 : HasFDerivAt Ψ (fderiv ℂ Ψ 0) 0 :=
      (hdiff.differentiableAt (Metric.ball_mem_nhds 0 hr0)).hasFDerivAt
    have h := hinj s hs
    rw [hcomp, (π.hasFDerivAt.comp 0 hΨ0).fderiv, ContinuousLinearMap.coe_comp] at h
    exact h.of_comp
  · intro w hw
    refine ⟨s + w 0, hscal w hw, Φ (Fin.tail w), ?_, fun i => rfl⟩
    rw [← hC.img]
    exact ⟨_, htail w hw, rfl⟩

theorem cone_of_fill (hF : ImmersedSubsetFillsVariety) : ConeFillsClosure := by
  intro g M 𝒯 hL 𝔩 τ₀ hN κ _ b u hu
  dsimp only
  intro x hx ⟨T, hT, hxT⟩
  set B : LevelCharacteristic g M ⊕ κ → ℕ := Sum.elim (fun _ => 1) b
  set U : LevelCharacteristic g M ⊕ κ → Pt g → ℂ := Sum.elim (fun i τ => thetaNull₂ M τ i) u
  have hU : ∀ i, IsThetaLikeForm M (B i) (U i) := by
    rintro (j | i)
    exacts [aForm_one_thetaNull hL j, hu i]
  have hB : ∀ j, B (.inl j) = 1 := fun _ => rfl
  have hU1 : ∀ j τ, U (.inl j) τ = thetaNull₂ M τ j := fun _ _ => rfl
  have hA7 := cone_vanishingIdeal_isPrime g M 𝒯 hL 𝔩 τ₀ hN (LevelCharacteristic g M ⊕ κ) B U hU
  have hh : ∀ y : LevelCharacteristic g M ⊕ κ → ℂ, eval y (∏ i ∈ T, X (.inl i)) = ∏ i ∈ T, y (.inl i) := by
    intro y
    simp [map_prod]
  refine hF (LevelCharacteristic g M ⊕ κ) _ (∏ i ∈ T, X (.inl i)) (md 𝔩 τ₀ + 1) (cone B U (ws 𝔩 τ₀)) hA7.1 rfl
    hA7.2 ?_ ?_ x hx (by rwa [hh])
  · intro y hy hyT
    rw [hh] at hyT
    exact mem_of_mem_closure hL hN B U hU hB hU1 T hT y hy hyT
  · intro y hy _
    exact exists_immersion hL hN B U hU hB hU1 y hy

end SiegelZilberPink.FillCriterion
