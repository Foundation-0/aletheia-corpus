/- Reading edition
Collects monotonicity of the c-reduced condition and bounds on imaginary entries by the
trace, then derives a level structure statement from the action axioms and auxiliary index
inputs.
-/

import P.Siegel.R.ReductionAndMetricComparisonStatements

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace ReducedLevelBounds

theorem reduced_mono2 {g : ℕ} {c c' : ℝ} {τ : CoordinateFamily g} (h : IsReduced3 c τ) (hc : c' ≤ c) (hc' : 0 ≤ c') :
    IsReduced3 c' τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hy : ∀ i, 0 ≤ (τ i i).im := fun i => hc'.trans (hc.trans (h2 i))
  refine ⟨h1, fun i => hc.trans (h2 i), fun i j => ?_, fun m => ?_, h5⟩
  · exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h3 i j)
  · have : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hc this).trans (h4 m)

theorem abs_im_le_div {g : ℕ} {c : ℝ} {τ : CoordinateFamily g} (h : IsReduced3 c τ) (hc : 0 < c) (a b : Fin g) :
    |(τ a b).im| ≤ imaginaryTrace τ / c := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  have k : (τ a a).im ≤ imaginaryTrace τ :=
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (h2 i)) (Finset.mem_univ a)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h3 a b).trans k

theorem abs_block_entry_le {g : ℕ} (S : Matrix (Fin g) (Fin g) ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |S a b| ≤ B)
    (i j : Fin g ⊕ Fin g) : |empty2 S i j| ≤ B := by
  rcases i with a | a <;> rcases j with b | b <;> simp [empty2, hB, h]

end ReducedLevelBounds

open ReducedLevelBounds in
theorem reduced_level_structure_exists (hGramBounds : GramDeterminantBounds) (hBoundInput7 : placesFour) (hAuxIndex : SecondAuxIndex) : growthProp := by
  intro g M 𝒯 hlv
  obtain ⟨hLevel, -, c, c', η, hEtaPos, hEtaBound, -, hBaseLe, -, hbase⟩ := hlv
  have hc0 : 0 < c := hEtaPos.trans_le hEtaBound
  obtain ⟨C, δ, hδ, hDecay⟩ := hbase.decay
  obtain ⟨c'', hDoublePrime, hS⟩ := hBoundInput7 g c hc0
  set N : ℕ := 4 ^ g with hN
  set K0 : ℝ := Real.log (C / δ ^ N) with hK0
  set K1 : ℝ := (1 + |K0|) / δ with hK1
  have hKOnePos : 0 < K1 := by positivity
  refine ⟨c, K1 + 1 / c'' + K1 / c, hc0, fun τ hτ T hT Y hY hineq => ?_⟩
  obtain ⟨γ, hγ⟩ := hBaseLe τ hτ
  set σ := act2 γ.1 τ with hσ
  have hσ' : IsReduced3 c' σ := reduced_mono2 hγ hEtaBound hEtaPos.le
  obtain ⟨⟨i₀, hi₀⟩, hIZeroBound, hIZeroSpec⟩ := hDecay σ hσ'
  obtain ⟨π, ζ, hζ, hZetaSpec, hmono⟩ := hbase.mono γ
  obtain ⟨s, -, hScaleEq⟩ := hmono τ hτ
  have hPermScale : ∀ i, thetaConstantAtLevel M σ (π i) = s * ζ i * thetaConstantAtLevel M τ i := hScaleEq
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (by positivity)
  have hn : ‖thetaConstantAtLevel M σ‖ ≤ ‖s‖ * ‖thetaConstantAtLevel M τ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have e : thetaConstantAtLevel M σ j = s * ζ (π.symm j) * thetaConstantAtLevel M τ (π.symm j) := by
      rw [← hScaleEq, Equiv.apply_symm_apply]
    rw [e, norm_mul, norm_mul, hζ1, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (thetaConstantAtLevel M τ) _) (norm_nonneg _)
  have hNormScale : ‖ratIndicator M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ N * ‖ratIndicator M T τ‖ := by
    simp only [ratIndicator, Finset.prod_map, Equiv.toEmbedding_apply]
    rw [norm_prod, norm_prod]
    simp only [hPermScale, norm_mul, hζ1, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hbase.card T hT]
  have hd := hIZeroSpec _ (hZetaSpec T hT)
  have hDeltaLe : δ ≤ ‖thetaConstantAtLevel M σ‖ := hi₀.trans (norm_le_pi_norm (thetaConstantAtLevel M σ) i₀)
  have hC : 0 < C := hδ.trans_le (hi₀.trans (hIZeroBound i₀))
  set t := imaginaryTrace σ with ht
  have hTraceIm : (∑ i, (σ i i).im) = t := rfl
  rw [hTraceIm] at hd
  have e1 : Real.exp (-Y) * δ ^ N ≤ C * Real.exp (-(δ * t)) := by
    have k1_2 : δ ^ N ≤ (‖s‖ * ‖thetaConstantAtLevel M τ‖) ^ N := pow_le_pow_left₀ hδ.le (hDeltaLe.trans hn) N
    have k2 : Real.exp (-Y) * (‖s‖ * ‖thetaConstantAtLevel M τ‖) ^ N ≤ ‖ratIndicator M (T.map π.toEmbedding) σ‖ := by
      rw [hNormScale]
      have k := mul_le_mul_of_nonneg_left hineq (pow_nonneg (norm_nonneg s) N)
      calc Real.exp (-Y) * (‖s‖ * ‖thetaConstantAtLevel M τ‖) ^ N = ‖s‖ ^ N * (Real.exp (-Y) * ‖thetaConstantAtLevel M τ‖ ^ N) := by ring
        _ ≤ ‖s‖ ^ N * ‖ratIndicator M T τ‖ := k
    calc Real.exp (-Y) * δ ^ N ≤ Real.exp (-Y) * (‖s‖ * ‖thetaConstantAtLevel M τ‖) ^ N :=
          mul_le_mul_of_nonneg_left k1_2 (Real.exp_pos _).le
      _ ≤ _ := k2
      _ ≤ _ := hd
  have e2 : Real.exp (δ * t - Y) * δ ^ N ≤ C := by
    have k := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (δ * t)).le
    have x1 : Real.exp (δ * t - Y) = Real.exp (-Y) * Real.exp (δ * t) := by
      rw [← Real.exp_add]; ring_nf
    have hExpCancel : C * Real.exp (-(δ * t)) * Real.exp (δ * t) = C := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [x1]
    calc Real.exp (-Y) * Real.exp (δ * t) * δ ^ N = Real.exp (-Y) * δ ^ N * Real.exp (δ * t) := by ring
      _ ≤ C * Real.exp (-(δ * t)) * Real.exp (δ * t) := k
      _ = C := hExpCancel
  have hExpLe : Real.exp (δ * t - Y) ≤ C / δ ^ N := by
    rw [le_div_iff₀ (by positivity)]
    exact e2
  have hLinLe : δ * t - Y ≤ K0 := by
    have := Real.log_le_log (Real.exp_pos _) hExpLe
    rwa [Real.log_exp] at this
  have htY : t ≤ K1 * (1 + Y) := by
    rw [hK1, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have := le_abs_self K0
    nlinarith [abs_nonneg K0]
  refine ⟨γ, hγ, ?_, fun i j => ?_⟩
  · have : 0 ≤ (1 / c'' + K1 / c) * (1 + Y) := by positivity
    nlinarith
  · obtain ⟨-, hS2⟩ := hS σ hγ
    have k1_2 : |(hcLe2 σ + empty2 (σ.map im)) i j| ≤ 1 / c'' := by
      rw [le_div_iff₀ hDoublePrime, mul_comm]
      exact hS2 i j
    have k2 : |empty2 (σ.map im) i j| ≤ t / c :=
      abs_block_entry_le _ (div_nonneg (Finset.sum_nonneg fun k _ => hc0.le.trans (hγ.2.1 k)) hc0.le)
        (fun a b => by rw [Matrix.map_apply]; exact abs_im_le_div hγ hc0 a b) i j
    have hTriangle : |hcLe2 σ i j| ≤ |(hcLe2 σ + empty2 (σ.map im)) i j| + |empty2 (σ.map im) i j| := by
      have := abs_sub (hcLe2 σ i j + empty2 (σ.map im) i j) (empty2 (σ.map im) i j)
      simp only [Matrix.add_apply] at this ⊢
      simpa using this
    have hDivLe : t / c ≤ K1 / c * (1 + Y) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0]
      exact htY
    have hInvLe : 1 / c'' ≤ 1 / c'' * (1 + Y) := le_mul_of_one_le_right (by positivity) (by linarith)
    have hProdNonneg : 0 ≤ K1 * (1 + Y) := by positivity
    nlinarith

end Siegel2
