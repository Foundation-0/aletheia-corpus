import ZilberPink.Siegel.AuxiliaryStatements

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace ThetaDecayReducedBound

theorem red_mono {g : ℕ} {c c' : ℝ} {τ : Pt g} (h : Reduced c τ) (hc : c' ≤ c) (hc' : 0 ≤ c') :
    Reduced c' τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hy : ∀ i, 0 ≤ (τ i i).im := fun i => hc'.trans (hc.trans (h2 i))
  refine ⟨h1, fun i => hc.trans (h2 i), fun i j => ?_, fun m => ?_, h5⟩
  · exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h3 i j)
  · have : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hc this).trans (h4 m)

theorem im_le {g : ℕ} {c : ℝ} {τ : Pt g} (h : Reduced c τ) (hc : 0 < c) (a b : Fin g) :
    |(τ a b).im| ≤ trIm τ / c := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  have k : (τ a a).im ≤ trIm τ :=
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (h2 i)) (Finset.mem_univ a)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h3 a b).trans k

theorem nil_le {g : ℕ} (S : Matrix (Fin g) (Fin g) ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |S a b| ≤ B)
    (i j : Fin g ⊕ Fin g) : |nil S i j| ≤ B := by
  rcases i with a | a <;> rcases j with b | b <;> simp [nil, hB, h]

end ThetaDecayReducedBound

open ThetaDecayReducedBound in
theorem thetaDecayBound_holds (_hL2 : L2) (hS4 : S4) (_hA2 : A2) : ThetaNullSizeBound := by
  intro g M 𝒯 hlv
  obtain ⟨hM0, -, c, c', η, hc'0, hc'c, -, hred, -, hbase⟩ := hlv
  have hc0 : 0 < c := hc'0.trans_le hc'c
  obtain ⟨C, δ, hδ, hdec⟩ := hbase.decay
  obtain ⟨c'', hc''0, hS⟩ := hS4 g c hc0
  set N : ℕ := 4 ^ g with hN
  set K0 : ℝ := Real.log (C / δ ^ N) with hK0
  set K1 : ℝ := (1 + |K0|) / δ with hK1
  have hK1p : 0 < K1 := by positivity
  refine ⟨c, K1 + 1 / c'' + K1 / c, hc0, fun τ hτ T hT Y hY hineq => ?_⟩
  obtain ⟨γ, hγ⟩ := hred τ hτ
  set σ := act γ.1 τ with hσ
  have hσ' : Reduced c' σ := red_mono hγ hc'c hc'0.le
  obtain ⟨⟨i₀, hi₀⟩, hCb, hdT⟩ := hdec σ hσ'
  obtain ⟨π, ζ, hζ, hπT, hmono⟩ := hbase.mono γ
  obtain ⟨s, -, hnul⟩ := hmono τ hτ
  have hnul' : ∀ i, thetaNull₂ M σ (π i) = s * ζ i * thetaNull₂ M τ i := hnul
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (by positivity)
  have hn : ‖thetaNull₂ M σ‖ ≤ ‖s‖ * ‖thetaNull₂ M τ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have e : thetaNull₂ M σ j = s * ζ (π.symm j) * thetaNull₂ M τ (π.symm j) := by
      rw [← hnul, Equiv.apply_symm_apply]
    rw [e, norm_mul, norm_mul, hζ1, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (thetaNull₂ M τ) _) (norm_nonneg _)
  have hchi : ‖chi M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ N * ‖chi M T τ‖ := by
    simp only [chi, Finset.prod_map, Equiv.toEmbedding_apply]
    rw [norm_prod, norm_prod]
    simp only [hnul', norm_mul, hζ1, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hbase.card T hT]
  have hd := hdT _ (hπT T hT)
  have hnσ : δ ≤ ‖thetaNull₂ M σ‖ := hi₀.trans (norm_le_pi_norm (thetaNull₂ M σ) i₀)
  have hC : 0 < C := hδ.trans_le (hi₀.trans (hCb i₀))
  set t := trIm σ with ht
  have hts : (∑ i, (σ i i).im) = t := rfl
  rw [hts] at hd
  have e1 : Real.exp (-Y) * δ ^ N ≤ C * Real.exp (-(δ * t)) := by
    have k1 : δ ^ N ≤ (‖s‖ * ‖thetaNull₂ M τ‖) ^ N := pow_le_pow_left₀ hδ.le (hnσ.trans hn) N
    have k2 : Real.exp (-Y) * (‖s‖ * ‖thetaNull₂ M τ‖) ^ N ≤ ‖chi M (T.map π.toEmbedding) σ‖ := by
      rw [hchi]
      have k := mul_le_mul_of_nonneg_left hineq (pow_nonneg (norm_nonneg s) N)
      calc Real.exp (-Y) * (‖s‖ * ‖thetaNull₂ M τ‖) ^ N = ‖s‖ ^ N * (Real.exp (-Y) * ‖thetaNull₂ M τ‖ ^ N) := by ring
        _ ≤ ‖s‖ ^ N * ‖chi M T τ‖ := k
    calc Real.exp (-Y) * δ ^ N ≤ Real.exp (-Y) * (‖s‖ * ‖thetaNull₂ M τ‖) ^ N :=
          mul_le_mul_of_nonneg_left k1 (Real.exp_pos _).le
      _ ≤ _ := k2
      _ ≤ _ := hd
  have e2 : Real.exp (δ * t - Y) * δ ^ N ≤ C := by
    have k := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (δ * t)).le
    have x1 : Real.exp (δ * t - Y) = Real.exp (-Y) * Real.exp (δ * t) := by
      rw [← Real.exp_add]; ring_nf
    have x2 : C * Real.exp (-(δ * t)) * Real.exp (δ * t) = C := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [x1]
    calc Real.exp (-Y) * Real.exp (δ * t) * δ ^ N = Real.exp (-Y) * δ ^ N * Real.exp (δ * t) := by ring
      _ ≤ C * Real.exp (-(δ * t)) * Real.exp (δ * t) := k
      _ = C := x2
  have e3 : Real.exp (δ * t - Y) ≤ C / δ ^ N := by
    rw [le_div_iff₀ (by positivity)]
    exact e2
  have e4 : δ * t - Y ≤ K0 := by
    have := Real.log_le_log (Real.exp_pos _) e3
    rwa [Real.log_exp] at this
  have htY : t ≤ K1 * (1 + Y) := by
    rw [hK1, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have := le_abs_self K0
    nlinarith [abs_nonneg K0]
  refine ⟨γ, hγ, ?_, fun i j => ?_⟩
  · have : 0 ≤ (1 / c'' + K1 / c) * (1 + Y) := by positivity
    nlinarith
  · obtain ⟨-, hS2⟩ := hS σ hγ
    have k1 : |(cx σ + nil (σ.map im)) i j| ≤ 1 / c'' := by
      rw [le_div_iff₀ hc''0, mul_comm]
      exact hS2 i j
    have k2 : |nil (σ.map im) i j| ≤ t / c :=
      nil_le _ (div_nonneg (Finset.sum_nonneg fun k _ => hc0.le.trans (hγ.2.1 k)) hc0.le)
        (fun a b => by rw [Matrix.map_apply]; exact im_le hγ hc0 a b) i j
    have k3 : |cx σ i j| ≤ |(cx σ + nil (σ.map im)) i j| + |nil (σ.map im) i j| := by
      have := abs_sub (cx σ i j + nil (σ.map im) i j) (nil (σ.map im) i j)
      simp only [Matrix.add_apply] at this ⊢
      simpa using this
    have k4 : t / c ≤ K1 / c * (1 + Y) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0]
      exact htY
    have k5 : 1 / c'' ≤ 1 / c'' * (1 + Y) := le_mul_of_one_le_right (by positivity) (by linarith)
    have k6 : 0 ≤ K1 * (1 + Y) := by positivity
    nlinarith

end SiegelZilberPink
