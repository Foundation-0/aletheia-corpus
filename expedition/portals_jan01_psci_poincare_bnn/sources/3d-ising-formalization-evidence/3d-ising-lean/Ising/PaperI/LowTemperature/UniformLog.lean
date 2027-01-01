import Ising.Shared.LowTemperature.Extensions.Log
import Ising.Shared.LowTemperature.Analysis.ZeroFree

/-!
# The partition polynomial `Ξ_L` on the polydisc of radius `e^{-20}`

The Dobrushin argument of `LowTAnZeroFree` has room to spare: on the closed polydisc
`|q|, |u| ≤ e^{-20}` the bond weights (square roots of `q`, `u`) are at most `e^{-10}`, and
Dobrushin's criterion with maximal degree `Δ = 81` and parameter `α = 1/328` still holds, since
`81² e^{-10} e^{1/4} ≤ 1/2`. Hence `Ξ_L` has no zero there, for every `L`.

Consequently the Cauchy bound `|[q^a u^b] log Ξ_L| e^{-20(a + b)} ≤ 3 L³` of `LowTAnLogCoeff`
holds, the formal logarithm converges absolutely on the open polydisc of radius `e^{-20}`, its sum
`ℓ_L = lowTX_ell L` is holomorphic there, and `exp ℓ_L = Ξ_L` on that polydisc: the identity
holds at the real points, where `ℓ_L` is the real logarithm of `Ξ_L ≥ 1`, and extends to the
polydisc by the identity theorem for holomorphic functions.
-/

open Filter Topology

namespace Ising3D

/-- `e^{10} ≥ 20000`. -/
theorem combR_lowTU_exp_ten : (20000 : ℝ) ≤ Real.exp 10 := by
  have h := Real.exp_one_gt_d9
  have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h10]
  calc (20000 : ℝ) ≤ 2.7 ^ 10 := by norm_num
    _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith) 10

/-- `e^{1/4} ≤ 4/3`. -/
theorem combR_lowTU_exp_quarter : Real.exp (1 / 4) ≤ 4 / 3 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- The Dobrushin bound `b = e^{-10} e^{α (Δ + 1)} ≤ 1/15000` for `Δ = 81`, `α = 1/328`. -/
theorem combR_lowTU_b_le :
    Real.exp (-10) * Real.exp ((1 / 328 : ℝ) * ((81 : ℕ) + 1)) ≤ 1 / 15000 := by
  have h10 : Real.exp (-10) ≤ 1 / 20000 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) combR_lowTU_exp_ten
  have hq : Real.exp ((1 / 328 : ℝ) * ((81 : ℕ) + 1)) = Real.exp (1 / 4) := by
    congr 1
    norm_num
  rw [hq]
  calc Real.exp (-10) * Real.exp (1 / 4) ≤ (1 / 20000) * (4 / 3) :=
        mul_le_mul h10 combR_lowTU_exp_quarter (Real.exp_pos _).le (by norm_num)
    _ = 1 / 15000 := by norm_num

/-- **Zero-free polydisc of radius `e^{-20}`.** For every `L` and every `(q, u)` with
`|q|, |u| ≤ e^{-20}`, `Ξ_L(q, u) ≠ 0`. -/
theorem combR_lowTU_Xi_ne_zero (L : ℕ) (z : ℂ × ℂ) (h1 : ‖z.1‖ ≤ Real.exp (-20))
    (h2 : ‖z.2‖ ≤ Real.exp (-20)) : MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) ≠ 0 := by
  classical
  set s₀ : ℂ := z.1 ^ (2⁻¹ : ℂ)
  set s₁ : ℂ := z.2 ^ (2⁻¹ : ℂ)
  have hs₀ : s₀ ^ 2 = z.1 := Complex.cpow_ofNat_inv_pow z.1 2
  have hs₁ : s₁ ^ 2 = z.2 := Complex.cpow_ofNat_inv_pow z.2 2
  have hsq : Real.exp (-20) = Real.exp (-10) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have hle : ∀ s : ℂ, ‖s ^ 2‖ ≤ Real.exp (-20) → ‖s‖ ≤ Real.exp (-10) := by
    intro s hs
    rw [norm_pow, hsq] at hs
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 hs
  have hb₀ : ‖s₀‖ ≤ Real.exp (-10) := hle s₀ (by rw [hs₀]; exact h1)
  have hb₁ : ‖s₁‖ ≤ Real.exp (-10) := hle s₁ (by rw [hs₁]; exact h2)
  set φ : Site × Fin 3 → ℂ := fun b ↦ if b.2 = 0 then s₀ else s₁ with hφ
  have hφb : ∀ b, ‖φ b‖ ≤ Real.exp (-10) := by
    intro b
    simp only [hφ]
    split_ifs
    · exact hb₀
    · exact hb₁
  -- the polynomial is the contour gas
  have hgas : MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) = lowTA_cXi L φ := by
    rw [lowTA_aeval_Xi, lowTA_cXi_eq]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [lowTA_prod_cut_dir (Finset.mem_powerset.1 hT), ← hs₀, ← hs₁, ← pow_mul, ← pow_mul,
      lowT_A, lowT_B, Nat.mul_div_cancel' (even_iff_two_dvd.1 (lowTA_bdry_card_even 0 T)),
      Nat.mul_div_cancel' (even_iff_two_dvd.1 ((lowTA_bdry_card_even 1 T).add
        (lowTA_bdry_card_even 2 T)))]
  rw [hgas]
  -- Dobrushin's criterion with `Δ = 81`, `α = 1/328`
  have hΔ : ∀ v ∈ lowTA_R L, ((lowTA_R L).filter (peierlsGraph.Adj v)).card ≤ 81 :=
    fun v _ ↦ peierlsGraph_degree_le v _ fun u hu ↦ (Finset.mem_filter.1 hu).2
  have hb := combR_lowTU_b_le
  have hpos : 0 ≤ Real.exp (-10) * Real.exp ((1 / 328 : ℝ) * ((81 : ℕ) + 1)) := by positivity
  have hcrit : ottPolymer_crit peierlsGraph (ottPolymer_trunc peierlsGraph (lowTA_act L φ))
      (lowTA_R L) (1 / 328) := by
    refine lowTA_crit_of_small peierlsGraph hΔ (ρ := Real.exp (-10)) (by norm_num)
      (Real.exp_pos (-10)).le ?_ ?_ _ ?_ ?_
    · push_cast
      push_cast at hb hpos
      nlinarith
    · have := Real.add_one_le_exp (1 / 328 : ℝ)
      nlinarith
    · intro γ _ hc
      rw [ottPolymer_trunc_of_connected hc, lowTA_act]
      split_ifs
      · rw [norm_prod]
        calc ∏ b ∈ γ, ‖φ b‖ ≤ ∏ _b ∈ γ, Real.exp (-10) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b _ ↦ hφb b
          _ = Real.exp (-10) ^ γ.card := Finset.prod_const _
      · rw [norm_zero]
        positivity
    · intro γ _ hc
      exact ottPolymer_trunc_of_not_connected hc
  exact ottPolymer_Xi_ne_zero peierlsGraph _ (by norm_num) hcrit (Finset.Subset.refl _)

/-- The zero-free hypothesis of `LowTAnLogCoeff` at the radius `e^{-20}`. -/
theorem combR_lowTU_zeroFree (L : ℕ) : ∀ z : ℂ × ℂ, ‖z.1‖ ≤ Real.exp (-20) →
    ‖z.2‖ ≤ Real.exp (-20) → MvPolynomial.aeval ![z.1, z.2] (lowT_Xi L) ≠ 0 :=
  fun z h1 h2 ↦ combR_lowTU_Xi_ne_zero L z h1 h2

/-- A point of the open polydisc of radius `r` lies in the closed polydisc of radius `θ r` for
some `0 ≤ θ < 1`. -/
theorem combR_lowTU_exists_theta {r : ℝ} {x : ℂ × ℂ} (hx : x ∈ lowTA_polydisc r) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ‖x.1‖ ≤ θ * r ∧ ‖x.2‖ ≤ θ * r := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hx.1
  refine ⟨max ‖x.1‖ ‖x.2‖ / r, div_nonneg (le_max_of_le_left (norm_nonneg _)) hr.le, ?_, ?_, ?_⟩
  · rw [div_lt_one hr]
    exact max_lt hx.1 hx.2
  · rw [div_mul_cancel₀ _ hr.ne']
    exact le_max_left _ _
  · rw [div_mul_cancel₀ _ hr.ne']
    exact le_max_right _ _

/-- The majorant `K θ^{|e|}` for a term with `|c| r^{|e|} ≤ K` at a point of the closed
polydisc of radius `θ r`. -/
theorem combR_lowTU_norm_term_le {c : ℂ} {e : Fin 2 →₀ ℕ} {r K : ℝ} (hr : 0 ≤ r)
    (hc : ‖c‖ * r ^ (e 0 + e 1) ≤ K) {θ : ℝ} (hθ0 : 0 ≤ θ) {x : ℂ × ℂ}
    (h1 : ‖x.1‖ ≤ θ * r) (h2 : ‖x.2‖ ≤ θ * r) :
    ‖c * x.1 ^ e 0 * x.2 ^ e 1‖ ≤ K * θ ^ e.degree := by
  rw [lowTA_norm_term, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have hp : ‖x.1‖ ^ e 0 * ‖x.2‖ ^ e 1 ≤ θ ^ (e 0 + e 1) * r ^ (e 0 + e 1) := by
    rw [← mul_pow, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
      (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)
  calc ‖c‖ * ‖x.1‖ ^ e 0 * ‖x.2‖ ^ e 1 = ‖c‖ * (‖x.1‖ ^ e 0 * ‖x.2‖ ^ e 1) := by ring
    _ ≤ ‖c‖ * (θ ^ (e 0 + e 1) * r ^ (e 0 + e 1)) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = (‖c‖ * r ^ (e 0 + e 1)) * θ ^ (e 0 + e 1) := by ring
    _ ≤ K * θ ^ (e 0 + e 1) := mul_le_mul_of_nonneg_right hc (by positivity)

/-- **`ℓ_L` is the sum of the formal logarithm** on the open polydisc of radius `e^{-20}`. -/
theorem combR_lowTU_DSOn_ell (L : ℕ) :
    lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) (lowT_logXi L)) (lowTX_ell L)
      (Real.exp (-20)) := by
  intro x hx
  obtain ⟨θ, hθ0, hθ1, h1, h2⟩ := combR_lowTU_exists_theta hx
  simp only [lowTX_coeff_map]
  have hs : Summable fun e : Fin 2 →₀ ℕ ↦
      ‖((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1‖ := by
    refine ((lowTA_summable_pow_degree θ hθ0 hθ1).mul_left (3 * (L : ℝ) ^ 3)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun e ↦
        combR_lowTU_norm_term_le (Real.exp_pos _).le ?_ hθ0 h1 h2
    rw [Complex.norm_ratCast]
    exact lowTA_abs_coeff_logXi_le L (Real.exp_pos _) (combR_lowTU_zeroFree L) e
  exact ⟨hs, hs.of_norm.hasSum⟩

/-- At real points `0 ≤ q, u < e^{-20}`, `exp ℓ_L(q, u) = Ξ_L(q, u)`. -/
theorem combR_lowTU_exp_ell_real (L : ℕ) (q u : ℝ) (hq0 : 0 ≤ q) (hu0 : 0 ≤ u)
    (hq : q < Real.exp (-20)) (hu : u < Real.exp (-20)) :
    Complex.exp (lowTX_ell L ((q : ℂ), (u : ℂ))) =
      MvPolynomial.aeval ![(q : ℂ), (u : ℂ)] (lowT_Xi L) := by
  have hsum := lowTA_hasSum_log_Xi L (Real.exp_pos _) (combR_lowTU_zeroFree L) q u hq0 hu0 hq hu
  have hξ : 0 < MvPolynomial.eval ![q, u] (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L)) := by
    rw [lowTA_eval_map_Xi]
    refine zero_lt_one.trans_le (lowTA_one_le_aeval_Xi L _ fun d ↦ ?_)
    fin_cases d
    · exact hq0
    · exact hu0
  have hell : lowTX_ell L ((q : ℂ), (u : ℂ)) = ((Real.log (MvPolynomial.eval ![q, u]
      (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L))) : ℝ) : ℂ) := by
    rw [← hsum.tsum_eq, lowTX_ell, Complex.ofReal_tsum]
    push_cast
    rfl
  have hX : MvPolynomial.aeval ![(q : ℂ), (u : ℂ)] (lowT_Xi L) =
      ((MvPolynomial.eval ![q, u] (MvPolynomial.map (Int.castRingHom ℝ) (lowT_Xi L)) : ℝ) :
        ℂ) := by
    rw [lowTA_eval_map_Xi]
    have hfun : ![(q : ℂ), (u : ℂ)] = (algebraMap ℝ ℂ) ∘ ![q, u] := by
      funext d
      fin_cases d <;> simp
    rw [hfun, MvPolynomial.aeval_algebraMap_apply, Complex.coe_algebraMap]
  rw [hell, hX, ← Complex.ofReal_exp, Real.exp_log hξ]

/-- **`ℓ_L` is a logarithm of `Ξ_L`** on the open polydisc of radius `e^{-20}`. -/
theorem combR_lowTU_exp_ell (L : ℕ) : ∀ x ∈ lowTA_polydisc (Real.exp (-20)),
    Complex.exp (lowTX_ell L x) = MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L) := by
  intro x hx
  have h := lowTX_eq_zero_of_real₂ (Real.exp_pos (-20))
    (h := fun y ↦ Complex.exp (lowTX_ell L y) - MvPolynomial.aeval ![y.1, y.2] (lowT_Xi L))
    ((lowTA_DSOn_analyticOnNhd (combR_lowTU_DSOn_ell L)).cexp.sub (lowTX_analytic_Xi L _))
    (fun s t hs0 hs ht0 ht ↦ sub_eq_zero.2 (combR_lowTU_exp_ell_real L s t hs0 ht0 hs ht)) x hx
  exact sub_eq_zero.1 h

end Ising3D
