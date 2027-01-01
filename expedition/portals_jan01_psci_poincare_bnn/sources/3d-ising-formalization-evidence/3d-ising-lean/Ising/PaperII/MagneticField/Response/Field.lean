import Ising.PaperII.MagneticField.Correlations.Main
import Ising.Shared.Criticality.PlusStates.Pressure
import Ising.PaperII.Pressure.LeeYang.Limit
import Ising.PaperII.MagneticField.Response.Response

/-!
# Stage P2H, part 5: analytic leftovers in the limit

Audit entries S5.40 (`sections/05-zero-field.tex`, lines 423-426), S6.48, S6.49, S6.61
(`sections/06-magnetic-field.tex`, lines 366-380 and 440) and X8.01 (`sections/08-conclusions.tex`,
lines 49-50) of Paper II.

* `ψ_{3D}(y, h) = pressure (fun _ ↦ K) h`, `y = e^{-4K} = exAE_y K`, `K ≥ 0`; the magnetization
  `m(y, h) = ∂_h ψ_{3D}(y, h)` is the library's `exAG_mag K h` (a `deriv`; it is a genuine
  derivative for `h ≠ 0`).
* `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` is the library's `exAG_AisoB y ξ` (equal to `exAF_Aiso`,
  `exAG_Aiso_eq`); `ξ₀ = (1 - y)/4 = exAE_d K`, `w = sech² h = 1/cosh² h`, `u = tanh h`,
  `ξ = ξ₀ w`.
* The spontaneous magnetization `m_sp` is `spontaneousMagnetization K`.
* `p2H_outEdges Λ`: the edges of `ℤ³` that join a site of `Λ` to its exterior, as pairs
  `(x, z)`, `x ∈ Λ`, `z ∉ Λ`; `p2H_ZplusE Λ K h`: the partition function of `Λ` with plus boundary
  conditions, written with these edges (it is the library's `plusMagZ`, `p2H_ZplusE_eq`).
* The truncated pressure `ψ^{[N]}(y, h)` is the library's `exAP_psiSeries N K h`.

The file starts with the link between the complex-fugacity function `p2H_resp` of part 3 and stage
E's finite-volume magnetization (`p2H_resp_real`).
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The complex magnetization at real fields -/

/-- The function `1 - 2 t Q_V'/(V Q_V)` of (eq:response-positive) at `t = e^{-2h}`, `h` real, is
the magnetization per spin `∂_h ψ_V(y, h)` of the torus (`05`, lines 147-148). -/
theorem p2H_resp_real (L : ℕ) [NeZero L] (K h : ℝ) :
    p2H_resp L K (Real.exp (-2 * h) : ℝ) = (p2E_mag L K h : ℂ) ∧
      HasDerivAt (p2E_psi L K) (p2E_mag L K h) h := by
  refine ⟨?_, p2E_hasDerivAt_psi L K h⟩
  have h1 : ∀ (P : ℝ[X]) (x : ℝ),
      (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
    intro P x
    rw [eval_map_algebraMap, ← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  rw [p2H_resp, p2H_QC, derivative_map, h1, h1, p2E_mag_eq_logDeriv]
  push_cast
  ring

/-! ### Audit S5.40: from free to plus boundary conditions -/

/-- The edges of `ℤ³` joining a site of `Λ` to its exterior: the pairs `(x, z)` with `x ∈ Λ` and
`z ∉ Λ` a nearest neighbour of `x`. -/
def p2H_outEdges (Λ : Finset Site) : Finset (Σ _ : Site, Site) :=
  Λ.sigma fun x ↦ bubbleNbrs x \ Λ

/-- The partition function of `Λ` with plus boundary conditions in the field `h`: the edges of
`Λ` and the edges joining `Λ` to its exterior interact with coupling `K`, and the exterior spins
are `+1`; the configuration is given by its set `S ⊆ Λ` of minus spins. -/
def p2H_ZplusE (Λ : Finset Site) (K h : ℝ) : ℝ :=
  ∑ S ∈ Λ.powerset, Real.exp (∑ b ∈ bonds Λ, K * spin S b.1 * spin S (b.1 + unitVec b.2) +
    ∑ e ∈ p2H_outEdges Λ, K * spin S e.1 * 1 + h * ∑ x ∈ Λ, spin S x)

/-- The sum of `f(x)` over the edges `(x, z)` from `Λ` to its exterior: every site `x` occurs
`adcsNExt Λ x` times, the number of its neighbours outside `Λ`. -/
theorem p2H_outEdges_sum (Λ : Finset Site) (f : Site → ℝ) :
    ∑ e ∈ p2H_outEdges Λ, f e.1 = ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) * f x := by
  rw [p2H_outEdges, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ∑ _z ∈ bubbleNbrs x \ Λ, f x = _
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The weight of a configuration with plus boundary conditions: the free-boundary weight times
the factor of the edges to the exterior. -/
theorem p2H_ZplusE_eq_sum (Λ : Finset Site) (K h : ℝ) :
    p2H_ZplusE Λ K h = ∑ S ∈ Λ.powerset,
      Real.exp (K * ∑ e ∈ p2H_outEdges Λ, spin S e.1) * boltzmann Λ (fun _ ↦ K) h S := by
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [boltzmann, ← Real.exp_add]
  congr 1
  simp only [mul_one]
  rw [← Finset.mul_sum]
  ring

/-- The partition function with plus boundary conditions is the library's `plusMagZ`. -/
theorem p2H_ZplusE_eq (Λ : Finset Site) (K h : ℝ) : p2H_ZplusE Λ K h = plusMagZ K h Λ := by
  rw [p2H_ZplusE_eq_sum, plusMagZ, siteField_partition]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [plusMag_boltzmann_eq_siteField, add_comm, siteField_weight_add, p2H_outEdges_sum Λ (spin S),
    Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [adcsPlusField, mul_assoc]

/-- Counting the half-edges at the sites of `Λ`: `#(edges to the exterior) + 2 #(edges of Λ) =
6 |Λ|`. -/
theorem p2H_outEdges_card_add (Λ : Finset Site) :
    (p2H_outEdges Λ).card + 2 * (bonds Λ).card = 6 * Λ.card := by
  have h1 : (p2H_outEdges Λ).card = ∑ x ∈ Λ, adcsNExt Λ x := by
    rw [p2H_outEdges, Finset.card_sigma]
    rfl
  have h2 : (bonds Λ).card =
      ∑ x ∈ Λ, (Finset.univ.filter fun d : Fin 3 ↦ x + unitVec d ∈ Λ).card := by
    rw [bonds, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_filter]
  have h3 : (bonds Λ).card =
      ∑ x ∈ Λ, (Finset.univ.filter fun d : Fin 3 ↦ x - unitVec d ∈ Λ).card := by
    have h4 : (bonds Λ).card = ((Λ ×ˢ Finset.univ).filter
        fun b : Site × Fin 3 ↦ b.1 - unitVec b.2 ∈ Λ).card := by
      rw [bonds]
      refine Finset.card_nbij' (fun b ↦ (b.1 + unitVec b.2, b.2)) (fun b ↦ (b.1 - unitVec b.2, b.2))
        ?_ ?_ ?_ ?_
      · rintro ⟨x, d⟩ hb
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, and_true,
          Set.mem_ofPred_eq] at hb ⊢
        exact ⟨hb.2, by rw [add_sub_cancel_right]; exact hb.1⟩
      · rintro ⟨x, d⟩ hb
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, and_true,
          Set.mem_ofPred_eq] at hb ⊢
        exact ⟨hb.2, by rw [sub_add_cancel]; exact hb.1⟩
      · rintro ⟨x, d⟩ _
        simp
      · rintro ⟨x, d⟩ _
        simp
    rw [h4, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_filter]
  have h5 : ∀ x ∈ Λ, adcsNExt Λ x + ((Finset.univ.filter fun d : Fin 3 ↦ x + unitVec d ∈ Λ).card +
      (Finset.univ.filter fun d : Fin 3 ↦ x - unitVec d ∈ Λ).card) = 6 := by
    intro x _
    have h6 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
      (fun d : Fin 3 ↦ x + unitVec d ∈ Λ)
    have h7 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
      (fun d : Fin 3 ↦ x - unitVec d ∈ Λ)
    rw [Finset.card_univ, Fintype.card_fin] at h6 h7
    rw [quickEvalHt_adcsNExt_eq]
    omega
  calc (p2H_outEdges Λ).card + 2 * (bonds Λ).card
      = ∑ x ∈ Λ, (adcsNExt Λ x + ((Finset.univ.filter fun d : Fin 3 ↦ x + unitVec d ∈ Λ).card +
          (Finset.univ.filter fun d : Fin 3 ↦ x - unitVec d ∈ Λ).card)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h1, ← h2, ← h3]
        ring
    _ = 6 * Λ.card := by
        rw [Finset.sum_congr rfl h5, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Audit S5.40, the count** (`05`, line 424): `6L²` edges join the cube of side `L` to its
exterior (`L ≥ 1`; for `L = 0` both sides are zero). -/
theorem p2H_outEdges_card (L : ℕ) : (p2H_outEdges (box fun _ ↦ L)).card = 6 * L ^ 2 := by
  have h := p2H_outEdges_card_add (box fun _ ↦ L)
  have h2 : (box fun _ ↦ L).card = L ^ 3 := by
    rw [card_box_eq_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [card_bonds_box, h2] at h
  simp only [Fin.sum_univ_three, Fin.prod_univ_three] at h
  rcases L with _ | L
  · simpa using h
  · simp at h
    nlinarith

/-- For an arbitrary finite region and every real `K`, the edges to the exterior change the
logarithm of the partition function by at most `|K|` times their number. -/
theorem p2H_plus_free_log (Λ : Finset Site) (K h : ℝ) :
    |Real.log (p2H_ZplusE Λ K h) - Real.log (partitionFn Λ (fun _ ↦ K) h)| ≤
      |K| * (p2H_outEdges Λ).card := by
  have hZ : 0 < partitionFn Λ (fun _ ↦ K) h :=
    Finset.sum_pos (fun S _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩
  set N : ℝ := |K| * (p2H_outEdges Λ).card with hN
  have hb : ∀ S : Finset Site, |K * ∑ e ∈ p2H_outEdges Λ, spin S e.1| ≤ N := by
    intro S
    rw [abs_mul, hN]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ e ∈ p2H_outEdges Λ, |spin S e.1| ≤ ∑ _e ∈ p2H_outEdges Λ, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          unfold spin
          split_ifs <;> simp
      _ = (p2H_outEdges Λ).card := by simp
  have hup : p2H_ZplusE Λ K h ≤ Real.exp N * partitionFn Λ (fun _ ↦ K) h := by
    rw [p2H_ZplusE_eq_sum, partitionFn, Finset.mul_sum]
    exact Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (abs_le.1 (hb S)).2) (Real.exp_pos _).le
  have hlow : Real.exp (-N) * partitionFn Λ (fun _ ↦ K) h ≤ p2H_ZplusE Λ K h := by
    rw [p2H_ZplusE_eq_sum, partitionFn, Finset.mul_sum]
    exact Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (abs_le.1 (hb S)).1) (Real.exp_pos _).le
  have hZ1 : 0 < p2H_ZplusE Λ K h := (mul_pos (Real.exp_pos _) hZ).trans_le hlow
  have h1 := Real.log_le_log hZ1 hup
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) hZ) hlow
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **Audit S5.40** (`05`, lines 423-426). For the cube of side `L ≥ 1`, every real `h` and every
real `K` (with `|K|`; the paper has `K ≥ 0`), passing from free to plus boundary conditions changes
the pressure by at most `6K/L`. -/
theorem p2H_plus_free (L : ℕ) (hL : 1 ≤ L) (K h : ℝ) :
    1 / (L : ℝ) ^ 3 * |Real.log (p2H_ZplusE (box fun _ ↦ L) K h) -
      Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) h)| ≤ 6 * |K| / L := by
  have hL0 : 0 < (L : ℝ) := Nat.cast_pos.2 hL
  have h1 := p2H_plus_free_log (box fun _ ↦ L) K h
  rw [p2H_outEdges_card] at h1
  calc _ ≤ 1 / (L : ℝ) ^ 3 * (|K| * ((6 * L ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 6 * |K| / L := by
        push_cast
        field_simp

/-- **"The limit is unchanged by the choice of free or plus boundary conditions"**
(`05`, lines 412-413 and 425-426): for every real `K` and `h` the pressures of the cube of side
`L` with free and with plus boundary conditions both tend to `ψ_{3D}`, and the bound `6|K|/L`
tends to zero. -/
theorem p2H_plus_free_limit (K h : ℝ) :
    Tendsto (fun L : ℕ ↦ 6 * |K| / (L : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun L : ℕ ↦ Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) h) / (L : ℝ) ^ 3)
        atTop (𝓝 (pressure (fun _ ↦ K) h)) ∧
      Tendsto (fun L : ℕ ↦ Real.log (p2H_ZplusE (box fun _ ↦ L) K h) / (L : ℝ) ^ 3)
        atTop (𝓝 (pressure (fun _ ↦ K) h)) := by
  have h1 : Tendsto (fun L : ℕ ↦ 6 * |K| / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hc : Tendsto (fun L : ℕ ↦ (fun _ ↦ L : Fin 3 → ℕ)) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop (b 0 + b 1 + b 2)] with L hL i
    fin_cases i
    · change b 0 ≤ L
      omega
    · change b 1 ≤ L
      omega
    · change b 2 ≤ L
      omega
  have h2 : Tendsto (fun L : ℕ ↦ Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) h) /
      (L : ℝ) ^ 3) atTop (𝓝 (pressure (fun _ ↦ K) h)) := by
    refine ((tendsto_pressure (fun _ ↦ K) h).comp hc).congr fun L ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  refine ⟨h1, h2, ?_⟩
  have h3 : Tendsto (fun L : ℕ ↦ (Real.log (p2H_ZplusE (box fun _ ↦ L) K h) -
      Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) h)) / (L : ℝ) ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 1] with L hL
    have h4 := p2H_plus_free L hL K h
    rwa [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 3),
      div_eq_inv_mul, ← one_div]
  have h4 := h2.add h3
  rw [add_zero] at h4
  refine h4.congr fun L ↦ ?_
  rw [← add_div]
  congr 1
  ring

/-! ### Audit S6.48: the magnetization on both sides of zero field -/

/-- The magnetization `m(y, h) = ∂_h ψ_{3D}(y, h)` is odd in the field. -/
theorem p2H_mag_neg (K h : ℝ) : exAG_mag K (-h) = -exAG_mag K h := by
  have h1 : (fun h' : ℝ ↦ pressure (fun _ ↦ K) (-h')) = fun h' : ℝ ↦ pressure (fun _ ↦ K) h' :=
    funext fun h' ↦ pressure_neg_field (fun _ ↦ K) h'
  have h2 := deriv_comp_neg (fun h' : ℝ ↦ pressure (fun _ ↦ K) h') h
  rw [h1] at h2
  change deriv (fun h' : ℝ ↦ pressure (fun _ ↦ K) h') (-h) =
    -deriv (fun h' : ℝ ↦ pressure (fun _ ↦ K) h') h
  rw [h2, neg_neg]

/-- For `h ≠ 0`, `w = sech² h` lies in `(0, 1)`. -/
theorem p2H_sech_mem (h : ℝ) (hh : h ≠ 0) :
    0 < 1 / Real.cosh h ^ 2 ∧ 1 / Real.cosh h ^ 2 < 1 := by
  have hc : 1 < Real.cosh h := Real.one_lt_cosh.2 hh
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  nlinarith

/-- **Audit S6.48, (eq:magnetization).** For `K ≥ 0` and every real `h ≠ 0` (positive or
negative), the series `𝓑(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n` converges at `ξ = ξ₀ sech² h`, the pressure
is differentiable at `h`, and `m(y, h) = ∂_h ψ_{3D}(y, h) = u [1 + 2 𝓑(ξ, y)]`, `u = tanh h`. -/
theorem p2H_magnetization (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : h ≠ 0) :
    (Summable fun n : ℕ ↦ (exAE_d K * (1 / Real.cosh h ^ 2)) ^ (n + 1) *
        aeval (exAE_y K) (exAE_B (n + 1))) ∧
      HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h) (exAG_mag K h) h ∧
      exAG_mag K h = Real.tanh h *
        (1 + 2 * exAG_AisoB (exAE_y K) (exAE_d K * (1 / Real.cosh h ^ 2))) := by
  obtain ⟨hx0, hx1⟩ := p2H_sech_mem h hh
  obtain ⟨hB1, hB2, -, -⟩ := exAG_resolventB K hK _ hx0.le hx1
  refine ⟨hB1.summable, (p2E_pressure_differentiableAt K hK h hh).hasDerivAt, ?_⟩
  have hpos : ∀ h : ℝ, 0 < h → exAG_mag K h = Real.tanh h *
      (1 + 2 * exAG_AisoB (exAE_y K) (exAE_d K * (1 / Real.cosh h ^ 2))) := by
    intro h hh
    obtain ⟨hx0, hx1⟩ := p2H_sech_mem h hh.ne'
    have h1 := (exAG_resolventB K hK _ hx0.le hx1).2.1
    rw [(exAP_main_J57 K hK h hh).2.1, ← h1.tsum_eq, tsum_mul_left]
    ring
  rcases lt_or_gt_of_ne hh with hneg | hp
  · have h1 := hpos (-h) (by linarith)
    rw [p2H_mag_neg, Real.tanh_neg, Real.cosh_neg] at h1
    linarith
  · exact hpos h hp

/-! ### Audit S6.49: the susceptibility at nonzero field -/

/-- For `0 < y < 1` the function `𝓑(·, y)` is differentiable at `ξ` with `|ξ| < ξ₀`, and
`∂_ξ 𝓑(ξ, y) = Σ_{n ≥ 1} n B_n(y) ξ^{n-1}`. -/
theorem p2H_hasDerivAt_AisoB (K : ℝ) (hK : 0 < K) (ξ : ℝ) (hξ : |ξ| < exAE_d K) :
    (Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ξ ^ n * aeval (exAE_y K) (exAE_B (n + 1))) ∧
      HasDerivAt (exAG_AisoB (exAE_y K))
        (∑' n : ℕ, ((n : ℝ) + 1) * ξ ^ n * aeval (exAE_y K) (exAE_B (n + 1))) ξ := by
  have hd : 0 < exAE_d K := (abs_nonneg ξ).trans_lt hξ
  obtain ⟨r, hr1, hr2⟩ := exists_between hξ
  have hr0 : 0 ≤ r := (abs_nonneg ξ).trans hr1.le
  have hb : ∀ n : ℕ, |aeval (exAE_y K) (exAE_B (n + 1))| * exAE_d K ^ (n + 1) ≤ 1 / 2 := by
    intro n
    have h1 := exAF_M_mem_Icc K hK.le (n + 1)
    rw [exAG_M_eq K (n + 1) (by omega)] at h1
    have h2 : 0 < exAE_d K ^ (n + 1) := pow_pos hd _
    rw [← abs_of_pos h2, ← abs_mul, abs_le]
    constructor <;> nlinarith [h1.1, h1.2]
  have hterm : ∀ (n : ℕ) (x : ℝ), |x| ≤ r →
      ‖((n : ℝ) + 1) * x ^ n * aeval (exAE_y K) (exAE_B (n + 1))‖ ≤
        ((n : ℝ) + 1) * (r / exAE_d K) ^ n * (1 / (2 * exAE_d K)) := by
    intro n x hx
    have h1 : |aeval (exAE_y K) (exAE_B (n + 1))| ≤ 1 / 2 / exAE_d K ^ (n + 1) := by
      rw [le_div_iff₀ (pow_pos hd _)]
      exact hb n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (n : ℝ) + 1)]
    calc ((n : ℝ) + 1) * |x| ^ n * |aeval (exAE_y K) (exAE_B (n + 1))|
        ≤ ((n : ℝ) + 1) * r ^ n * (1 / 2 / exAE_d K ^ (n + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n)
            (by positivity)) h1 (abs_nonneg _) (by positivity)
      _ = _ := by
          rw [div_pow, pow_succ]
          field_simp
  have hq : ‖r / exAE_d K‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hd]
    exact hr2
  have hu : Summable fun n : ℕ ↦
      ((n : ℝ) + 1) * (r / exAE_d K) ^ n * (1 / (2 * exAE_d K)) := by
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
      (summable_geometric_of_norm_lt_one hq)
    refine (h1.mul_right (1 / (2 * exAE_d K))).congr fun n ↦ ?_
    rw [pow_one]
    ring
  refine ⟨Summable.of_norm_bounded hu fun n ↦ hterm n ξ hr1.le, ?_⟩
  have hball : ∀ x : ℝ, x ∈ Metric.ball (0 : ℝ) r ↔ |x| < r := fun x ↦ by simp
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) r) (y₀ := 0)
    (g := fun (n : ℕ) (x : ℝ) ↦ x ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
    (g' := fun (n : ℕ) (x : ℝ) ↦ ((n : ℝ) + 1) * x ^ n * aeval (exAE_y K) (exAE_B (n + 1)))
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected (fun n x _ ↦ ?_)
    (fun n x hx ↦ hterm n x ((hball x).1 hx).le)
    ((hball 0).2 (by rw [abs_zero]; exact (abs_nonneg ξ).trans_lt hr1)) ?_ ((hball ξ).2 hr1)
  · have h1 := (hasDerivAt_pow (n + 1) x).mul_const (aeval (exAE_y K) (exAE_B (n + 1)))
    rw [Nat.add_sub_cancel] at h1
    push_cast at h1
    exact h1
  · simp

/-- Differentiation of `u [1 + 2 𝓑(ξ)]` in `h`, for any function `𝓑` differentiable at
`ξ = ξ₀ sech² h`: the result is `w [1 + 2 𝓑(ξ)] - 4 u² ξ 𝓑'(ξ)`. -/
theorem p2H_deriv_field_response (K : ℝ) (f : ℝ → ℝ) (f' h : ℝ)
    (hf : HasDerivAt f f' (exAE_d K * (1 / Real.cosh h ^ 2))) :
    HasDerivAt (fun h : ℝ ↦ Real.tanh h * (1 + 2 * f (exAE_d K * (1 / Real.cosh h ^ 2))))
      (1 / Real.cosh h ^ 2 * (1 + 2 * f (exAE_d K * (1 / Real.cosh h ^ 2))) -
        4 * Real.tanh h ^ 2 * (exAE_d K * (1 / Real.cosh h ^ 2)) * f') h := by
  have h1 : HasDerivAt (fun h' : ℝ ↦ exAE_d K * (1 / Real.cosh h' ^ 2))
      (-2 * Real.tanh h * (exAE_d K * (1 / Real.cosh h ^ 2))) h := by
    have h2 := p2E_hasDerivAt_xi K h
    simp only [div_eq_mul_one_div (exAE_d K)] at h2
    exact h2
  have h3 := p2E_hasDerivAt_comp f _ _ _ _ h hf h1 rfl
  refine ((p2E_hasDerivAt_tanh h).fun_mul ((h3.const_mul 2).const_add 1)).congr_deriv ?_
  ring

/-- **Audit S6.49, (eq:magnetic-susceptibility).** For `0 < y < 1` (`K > 0`) and every real
`h ≠ 0`, with `w = sech² h`, `u = tanh h`, `ξ = ξ₀ w`:
`∂_h m(y, h) = w [1 + 2 𝓑(ξ, y)] - 4 u² ξ ∂_ξ 𝓑(ξ, y)`; both derivatives exist. -/
theorem p2H_susceptibility (K : ℝ) (hK : 0 < K) (h : ℝ) (hh : h ≠ 0) :
    DifferentiableAt ℝ (exAG_AisoB (exAE_y K)) (exAE_d K * (1 / Real.cosh h ^ 2)) ∧
      HasDerivAt (exAG_mag K)
        (1 / Real.cosh h ^ 2 *
            (1 + 2 * exAG_AisoB (exAE_y K) (exAE_d K * (1 / Real.cosh h ^ 2))) -
          4 * Real.tanh h ^ 2 * (exAE_d K * (1 / Real.cosh h ^ 2)) *
            deriv (exAG_AisoB (exAE_y K)) (exAE_d K * (1 / Real.cosh h ^ 2))) h := by
  obtain ⟨hx0, hx1⟩ := p2H_sech_mem h hh
  have hd : 0 < exAE_d K := by
    have h1 : exAE_y K < 1 := by
      rw [exAE_y, Real.exp_lt_one_iff]
      linarith
    rw [exAE_d]
    linarith
  have hξ : |exAE_d K * (1 / Real.cosh h ^ 2)| < exAE_d K := by
    rw [abs_of_pos (mul_pos hd hx0)]
    exact mul_lt_of_lt_one_right hd hx1
  have hB := (p2H_hasDerivAt_AisoB K hK _ hξ).2
  refine ⟨hB.differentiableAt, ?_⟩
  refine (p2H_deriv_field_response K _ _ h hB.differentiableAt.hasDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hh] with h' hh'
  exact (p2H_magnetization K hK.le h' hh').2.2

/-- **The case `y = 1`** (`06`, lines 382-383): `m(1, h) = u` and `∂_h m(1, h) = w` for every real
`h`; the formula of (eq:magnetic-susceptibility) holds there as well because `ξ = 0`. -/
theorem p2H_susceptibility_zero_coupling (h : ℝ) :
    exAG_mag 0 h = Real.tanh h ∧ HasDerivAt (exAG_mag 0) (1 / Real.cosh h ^ 2) h ∧
      1 / Real.cosh h ^ 2 *
            (1 + 2 * exAG_AisoB (exAE_y 0) (exAE_d 0 * (1 / Real.cosh h ^ 2))) -
          4 * Real.tanh h ^ 2 * (exAE_d 0 * (1 / Real.cosh h ^ 2)) *
            deriv (exAG_AisoB (exAE_y 0)) (exAE_d 0 * (1 / Real.cosh h ^ 2)) =
        1 / Real.cosh h ^ 2 := by
  have hd : exAE_d 0 = 0 := exAG_d_zero
  have hA : exAG_AisoB (exAE_y 0) 0 = 0 := by
    rw [exAG_AisoB]
    simp
  have hfun : (fun h' : ℝ ↦ pressure (fun _ ↦ (0 : ℝ)) h') =
      fun h' : ℝ ↦ Real.log (2 * Real.cosh h') := funext exAP_main_J54.2.1.2
  have hm : exAG_mag 0 = Real.tanh := by
    funext h
    change deriv (fun h' : ℝ ↦ pressure (fun _ ↦ (0 : ℝ)) h') h = _
    rw [hfun]
    have hc := Real.cosh_pos h
    have h1 := ((Real.hasDerivAt_cosh h).const_mul 2).log (by positivity)
    rw [h1.deriv, Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [hm]
  refine ⟨rfl, p2E_hasDerivAt_tanh h, ?_⟩
  rw [hd, zero_mul, hA]
  ring

/-! ### Audit S6.61: the limit from negative fields -/

/-- **Audit S6.61** (`06`, line 440): `m(y, h) → -m_sp(y)` as `h ↑ 0` through negative fields, for
`K ≥ 0`; the limit from positive fields is `m_sp(y)`. -/
theorem p2H_mag_limit_neg (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (exAG_mag K) (𝓝[<] 0) (𝓝 (-spontaneousMagnetization K)) ∧
      Tendsto (exAG_mag K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
  have h1 := exAG_mag_tendsto K hK
  refine ⟨?_, h1⟩
  have h2 : Tendsto (fun h : ℝ ↦ -h) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h3 := (continuous_neg (G := ℝ)).tendsto 0
      rw [neg_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact neg_pos.2 (Set.mem_Iio.1 hh)
  refine (h1.comp h2).neg.congr fun h ↦ ?_
  rw [Function.comp_apply, p2H_mag_neg, neg_neg]

/-! ### Audit X8.01: the truncations of the pressure series -/

/-- **Audit X8.01** (`08`, lines 49-50). Every finite truncation `ψ^{[N]}(y, ·)` of the pressure
series is even and real analytic in `h` (at every real `h`, in particular near zero), and its
derivative at `h = 0` is zero; for every real `K`. -/
theorem p2H_truncation (N : ℕ) (K : ℝ) :
    (∀ h : ℝ, exAP_psiSeries N K (-h) = exAP_psiSeries N K h) ∧
      (∀ h : ℝ, AnalyticAt ℝ (exAP_psiSeries N K) h) ∧
      HasDerivAt (exAP_psiSeries N K) 0 0 := by
  have heven : ∀ h : ℝ, exAP_psiSeries N K (-h) = exAP_psiSeries N K h := by
    intro h
    rw [exAP_psiSeries, exAP_psiSeries, Real.cosh_neg]
  have han : ∀ h : ℝ, AnalyticAt ℝ (exAP_psiSeries N K) h := by
    intro h
    have hc : AnalyticAt ℝ Real.cosh h := Real.analyticAt_cosh
    have hcpos := Real.cosh_pos h
    have h1 : AnalyticAt ℝ (fun h : ℝ ↦ Real.log (2 * Real.cosh h)) h :=
      (analyticAt_const.mul hc).log (mul_pos two_pos hcpos)
    have h2 : AnalyticAt ℝ (fun h : ℝ ↦ exAE_d K / Real.cosh h ^ 2) h :=
      analyticAt_const.div (hc.pow 2) (pow_ne_zero 2 hcpos.ne')
    have h3 : AnalyticAt ℝ (fun h : ℝ ↦ ∑ n ∈ Finset.range N,
        aeval (exAE_y K) (exAE_B (n + 1)) / (n + 1) * (exAE_d K / Real.cosh h ^ 2) ^ (n + 1)) h :=
      Finset.analyticAt_fun_sum _ fun n _ ↦ analyticAt_const.mul (h2.pow (n + 1))
    exact (analyticAt_const.add h1).sub h3
  refine ⟨heven, han, ?_⟩
  have h1 := (han 0).differentiableAt.hasDerivAt
  have h2 := deriv_comp_neg (exAP_psiSeries N K) 0
  rw [show (fun h ↦ exAP_psiSeries N K (-h)) = exAP_psiSeries N K from funext heven,
    neg_zero] at h2
  have h3 : deriv (exAP_psiSeries N K) 0 = 0 := by linarith
  rwa [h3] at h1

end

end Ising3D
