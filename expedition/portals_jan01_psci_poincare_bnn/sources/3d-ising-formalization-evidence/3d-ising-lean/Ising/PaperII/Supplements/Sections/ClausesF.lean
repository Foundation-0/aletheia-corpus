import Ising.PaperII.Pressure.Uniqueness.Torus
import Ising.PaperII.Arithmetic.Folding.Clauses
import Ising.PaperII.Arithmetic.Folding.Euler
import Ising.PaperII.Arithmetic.Folding.Fold
import Ising.PaperII.Arithmetic.Folding.Kummer
import Ising.PaperII.Supplements.Appendices.FurtherIdentities
import Ising.PaperII.Supplements.Sections.ClausesA
import Ising.PaperII.Supplements.Sections.ClausesC
import Ising.PaperII.Supplements.Sections.ClausesD

set_option autoImplicit false

/-!
# Paper II: clauses of sections 1-3 found by reading every sentence

Statements and proofs by the independent auditor of 2026-12-16, who compared every clause of the
paper with the library. Each docstring names the passage.
-/

open Filter Topology Polynomial
open scoped PowerSeries

namespace Ising3D

/-- (Section 1, l.27-33) "Reversing the field fixes `ξ = (1-y)t/(1+t)²` and changes the sign of `u =
tanh h`. ... At fixed `0 < y < 1`, `(1-y-4ξ) ∂_ξ u = -2u` (`h ≠ 0`), `u² = 1 - 4ξ/(1-y)`": for
the real functions of the field, on both branches. -/
theorem p2Y_field_reversal_real (y : ℝ) (hy1 : y < 1) :
    let ξ : ℝ → ℝ := fun h ↦ (1 - y) * Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) ^ 2
    (∀ h : ℝ, ξ (-h) = ξ h ∧ Real.tanh (-h) = -Real.tanh h ∧
      Real.tanh h ^ 2 = 1 - 4 * ξ h / (1 - y)) ∧
    ∀ h : ℝ, h ≠ 0 → ∃ u : ℝ → ℝ, (∀ᶠ h' in 𝓝 h, u (ξ h') = Real.tanh h') ∧
      ∃ d : ℝ, HasDerivAt u d (ξ h) ∧ (1 - y - 4 * ξ h) * d = -2 * Real.tanh h ∧
        ∀ᶠ x in 𝓝 (ξ h), u x ^ 2 = 1 - 4 * x / (1 - y) := by
  intro ξ
  have hc : 1 - y ≠ 0 := by linarith
  have hξ : ∀ h, 4 * ξ h / (1 - y) = 1 / Real.cosh h ^ 2 := fun h ↦ by
    rw [← exAG_sech_sq_exp]
    simp only [ξ]
    field_simp
  have hsq : ∀ h, Real.tanh h ^ 2 = 1 - 4 * ξ h / (1 - y) := fun h ↦ by
    rw [hξ, exAG_one_div_cosh_sq]
    ring
  refine ⟨fun h ↦ ⟨?_, Real.tanh_neg h, hsq h⟩, fun h hh ↦ ?_⟩
  · have h1 := hξ (-h)
    have h2 := hξ h
    rw [Real.cosh_neg, ← h2, div_left_inj₀ hc] at h1
    linarith
  have ht : Real.tanh h ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (by rwa [Ne, Real.sinh_eq_zero]) (Real.cosh_pos h).ne'
  have hcont : Continuous Real.tanh :=
    continuous_iff_continuousAt.2 fun x ↦ (p2E_hasDerivAt_tanh x).continuousAt
  have hpos : 0 < 1 - 4 * ξ h / (1 - y) := by
    rw [← hsq]
    positivity
  have hsign : SignType.sign (Real.tanh h) ≠ 0 := by simpa using ht
  set ε : ℝ := if 0 < Real.tanh h then 1 else -1 with hε
  have hε2 : ε ^ 2 = 1 := by rw [hε]; split_ifs <;> norm_num
  have hbr : ∀ᶠ h' in 𝓝 h, ε * Real.sqrt (1 - 4 * ξ h' / (1 - y)) = Real.tanh h' := by
    rcases lt_or_gt_of_ne ht with hn | hp
    · have he : ε = -1 := by rw [hε]; simp [hn.le]
      filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hn] with h' hh'
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_neg hh', he]
      ring
    · have he : ε = 1 := by rw [hε]; simp [hp]
      filter_upwards [continuousAt_const.eventually_lt hcont.continuousAt hp] with h' hh'
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_pos hh', he]
      ring
  have hval := hbr.self_of_nhds
  have hder : HasDerivAt (fun x : ℝ ↦ 1 - 4 * x / (1 - y)) (-(4 / (1 - y))) (ξ h) := by
    have := (((hasDerivAt_id (ξ h)).const_mul 4).div_const (1 - y)).const_sub 1
    simpa using this
  refine ⟨fun x ↦ ε * Real.sqrt (1 - 4 * x / (1 - y)), hbr, _,
    (hder.sqrt hpos.ne').const_mul ε, ?_, ?_⟩
  · have hs : Real.sqrt (1 - 4 * ξ h / (1 - y)) ^ 2 = 1 - 4 * ξ h / (1 - y) :=
      Real.sq_sqrt hpos.le
    have hs0 : Real.sqrt (1 - 4 * ξ h / (1 - y)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    rw [← hval]
    set r := Real.sqrt (1 - 4 * ξ h / (1 - y))
    have h3 : 1 - y - 4 * ξ h = (1 - y) * r ^ 2 := by rw [hs]; field_simp
    rw [h3]
    field_simp
    ring
  · have : ContinuousAt (fun x : ℝ ↦ 1 - 4 * x / (1 - y)) (ξ h) := hder.continuousAt
    filter_upwards [continuousAt_const.eventually_lt this hpos] with x hx
    rw [mul_pow, hε2, Real.sq_sqrt hx.le, one_mul]

/-- (Section 2, l.41-63, S2.04) "The partition function is then ...": the Boltzmann weight
`exp(-𝓗(σ)/(k_B T))` of the Hamiltonian (eq:model-hamiltonian) is `exp(K Σ σ_i σ_j + h Σ σ_i)`
with `K = J/(k_B T)`, `h = H/(k_B T)`. -/
theorem p2Y_boltzmann_hamiltonian (L : ℕ) [NeZero L] (J H kB T : ℝ) (hk : 0 < kB) (hT : 0 < T) :
    exAH_Z L (J / (kB * T)) (H / (kB * T)) = ∑ σ : InfraSite L → ℤˣ,
      Real.exp (-(-J * ∑ b : InfraSite L × Fin 3,
          ((σ b.1 : ℤ) : ℝ) * ((σ (b.1 + infraUnit L b.2) : ℤ) : ℝ) -
        H * ∑ x : InfraSite L, ((σ x : ℤ) : ℝ)) / (kB * T)) := by
  rw [p2Y_partition_spins]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  field_simp
  ring

/-- (Section 2, l.103-108, S2.11) "At fixed volume and temperature, the all-plus configuration
dominates as `h → +∞`. Its Boltzmann weight is `e^{V(3K+h)}`. Reversing `r` spins multiplies the
magnetic field factor by `e^{-2rh}`. ... reversing these spins cannot lower the exchange energy.
There are `binom(V, r)` choices of the `r` spins." -/
theorem p2Y_all_plus_dominates (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    (∀ h : ℝ, p2E_weight L K h ∅ = Real.exp ((L : ℝ) ^ 3 * (3 * K + h))) ∧
    (∀ (h : ℝ) (S : Finset (InfraSite L)), Real.exp (h * ∑ x, spin S x) =
      Real.exp (-2 * S.card * h) * Real.exp (h * ∑ x, spin (∅ : Finset (InfraSite L)) x)) ∧
    (∀ S : Finset (InfraSite L),
      K * ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) ≤
        K * ∑ b : InfraSite L × Fin 3, spin (∅ : Finset (InfraSite L)) b.1 *
          spin (∅ : Finset (InfraSite L)) (b.1 + infraUnit L b.2)) ∧
    (∀ r : ℕ, (Finset.univ.filter fun S : Finset (InfraSite L) ↦ S.card = r).card =
      (L ^ 3).choose r) ∧
    Tendsto (fun h : ℝ ↦ p2E_weight L K h ∅ / exAH_Z L K h) atTop (𝓝 1) := by
  have hw : ∀ h : ℝ, p2E_weight L K h ∅ = Real.exp ((L : ℝ) ^ 3 * (3 * K + h)) := fun h ↦ by
    rw [p2E_weight_eq_monomial]
    simp [exAH_torusBonds, mul_comm]
  refine ⟨hw, fun h S ↦ ?_, fun S ↦ ?_, fun r ↦ ?_, ?_⟩
  · rw [← Real.exp_add, exAH_pt_sum_site, exAH_pt_sum_site]
    congr 1
    simp
    ring
  · refine mul_le_mul_of_nonneg_left ?_ hK
    rw [exAH_pt_sum_pair, exAH_pt_sum_pair]
    simp
  · have h1 : (Finset.univ.filter fun S : Finset (InfraSite L) ↦ S.card = r) =
        Finset.powersetCard r Finset.univ := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, bulkModTwo_card_site]
  · have hlow : ∀ h : ℝ, ((1 + Real.exp (-2 * h)) ^ (L ^ 3))⁻¹ ≤
        p2E_weight L K h ∅ / exAH_Z L K h ∧ p2E_weight L K h ∅ / exAH_Z L K h ≤ 1 := fun h ↦ by
      obtain ⟨h1, h2⟩ := p2E_Q_bounds L K hK _ (Real.exp_pos (-2 * h)).le
      have h3 : p2E_weight L K h ∅ / exAH_Z L K h =
          ((exAH_QR L K).eval (Real.exp (-2 * h)))⁻¹ := by
        rw [hw, exAH_field_partition, mul_comm ((L : ℝ) ^ 3), ← div_div, div_self
          (Real.exp_pos _).ne', one_div]
      rw [h3]
      exact ⟨inv_anti₀ (by linarith) h2, inv_le_one_of_one_le₀ h1⟩
    have ht : Tendsto (fun h : ℝ ↦ Real.exp (-2 * h)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h4 : Tendsto (fun h : ℝ ↦ ((1 + Real.exp (-2 * h)) ^ (L ^ 3))⁻¹) atTop (𝓝 1) := by
      have := ((ht.const_add 1).pow (L ^ 3)).inv₀ (by simp)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds
      (fun h ↦ (hlow h).1) fun h ↦ (hlow h).2

/-- (Section 2, l.143-147, S2.16) "A spin configuration is completely specified by the set of
vertices carrying minus spins" -/
theorem p2Y_minus_set_bijective (L : ℕ) [NeZero L] :
    Function.Bijective (fun σ : InfraSite L → ℤˣ ↦ Finset.univ.filter fun i ↦ σ i = -1) ∧
      ∀ (σ : InfraSite L → ℤˣ) (i : InfraSite L),
        spin (Finset.univ.filter fun i ↦ σ i = -1) i = ((σ i : ℤ) : ℝ) := by
  refine ⟨⟨fun σ τ h ↦ ?_, fun S ↦ ⟨fun i ↦ if i ∈ S then -1 else 1, ?_⟩⟩, fun σ i ↦ ?_⟩
  · funext i
    have hi : σ i = -1 ↔ τ i = -1 := by simpa using Finset.ext_iff.1 h i
    rcases Int.units_eq_one_or (σ i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (τ i) with h2 | h2 <;> simp_all
  · ext i
    by_cases hi : i ∈ S <;> simp [hi]
  · rcases Int.units_eq_one_or (σ i) with h1 | h1 <;> simp [spin, h1]

/-- Summing the degrees of the vertices of `S` in a finite graph counts each edge inside `S` twice
and each edge with exactly one endpoint in `S` once. -/
theorem p2Y_aux_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, G.degree v = 2 * (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card +
      (G.edgeFinset.filter fun e ↦ (e.toFinset ∩ S).card = 1).card := by
  have h1 : ∀ v ∈ S, G.degree v = ∑ e ∈ G.edgeFinset, if v ∈ e.toFinset then 1 else 0 := by
    intro v _
    rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter,
      Finset.card_filter]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h2 : (∑ v ∈ S, if v ∈ e.toFinset then 1 else 0) = (e.toFinset ∩ S).card := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp [and_comm]
  have hc : e.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset he)
  have h3 : (e.toFinset ∩ S).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hc.le
  have h4 : e.toFinset ⊆ S ↔ (e.toFinset ∩ S).card = 2 := by
    rw [← Finset.inter_eq_left]
    refine ⟨fun h ↦ by rw [h, hc], fun h ↦ ?_⟩
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, hc])
  rw [h2]
  simp only [h4]
  interval_cases (e.toFinset ∩ S).card <;> simp

/-- (Section 2, l.153-161, S2.17) "Summing the degrees of the vertices in `S` counts each internal
edge twice and each edge of `∂_G S` once. Hence `6|S| = 2e_G(S) + |∂_G S|`. In particular, `|∂_G
S|` is even": for the edge set `E_G` of the nearest-neighbour graph of the cube. -/
theorem p2Y_degree_sum (L : ℕ) [NeZero L] (hL : 3 ≤ L) (S : Finset (InfraSite L)) :
    ∑ v ∈ S, (p2G_torusGraph L).degree v =
      2 * ((p2G_torusGraph L).edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card +
      ((p2G_torusGraph L).edgeFinset.filter fun e ↦ (e.toFinset ∩ S).card = 1).card ∧
    6 * S.card = 2 * ((p2G_torusGraph L).edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card +
      ((p2G_torusGraph L).edgeFinset.filter fun e ↦ (e.toFinset ∩ S).card = 1).card ∧
    Even ((p2G_torusGraph L).edgeFinset.filter fun e ↦ (e.toFinset ∩ S).card = 1).card := by
  have h := p2Y_aux_degree (p2G_torusGraph L) S
  refine ⟨h, ?_⟩
  rw [Finset.sum_congr rfl fun v _ ↦ p2G_torus_degree L hL v, Finset.sum_const, smul_eq_mul] at h
  refine ⟨by omega, ?_⟩
  rw [Nat.even_iff]
  omega

/-- (Section 2, l.166-170, S2.19) "The spins at the endpoints of an edge have opposite signs
precisely when the edge belongs to `∂_G S`. Hence `Σ σ_i σ_j = 3V - 2|∂_G S| = 3V - 4p_G(S)`"
(the first clause and the middle member). -/
theorem p2Y_opposite_spins (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    (∀ x y : InfraSite L, spin S x = -spin S y ↔ ¬(x ∈ S ↔ y ∈ S)) ∧
    ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) =
      3 * (L : ℝ) ^ 3 - 2 * ((Finset.univ : Finset (InfraSite L × Fin 3)).filter fun b ↦
        ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card ∧
    3 * (L : ℝ) ^ 3 - 2 * ((Finset.univ : Finset (InfraSite L × Fin 3)).filter fun b ↦
        ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card =
      3 * (L : ℝ) ^ 3 - 4 * ((3 * S.card - (exAH_torusBonds L S).card : ℕ) : ℝ) := by
  have h : 3 * (L : ℝ) ^ 3 - 2 * ((Finset.univ : Finset (InfraSite L × Fin 3)).filter fun b ↦
        ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card =
      3 * (L : ℝ) ^ 3 - 4 * ((3 * S.card - (exAH_torusBonds L S).card : ℕ) : ℝ) := by
    rw [← (p2B_exponent_cut L S).1]
    push_cast
    ring
  refine ⟨fun x y ↦ ?_, ?_, h⟩
  · unfold spin
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy] <;> norm_num
  · rw [h, exAH_pt_sum_pair]

/-- (Section 2, l.246-248, S2.29) "By (eq:model-pressure-Q), the quantity in (eq:model-extract) is
`m` times the coefficient of `t^m` in the high-field expansion of `ψ_V(y,h) - 3K - h`": the
convergent expansion at finite volume. -/
theorem p2Y_high_field_hasSum (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : 0 < h) :
    HasSum (fun m : ℕ ↦ ((L : ℝ) ^ 3)⁻¹ * aeval (exAE_y K) (p2B_H (exAH_Q L) (m + 1)) /
        ((m : ℝ) + 1) * Real.exp (-2 * h) ^ (m + 1)) (p2E_psi L K h - 3 * K - h) := by
  have ht0 : 0 < Real.exp (-2 * h) := Real.exp_pos _
  have ht1 : Real.exp (-2 * h) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  set t := Real.exp (-2 * h) with ht
  have hn : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  obtain ⟨-, -, hexp, hsum⟩ := p2D_torusLog_spec L hK
  have hre := Complex.hasSum_re (hsum _ hn)
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hval : (p2D_torusLog L K t).re = p2E_psi L K h - 3 * K - h := by
    have h1 := congrArg (fun z : ℂ ↦ Real.log ‖z‖) (hexp _ hn)
    simp only [Complex.norm_exp, Real.log_exp] at h1
    have h2 : ((exAH_QR L K).map (algebraMap ℝ ℂ)).eval (t : ℂ) =
        (((exAH_QR L K).eval t : ℝ) : ℂ) := by
      rw [eval_map_algebraMap, ← Complex.coe_algebraMap, aeval_algebraMap_apply,
        coe_aeval_eq_eval]
    have h3 : ((L : ℂ) ^ 3 * p2D_torusLog L K t).re = (L : ℝ) ^ 3 * (p2D_torusLog L K t).re := by
      rw [show ((L : ℂ) ^ 3) = (((L : ℝ) ^ 3 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [h2, h3, Complex.norm_real, Real.norm_of_nonneg (p2E_QR_eval_pos L K t ht0).le] at h1
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    rw [p2E_psi_eq_log_Q, ← ht, ← h1]
    field_simp
    ring
  rw [hval] at hre
  convert hre using 1
  funext m
  have h4 : p2D_powerSum L K (m + 1) =
      ((((L : ℝ) ^ 3)⁻¹ * -aeval (exAE_y K) (p2B_H (exAH_Q L) (m + 1)) : ℝ) : ℂ) := by
    rw [p2D_powerSum, p2H_inv_power_sum L K hK (m + 1) (by omega), (p2H_HR_eq L K (m + 1)).1]
    push_cast
    rfl
  have h5 : -((t : ℂ) ^ (m + 1) / ((m : ℂ) + 1) * p2D_powerSum L K (m + 1)) =
      ((((L : ℝ) ^ 3)⁻¹ * aeval (exAE_y K) (p2B_H (exAH_Q L) (m + 1)) / ((m : ℝ) + 1) *
        t ^ (m + 1) : ℝ) : ℂ) := by
    rw [h4]
    push_cast
    ring
  rw [h5, Complex.ofReal_re]

/-- (Section 2, l.254-257) "`t = 0` corresponds to the limit `h → +∞` at fixed temperature, whereas
`t = 1` corresponds to zero magnetic field" -/
theorem p2Y_t_endpoints : Tendsto (fun h : ℝ ↦ Real.exp (-2 * h)) atTop (𝓝[>] 0) ∧
    ∀ h : ℝ, Real.exp (-2 * h) = 1 ↔ h = 0 := by
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num)), Eventually.of_forall fun h ↦
      Real.exp_pos _⟩, fun h ↦ ?_⟩
  rw [Real.exp_eq_one_iff]
  constructor <;> intro h1 <;> linarith

/-- (Section 3, l.48-49, S3.03) "six phases would retain `r = 6`, even though all six edges then
disagree with the spin at `v`" -/
theorem p2Y_six_phases (η : Fin 6 → Bool) (s : Bool) :
    (∑ i, (if η i then (1 : ℤ) else 0)) - 6 * (if s then 1 else 0) = 6 ↔
      s = false ∧ ∀ i, η i = true := by
  cases s <;> revert η <;> decide

/-- (Section 3, l.78-83, S3.06) "in any column of `Y`, the component at `v` satisfies the scalar
equation above and all other components are independent of `u_v`" -/
theorem p2Y_column_equations {k : Type*} [Field k] [CharZero k] {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ]
    (Y : Matrix Λ Λ (p2A_L k Λ)) :
    ((∀ v, Y.map (fun x ↦ p2A_delta k v x) = p2A_P Λ (p2A_L k Λ) v * Y) ↔
      ∀ v i j, p2A_delta k v (Y i j) = if i = v then Y i j else 0) ∧
    ((∀ v, Y.map (fun x ↦ p2A_delta k v x) = p2A_P Λ (p2A_L k Λ) v * Y) →
      ∀ v i j, i ≠ v →
        Y i j ∈ IntermediateField.adjoin k (p2A_z k '' {w : Λ | w ≠ v})) := by
  have h : (∀ v, Y.map (fun x ↦ p2A_delta k v x) = p2A_P Λ (p2A_L k Λ) v * Y) ↔
      ∀ v i j, p2A_delta k v (Y i j) = if i = v then Y i j else 0 := by
    refine forall_congr' fun v ↦ ?_
    rw [← Matrix.ext_iff]
    simp only [Matrix.map_apply, p2A_P_mul_apply]
  refine ⟨h, fun hY v i j hij ↦ p2Y_constant_one_variable v _ ?_⟩
  rw [h.1 hY v i j]
  simp [hij]

/-- (Section 3, l.104-107, S3.08) "distinct monomials in the `u_v` give distinct monomials in the
`z_v`" -/
theorem p2Y_monomials_injective (k : Type*) [Field k] {Λ : Type*} (q : ℕ) (hq : q ≠ 0) :
    Function.Injective (fun n : Λ →₀ ℕ ↦ n.prod fun v e ↦ (p2A_z k v ^ q) ^ e) ∧
    ∀ n : Λ →₀ ℕ, (n.prod fun v e ↦ (p2A_z k v ^ q) ^ e) =
      (q • n).prod fun v e ↦ p2A_z k v ^ e := by
  refine ⟨fun m n hmn ↦ ?_, fun n ↦ ?_⟩
  · have h1 : ∀ n : Λ →₀ ℕ, MvPolynomial.aeval (fun v : Λ ↦ p2A_z k v ^ q)
        (MvPolynomial.monomial n (1 : k)) = n.prod fun v e ↦ (p2A_z k v ^ q) ^ e := fun n ↦ by
      rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    have h2 := p2A_u_algebraicIndependent (k := k) (Λ := Λ) q hq
      ((h1 m).trans (hmn.trans (h1 n).symm))
    exact MvPolynomial.monomial_left_injective one_ne_zero h2
  · have h3 : (q • n).support = n.support := Finsupp.support_smul_eq hq
    rw [Finsupp.prod, Finsupp.prod, h3]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← pow_mul, Finsupp.smul_apply, smul_eq_mul]

/-- (Section 3, l.146-150, S3.14) "If `τ` is such an automorphism, then `z_v` and `τ(z_v)` both
satisfy `δ_w φ = 1_{w=v} φ`" -/
theorem p2Y_same_equation {k : Type*} [Field k] {Λ : Type*} [DecidableEq Λ] (q : ℕ)
    (τ : p2A_L k Λ ≃ₐ[p2A_Estar k Λ q] p2A_L k Λ)
    (hτ : τ ∈ p2PV_dGal (p2A_Estar k Λ q) (fun v : Λ ↦ p2A_delta k v)) (v w : Λ) :
    p2A_delta k w (p2A_z k v) = (if w = v then 1 else 0) * p2A_z k v ∧
      p2A_delta k w (τ (p2A_z k v)) = (if w = v then 1 else 0) * τ (p2A_z k v) := by
  have h1 : p2A_delta k w (p2A_z k v) = (if w = v then 1 else 0) * p2A_z k v := by
    rw [p2A_delta_z]
    split_ifs <;> simp
  refine ⟨h1, ?_⟩
  rw [← hτ w (p2A_z k v), h1, map_mul]
  split_ifs <;> simp

/-- Counting incidences with a weight `f` on the sites: the edges of `V` count both of their ends
and the edges to the exterior the end in `V`. -/
theorem p2Y_aux_incidence (V : Finset Site) (f : Site → ℝ) :
    (∑ b ∈ bonds V, (f b.1 + f (b.1 + unitVec b.2))) + ∑ e ∈ p2H_outEdges V, f e.1 =
      6 * ∑ x ∈ V, f x := by
  have h2 : ∑ b ∈ bonds V, f b.1 =
      ∑ x ∈ V, ((Finset.univ.filter fun d : Fin 3 ↦ x + unitVec d ∈ V).card : ℝ) * f x := by
    rw [bonds, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter]
    change ∑ _d ∈ _, f x = _
    rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ b ∈ bonds V, f (b.1 + unitVec b.2) =
      ∑ x ∈ V, ((Finset.univ.filter fun d : Fin 3 ↦ x - unitVec d ∈ V).card : ℝ) * f x := by
    have h4 : ∑ b ∈ bonds V, f (b.1 + unitVec b.2) = ∑ b ∈ (V ×ˢ Finset.univ).filter
        (fun b : Site × Fin 3 ↦ b.1 - unitVec b.2 ∈ V), f b.1 := by
      rw [bonds]
      refine Finset.sum_nbij' (fun b ↦ (b.1 + unitVec b.2, b.2))
        (fun b ↦ (b.1 - unitVec b.2, b.2)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨x, d⟩ hb
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb ⊢
        exact ⟨hb.2, by rw [add_sub_cancel_right]; exact hb.1⟩
      · rintro ⟨x, d⟩ hb
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb ⊢
        exact ⟨hb.2, by rw [sub_add_cancel]; exact hb.1⟩
      · rintro ⟨x, d⟩ _
        simp
      · rintro ⟨x, d⟩ _
        simp
      · rintro ⟨x, d⟩ _
        rfl
    rw [h4, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter]
    change ∑ _d ∈ _, f x = _
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, h2, h3, p2H_outEdges_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h6 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
    (fun d : Fin 3 ↦ x + unitVec d ∈ V)
  have h7 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
    (fun d : Fin 3 ↦ x - unitVec d ∈ V)
  rw [Finset.card_univ, Fintype.card_fin] at h6 h7
  have h5 : adcsNExt V x + ((Finset.univ.filter fun d : Fin 3 ↦ x + unitVec d ∈ V).card +
      (Finset.univ.filter fun d : Fin 3 ↦ x - unitVec d ∈ V).card) = 6 := by
    rw [quickEvalHt_adcsNExt_eq]
    omega
  have h8 := congrArg (fun n : ℕ ↦ (n : ℝ)) h5
  push_cast at h8
  linear_combination f x * h8

/-- (Section 3, l.160-184, S3.15, S3.17) "finite induced subgraphs of `ℤ³` with plus boundary
conditions, in which all exterior spins are fixed at `+1`. ... The normalized partition function
`Q_G` ... is a polynomial ... With plus boundary conditions the `6-d_v` exterior neighbours of
`v` carry plus spins, so the vertex factor is unchanged": the partition function with plus
boundary conditions is the weight of the all-plus configuration times `Q_G(t, y)` of (eq:Qdef).
-/
theorem p2Y_plus_boundary_partition (V : Finset Site) (K h : ℝ) :
    let w : Finset Site → ℝ := fun S ↦
      Real.exp (∑ b ∈ bonds V, K * spin S b.1 * spin S (b.1 + unitVec b.2) +
        ∑ e ∈ p2H_outEdges V, K * spin S e.1 * 1 + h * ∑ x ∈ V, spin S x)
    p2H_ZplusE V K h = ∑ S ∈ V.powerset, w S ∧
    (∀ S ⊆ V, w S = w ∅ *
      (Real.exp (-2 * h) ^ S.card * exAE_y K ^ (3 * S.card - (bonds S).card))) ∧
    p2H_ZplusE V K h = w ∅ *
      ((exAH_QV V).map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K))).eval (Real.exp (-2 * h)) ∧
    ∀ x ∈ V, bondDegree (bonds V) x + adcsNExt V x = 6 := by
  intro w
  have hw : ∀ S ⊆ V, w S = w ∅ *
      (Real.exp (-2 * h) ^ S.card * exAE_y K ^ (3 * S.card - (bonds S).card)) := by
    intro S hS
    have hcard := p2H_outEdges_card_add S
    have hle : (bonds S).card ≤ 3 * S.card := by omega
    set a : Site → ℝ := fun x ↦ if x ∈ S then 1 else 0 with ha
    have hspin : ∀ x, spin S x = 1 - 2 * a x := fun x ↦ by
      simp only [spin, ha]; split_ifs <;> norm_num
    have hsum : ∑ x ∈ V, a x = S.card := by
      rw [ha, Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]
      simp
    have hin : ∑ b ∈ bonds V, a b.1 * a (b.1 + unitVec b.2) = (bonds S).card := by
      have h1 : bonds S = (bonds V).filter fun b ↦ b.1 ∈ S ∧ b.1 + unitVec b.2 ∈ S := by
        ext b
        simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨hS h1, hS h2⟩, h1, h2⟩
        · rintro ⟨-, h1, h2⟩
          exact ⟨h1, h2⟩
      rw [h1, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [ha]
      by_cases h1 : b.1 ∈ S <;> by_cases h2 : b.1 + unitVec b.2 ∈ S <;> simp [h1, h2]
    have hinc := p2Y_aux_incidence V a
    rw [hsum] at hinc
    have e1 : ∑ b ∈ bonds V, K * spin S b.1 * spin S (b.1 + unitVec b.2) =
        K * (bonds V).card - 2 * K * ∑ b ∈ bonds V, (a b.1 + a (b.1 + unitVec b.2)) +
          4 * K * (bonds S).card := by
      rw [← hin, Finset.mul_sum, Finset.mul_sum, ← nsmul_eq_mul',
        ← Finset.sum_const, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hspin, hspin]
      ring
    have e2 : ∑ e ∈ p2H_outEdges V, K * spin S e.1 * 1 =
        K * (p2H_outEdges V).card - 2 * K * ∑ e ∈ p2H_outEdges V, a e.1 := by
      rw [Finset.mul_sum, ← nsmul_eq_mul', ← Finset.sum_const, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hspin]
      ring
    have e3 : ∑ x ∈ V, spin S x = V.card - 2 * S.card := by
      rw [← hsum, Finset.mul_sum, ← nsmul_one, ← Finset.sum_const, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ hspin x
    simp only [w]
    rw [e1, e2, e3, exAE_y, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
      ← Real.exp_add, Nat.cast_sub hle]
    congr 1
    simp [spin]
    linear_combination -2 * K * hinc
  refine ⟨rfl, hw, ?_, fun x hx ↦ ?_⟩
  · rw [p2H_ZplusE, exAH_QV, Polynomial.map_sum, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    refine (hw S (Finset.mem_powerset.1 hS)).trans ?_
    rw [map_monomial, eval_monomial]
    simp [mul_comm]
  · have h := p2Y_aux_incidence V (fun z ↦ if z = x then 1 else 0)
    have h1 : ∑ b ∈ bonds V, ((if b.1 = x then (1 : ℝ) else 0) +
        (if b.1 + unitVec b.2 = x then 1 else 0)) = bondDegree (bonds V) x := by
      rw [bondDegree, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hne : ¬(b.1 = x ∧ b.1 + unitVec b.2 = x) := by
        rintro ⟨h2, h3⟩
        have h4 := congrFun (h2.trans h3.symm) b.2
        simp [unitVec] at h4
      by_cases h2 : b.1 = x <;> by_cases h3 : b.1 + unitVec b.2 = x <;> simp_all
    have h2 : ∑ e ∈ p2H_outEdges V, (if e.1 = x then (1 : ℝ) else 0) = adcsNExt V x := by
      rw [p2H_outEdges_sum V fun z ↦ if z = x then 1 else 0]
      simp [hx]
    simp only [h1, h2, Finset.sum_ite_eq', hx, ↓reduceIte, mul_one] at h
    exact_mod_cast h

/-- (Section 3, l.179-183, S3.17) "Each minus spin contributes a vertex factor `ty³`, the relative
Boltzmann weight of a single minus spin in the all-plus background. If both endpoints of an edge
carry minus spins, the two factors `y^{1/2}` assigned to this edge must be removed, giving the
edge factor `y^{-1}`" -/
theorem p2Y_single_minus_weight (L : ℕ) [NeZero L] (hL : 2 ≤ L) (K h : ℝ) :
    (∀ v : InfraSite L, p2E_weight L K h {v} / p2E_weight L K h ∅ =
      Real.exp (-2 * h) * exAE_y K ^ 3) ∧
    Real.sqrt (exAE_y K) ^ 6 = exAE_y K ^ 3 ∧
    (Real.sqrt (exAE_y K) * Real.sqrt (exAE_y K))⁻¹ = (exAE_y K)⁻¹ ∧
    ∀ S : Finset (InfraSite L), exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) =
      (Real.sqrt (exAE_y K) ^ 6) ^ S.card *
        (Real.sqrt (exAE_y K) * Real.sqrt (exAE_y K))⁻¹ ^ (exAH_torusBonds L S).card := by
  have hy : 0 < exAE_y K := Real.exp_pos _
  have h1 : Real.sqrt (exAE_y K) * Real.sqrt (exAE_y K) = exAE_y K := Real.mul_self_sqrt hy.le
  have h2 : Real.sqrt (exAE_y K) ^ 6 = exAE_y K ^ 3 := by
    rw [show 6 = 2 * 3 from rfl, pow_mul, sq, h1]
  refine ⟨fun v ↦ ?_, h2, by rw [h1], fun S ↦ ?_⟩
  · rw [p2E_weight_eq_monomial, p2E_weight_eq_monomial, p2E_torusBonds_singleton L hL]
    have : Real.exp ((3 * K + h) * (L : ℝ) ^ 3) ≠ 0 := (Real.exp_pos _).ne'
    simp [exAH_torusBonds]
    field_simp
  · rw [h1, h2, ← pow_mul, inv_pow, ← div_eq_mul_inv,
      pow_sub₀ _ hy.ne' (exAH_torusBonds_card_le L S), div_eq_mul_inv]

/-- (Section 3, l.194-196, 288-291, S3.18, S3.27) "Indeed, `d_v s_v` is either the minimum or the
maximum sum of `d_v` binary variables"; "the vertex factor contributes either `0` or `-d_v` to
`r_v` and the incident edge factors contribute between `0` and `d_v` in total" -/
theorem p2Y_extreme_sums {ι : Type*} [Fintype ι] :
    (IsLeast (Set.range fun η : ι → Bool ↦ ∑ i, (if η i then (1 : ℤ) else 0))
        (Fintype.card ι * 0) ∧
      IsGreatest (Set.range fun η : ι → Bool ↦ ∑ i, (if η i then (1 : ℤ) else 0))
        (Fintype.card ι * 1)) ∧
    ∀ {Λ B : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype B] (src dst : B → Λ) (S : Finset Λ)
      (η : B → Bool × Bool) (v : Λ), ∃ e : ℤ, 0 ≤ e ∧ e ≤ p2A_deg src dst v ∧
        p2A_expo src dst S η v = e + if v ∈ S then -(p2A_deg src dst v : ℤ) else 0 := by
  refine ⟨⟨⟨⟨fun _ ↦ false, by simp⟩, ?_⟩, ⟨fun _ ↦ true, by simp⟩, ?_⟩, ?_⟩
  · rintro _ ⟨η, rfl⟩
    simp only [mul_zero]
    exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  · rintro _ ⟨η, rfl⟩
    simp only [mul_one]
    rw [← Finset.card_univ, ← nsmul_one, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
  · intro Λ B _ _ _ src dst S η v
    refine ⟨∑ b, ((if src b = v ∧ (η b).1 = true then (1 : ℤ) else 0) +
      (if dst b = v ∧ (η b).2 = true then (1 : ℤ) else 0)), ?_, ?_, ?_⟩
    · exact Finset.sum_nonneg fun b _ ↦ (p2A_expo_term_le _ _ _ _).1
    · rw [p2A_deg_eq_sum]
      exact Finset.sum_le_sum fun b _ ↦ (p2A_expo_term_le _ _ _ _).2
    · rw [p2A_expo]
      split_ifs <;> ring

/-- (Section 3, l.316, S3.29) "For `d_v = 0` the empty product is one" -/
theorem p2Y_empty_product (k : Type*) [Field k] : p2A_Pi k 0 = 1 := by
  simp [p2A_Pi]

/-- (Section 3, l.418-425, S3.40) the middle member of the chain `D𝒞_m/𝒞_m = Σ_s H_s[Q] t^s Σ_{j<m}
ζ_m^{js} = m Σ_r H_{rm}[Q] t^{rm}` and "The inner sum vanishes unless `m ∣ s`, in which case it
equals `m`" -/
theorem p2Y_rotation_middle {R : Type*} [CommRing R] [IsDomain R] (Q : R[X]) (hQ : Q.coeff 0 = 1)
    (m : ℕ)
    {ζ : R} (hζ : IsPrimitiveRoot ζ m) :
    p2B_logDer (p2B_rotProd Q ζ m) =
      PowerSeries.mk (fun s ↦ p2B_H Q s * ∑ j ∈ Finset.range m, ζ ^ (j * s)) ∧
    (∀ s : ℕ, ∑ j ∈ Finset.range m, ζ ^ (j * s) = if m ∣ s then (m : R) else 0) ∧
    PowerSeries.mk (fun s ↦ p2B_H Q s * ∑ j ∈ Finset.range m, ζ ^ (j * s)) =
      (m : PowerSeries R) * PowerSeries.mk fun s ↦ if m ∣ s then p2B_H Q s else 0 := by
  have h1 : ∀ s : ℕ, ∑ j ∈ Finset.range m, ζ ^ (j * s) = if m ∣ s then (m : R) else 0 := by
    intro s
    split_ifs with h
    · obtain ⟨c, rfl⟩ := h
      rw [Finset.sum_congr rfl fun j _ ↦ show ζ ^ (j * (m * c)) = 1 by
        rw [show j * (m * c) = m * (j * c) by ring, pow_mul, hζ.pow_eq_one, one_pow]]
      simp
    · have h2 : ζ ^ s ≠ 1 := fun h3 ↦ h (hζ.dvd_of_pow_eq_one s h3)
      have h3 : (ζ ^ s - 1) * ∑ j ∈ Finset.range m, (ζ ^ s) ^ j = 0 := by
        rw [mul_geom_sum, ← pow_mul, mul_comm s m, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      rw [← (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
  refine ⟨?_, h1, ?_⟩
  · rw [p2B_rotProd, p2B_logDer_prod]
    · ext s
      rw [map_sum, PowerSeries.coeff_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have := p2B_H_comp_C_mul_X Q hQ (ζ ^ j) s
      rw [p2B_H] at this
      rw [this, ← pow_mul, mul_comm]
    · intro j _
      simp [coeff_zero_eq_eval_zero, eval_comp, ← hQ]
  · ext s
    rw [← map_natCast (PowerSeries.C (R := R)), PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, h1]
    split_ifs <;> ring

/-- (Section 3, l.453-454, S3.43) "replacing `t` by `ζ_m t` permutes the factors cyclically" -/
theorem p2Y_cyclic_permutation {R : Type*} [CommRing R] (Q : R[X]) (m : ℕ) (ζ : R)
    (hζ : ζ ^ m = 1) :
    (∀ j : ℕ, (Q.comp (C (ζ ^ j) * X)).comp (C ζ * X) = Q.comp (C (ζ ^ (j + 1)) * X)) ∧
      Q.comp (C (ζ ^ m) * X) = Q.comp (C (ζ ^ 0) * X) := by
  refine ⟨fun j ↦ ?_, by rw [hζ, pow_zero]⟩
  rw [comp_assoc]
  congr 1
  simp only [mul_comp, C_comp, X_comp, pow_succ, map_mul]
  ring

/-- (Section 3, l.568-569, 580-582, S3.56) "each factor in the product in (eq:vertex-ratio) has
constant term one"; "its denominator has constant term one" -/
theorem p2Y_factor_constant_term {Λ A : Type*} [DecidableEq Λ] [CommRing A] (G : SimpleGraph Λ)
    [DecidableRel G.Adj]
    (w : Sym2 Λ → A⟦X⟧) (W : Finset Λ) (a : Λ → A⟦X⟧)
    (ha : ∀ x ∈ W, PowerSeries.constantCoeff (a x) = 0) (v : Λ) {d : ℕ} (nb : Fin d → Λ)
    (hnb : p2G_Enum G W v nb) (i : Fin d) :
    PowerSeries.constantCoeff
        (1 + p2G_ratio G w (W.erase v) (p2G_shift w v nb i a) (nb i)) = 1 ∧
      PowerSeries.constantCoeff (p2G_factor (w s(v, nb i))
        (p2G_ratio G w (W.erase v) (p2G_shift w v nb i a) (nb i))) = 1 := by
  have h0 : PowerSeries.constantCoeff
      (p2G_ratio G w (W.erase v) (p2G_shift w v nb i a) (nb i)) = 0 := by
    refine p2G_ratio_constantCoeff G w _ _ (fun x hx ↦ p2G_shift_constantCoeff w v nb i a x
      (ha x (Finset.mem_of_mem_erase hx))) _ ?_
    have h1 := (hnb.2 _).1 ⟨i, rfl⟩
    exact Finset.mem_erase.2 ⟨h1.2.ne', h1.1⟩
  refine ⟨by rw [map_add, map_one, h0, add_zero], ?_⟩
  rw [p2G_factor, map_mul, PowerSeries.constantCoeff_invOfUnit]
  simp [h0]

/-- (Section 3, l.587-589, S3.58) "In the lattice ball of radius `m-1`, coordinate differences have
absolute value at most `2m-2 < L-1`" -/
theorem p2Y_ball_differences (m L : ℕ) (hm : 1 ≤ m) (hL : 2 * m < L) (x y : Site)
    (hx : ∑ i, |x i| ≤ ((m - 1 : ℕ) : ℤ)) (hy : ∑ i, |y i| ≤ ((m - 1 : ℕ) : ℤ)) (i : Fin 3) :
    |x i - y i| ≤ 2 * (m : ℤ) - 2 ∧ 2 * (m : ℤ) - 2 < (L : ℤ) - 1 := by
  have h1 := (p2G_l1_coord x i).trans hx
  have h2 := (p2G_l1_coord y i).trans hy
  have h3 := abs_sub (x i) (y i)
  omega

end Ising3D
