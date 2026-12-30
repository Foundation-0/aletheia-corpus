module

public import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Exchange

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LeaveOne
open HCone Finset

theorem integral_le_toReal_lintegral {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))

variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {hM : M.mass = 1} (L : CurveLat M hM)

theorem mean_evalFil (s : K) (ξ : Fil L.S) : (L.evF s ξ).mean = ξ.mean := Fil.mean_mapVal _ _ _ ξ

theorem exists_lift {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : Fil L.S, (∀ s, L.evF s H = (cur hM hc U).fib (s, 1)) ∧ L.dgF H ≤ ENNReal.ofReal (cur hM hc U).dg ∧
      ∀ (ξ : Fil L.S) (R : ℝ), 0 ≤ R → InRange ξ R → L.dgF ξ ≠ ∞ →
        ∑ v, ip (Fil.ind (U v)) (L.evF (c v) ξ) - (L.dgF ξ).toReal ≤ ip ξ H := by
  obtain ⟨H, hev, hdg, hdeg⟩ := L.hn (indData c hc U)
  have ev : ∀ s, L.evF s H = (cur hM hc U).fib (s, 1) := fun s => Fil.ext (funext (hev s))
  refine ⟨H, ev, hdg, fun ξ R hR hξ fin => ?_⟩
  have mean : H.mean = ∑ v, val (U v) := by rw [← mean_evalFil L 0, ev, hnCurve_fib_mean]
  have node : ∀ v, ip (Fil.ind (U v)) (L.evF (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, ip (Fil.ind ((L.evF (c v) ξ).step a)) (Fil.ind (U v)) := fun v => by
    have := (L.inRange_evalFil (c v)).2 hξ
    rw [coneInner_comm, Fil.inner_eq_layerCake_integral hR this.1 this.2, Fil.mean_ind]
  have int₁ := fun v => Fil.intervalIntegrable_inner_ind_step (L.evF (c v) ξ) (Fil.ind (U v)) (-R) R
  have int₂ := Fil.intervalIntegrable_inner_ind_step ξ H (-R) R
  have int₃ : IntervalIntegrable (fun a => ∑ v, ip (Fil.ind ((L.evF (c v) ξ).step a)) (Fil.ind (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => int₁ v).congr fun a _ => by simp
  have key := integral_le_toReal_lintegral (by linarith) (int₃.sub int₂) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hdeg U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [Fil.inner_indicator_indicator₂, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub int₃ int₂, intervalIntegral.integral_finsetSum fun v _ => int₁ v] at key
  rw [Fil.inner_eq_layerCake_integral hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, CurveLat.dgF]
  linarith

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : Fil L.S}

def nodeChoiceFunctional (L : CurveLat M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : Fil L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.mean + ϑ * (∑ v, ip (Fil.ind (lab ϑ r z σ v)) (L.evF (ν (σ v)) ξ) - (L.dgF ξ).toReal)

theorem expect_nodeChoiceFunctional (hϑ : 0 < ϑ) (hz : ∀ i, OnMesh (z i) ϑ (r * ϑ)) (ξ : Fil L.S) :
    (𝔼 σ : Fin (2 * r) → ι, nodeChoiceFunctional L ν ϑ r z ξ σ) = L.MeanInnerSubDegree ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, ip (Fil.ind (lab ϑ r z σ v)) (L.evF (ν (σ v)) ξ)) =
      𝔼 i, ip (Fil.ind (loStep ϑ r (z i) v)) (L.evF (ν i) ξ) := fun v =>
    expect_eval (fun i => ip (Fil.ind (loStep ϑ r (z i) v)) (L.evF (ν i) ξ)) v
  have mesh : ∀ i, ip (z i) (L.evF (ν i) ξ) =
      -(r * ϑ) * ξ.mean + ϑ * ∑ v, ip (Fil.ind (loStep ϑ r (z i) v)) (L.evF (ν i) ξ) := fun i => by
    rw [inner_eq_of_onMesh hϑ (hz i), mean_evalFil]
    rfl
  simp only [nodeChoiceFunctional, CurveLat.MeanInnerSubDegree, mesh, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem nodeChoiceFunctional_le (hξ : InRange ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : nodeChoiceFunctional L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : mass (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have nrm := nrm_le_of_inRange L.mass_S h₀ hξ
  have mean := (abs_le.1 ((abs_mean_le L.mass_S ξ).trans nrm)).1
  have terms := sum_le_card_nsmul univ (fun v => ip (Fil.ind (lab ϑ r z σ v)) (L.evF (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((abs_inner_ind_le hm _ _).trans ((L.norm_evalFil _ ξ).trans_le nrm))
  rw [card_fin, nsmul_eq_mul] at terms
  push_cast at terms
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.dgF ξ).toReal_nonneg).trans terms) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [nodeChoiceFunctional]
  linarith

theorem inRange_of_isMin (hϑ : 0 < ϑ) (hν : Spread ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, InRange (z i) (r * ϑ))
    (hξ : L.IsMin ν ϑ z ξ) : InRange ξ (r * ϑ) := by
  obtain ⟨ξ', h', range⟩ := L.exists_min hν (show (0 : ℝ) < ϑ from hϑ) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ ξ' ≤ 0 := by simpa using hξ.lip h'
  rwa [dist_le_zero.1 this]

theorem exists_curve_near (hξ : L.IsMin ν ϑ z ξ) (range : InRange ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : Fil L.S, (∀ s, L.evF s Ξ = loFib hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ excess hM ν ϑ r z σ + nrm ξ ^ 2 - nodeChoiceFunctional L ν ϑ r z ξ σ := by
  obtain ⟨H, hev, hdg, hdeg⟩ := exists_lift L h (lab ϑ r z σ)
  have ev : ∀ s, L.evF s ((ϑ • H).addConst (-(r * ϑ))) = loFib hM ν ϑ r z σ s := fun s => by
    rw [L.evalFil_addConst, L.evalFil_smul, hev, loFib_good hM h]
  refine ⟨_, ev, ?_⟩
  have finH : L.dgF H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdg
  have dgΞ : L.dgF ((ϑ • H).addConst (-(r * ϑ))) = ϑ * L.dgF H := by rw [L.degreeFil_addConst, L.degreeFil_smul]
  have up := hξ.meanInnerSubDegree_le (ζ := (ϑ • H).addConst (-(r * ϑ))) (dgΞ ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top finH)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (curve_degree_nonneg _) hdg) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (hdeg ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : ip ((ϑ • H).addConst (-(r * ϑ))) ξ = ϑ * ip ξ H + -(r * ϑ) * ξ.mean := by
    rw [Fil.inner_addConst_left, coneInner_smul_left, coneInner_comm]
  simp only [CurveLat.MeanInnerSubDegree, ev, dgΞ, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [dist_sq_eq, excess, ← ev 0, L.norm_evalFil, leaveOneOutDegree_good hM h, nodeChoiceFunctional]
  linarith

theorem exists_err (hϑ : 0 < ϑ) (hν : Spread ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, OnMesh (z i) ϑ (r * ϑ))
    (hξ : L.IsMin ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (loFib hM ν ϑ r z σ s) (L.evF s ξ) ^ 2 ≤ err σ := by
  have range := inRange_of_isMin hϑ hν hπ (fun i => (hz i).2) hξ
  have near : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (loFib hM ν ϑ r z σ s) (L.evF s ξ) ^ 2 ≤
      excess hM ν ϑ r z σ + nrm ξ ^ 2 - nodeChoiceFunctional L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, hΞ⟩ := exists_curve_near hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.lipschitz_dist_evalFil_le s Ξ ξ) 2).trans hΞ
  refine ⟨fun σ => excess hM ν ϑ r z σ + nrm ξ ^ 2 - nodeChoiceFunctional L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * bad ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [bad, h] using (sq_nonneg _).trans (near σ h 0)
    · have := nodeChoiceFunctional_le (ν := ν) (z := z) range σ
      simp only [bad, h, ite_false, excess_bad hM h]
      linarith [sq_nonneg (nrm ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, expect_nodeChoiceFunctional hϑ hz,
      hξ.meanInnerSubDegree_self]
    have h₁ := expect_excess_le hM hϑ hν hz
    have h₂ := mul_le_mul_of_nonneg_left (expect_bad (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [bad, h] using near σ h s

end AbcFoundations.JetTheory.LeaveOne
