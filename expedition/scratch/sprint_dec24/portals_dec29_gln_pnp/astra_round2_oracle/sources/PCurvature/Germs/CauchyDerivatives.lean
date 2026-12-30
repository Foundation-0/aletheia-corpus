import PCurvature.Germs.Operations
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace PCurvatureTheory.Germ
open Matrix Metric Filter Topology
open scoped PowerSeries Nat

variable {P : Finset ℂ} {z w : ℂ}

theorem inv_pole_le (hz : z ∉ P) {s} (hs : s ∈ P) : (pole P z)⁻¹ ≤ ‖z - s‖ / 2 := by
  have : 0 < ‖z - s‖ := norm_sub_pos_iff.2 fun e => hz (e ▸ hs)
  refine inv_le_of_inv_le₀ (by positivity) ?_
  rw [inv_div, div_eq_mul_inv, pole, ← Finset.mul_prod_erase _ _ hs]
  exact mul_le_mul (two_le_far z) (le_trans (by simp) (le_mul_of_one_le_right (by positivity)
    (Finset.one_le_prod₀ fun _ _ => by simp))) (by positivity) (far_pos z).le

theorem pole_le_of_near (hz : z ∉ P) (h : ‖w - z‖ ≤ (pole P z)⁻¹) : pole P w ≤ 2 ^ (P.card + 1) * pole P z := by
  rw [pow_succ', pole, pole, mul_mul_mul_comm, Finset.pow_card_mul_prod]
  have := far_pos z
  gcongr with s hs
  · unfold far; linarith [inv_le_one_of_one_le₀ (one_le_pole P z), norm_sub_norm_le w z, norm_nonneg z]
  · have : 0 < ‖z - s‖ := norm_sub_pos_iff.2 fun e => hz (e ▸ hs)
    have : ‖w - s‖⁻¹ ≤ (‖z - s‖ / 2)⁻¹ := by
      gcongr; linarith [inv_pole_le hz hs, norm_sub_le_norm_sub_add_norm_sub z w s, norm_sub_rev z w]
    rw [inv_div, div_eq_mul_inv] at this; linarith

theorem cauchy_pole {f : ℂ → ℂ} {c : ℝ} {k : ℕ} (hz : z ∉ P) (hf : DifferentiableOn ℂ f (Chart.at P z).set) (hc : 0 ≤ c)
    (le : ∀ w ∈ (Chart.at P z).set, ‖f w‖ ≤ c * pole P w ^ k) (j) :
    ‖(j ! : ℂ)⁻¹ * iteratedDeriv j f z‖ ≤ c * (2 ^ (P.card + 1) * pole P z) ^ (k + j) := by
  have p := pole_pos P z
  have sub : ball z (pole P z)⁻¹ ⊆ (Chart.at P z).set := fun w m => Chart.mem_at_of_lt fun s hs => (mem_ball_iff_norm.1 m).trans_le (inv_pole_le hz hs)
  refine (cauchy (c := c * (2 ^ (P.card + 1) * pole P z) ^ k) (inv_pos.2 p) (hf.mono sub) (fun w m => (le w (sub m)).trans ?_) j).trans ?_
  · gcongr; exacts [(pole_pos P w).le, pole_le_of_near hz (mem_ball_iff_norm.1 m).le]
  · rw [inv_pow, div_inv_eq_mul, mul_assoc, pow_add _ k]; gcongr
    exact le_mul_of_one_le_left p.le (one_le_pow₀ one_le_two)

theorem coeff_le (h₀ : 0 ∉ P) : ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Cochain P (Matrix ι ι ℂ)) (c : ℝ) (k : ℕ),
    ∀ y ∈ germs M (c * pole P · ^ k), ∀ a j, ‖PowerSeries.coeff j (y a)‖ ≤ c * C ^ (k + j) := by
  refine ⟨⌈2 ^ (P.card + 1) * pole P 0⌉₊, fun ι _ _ M c k y h a j => ?_⟩
  have p := pole_pos P 0
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (nonneg_of_mem h h₀) (pow_pos p k)
  obtain ⟨f, hf, le, e⟩ := h
  rw [e, coeff_series]
  refine (cauchy_pole h₀ (differentiableOn_pi.1 (hf.holo _) a) hc (fun w m => (norm_le_pi_norm _ a).trans (le _ w m)) j).trans ?_
  gcongr; exact Nat.le_ceil _

theorem isSection_iteratedDeriv {ι : Type} [Fintype ι] [DecidableEq ι] {M : Cochain P (Matrix ι ι ℂ)} {f : Chart P → ℂ → ι → ℂ}
    (hf : IsSection M f) (n) : IsSection M fun i z a => iteratedDeriv n (f i · a) z := by
  refine ⟨fun i j z hi hj => funext fun a => ?_, fun i => differentiableOn_pi.2 fun a z hz => ?_⟩
  · have : (f i · a) =ᶠ[𝓝 z] fun w => ∑ b, M i j a b * f j w b := by
      filter_upwards [Chart.mem_nhds hi, Chart.mem_nhds hj] with w hi hj using congrFun (hf.glued hi hj) a
    simp only [this.iteratedDeriv_eq, iteratedDeriv_fun_sum fun b _ => (analyticAt_const.fun_mul (analyticAt_apply hf hj b)).contDiffAt,
      iteratedDeriv_const_mul_field]
    rfl
  · simpa only [iteratedDeriv_eq_iterate] using ((analyticAt_apply hf hz a).iterated_deriv n).differentiableWithinAt

theorem hasse_mem (h₀ : 0 ∉ P) : ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Cochain P (Matrix ι ι ℂ)) (Λ c : ℝ) (k : ℕ),
    NormLE (ι → ℂ) M Λ → 1 ≤ Λ → ∀ y ∈ germs M (c * pole P · ^ k), ∀ j,
      (fun a => hasse j (y a)) ∈ germs M (Λ * c * C ^ (k + j) * pole P · ^ (k + j)) := by
  refine ⟨2 ^ (P.card + 1), fun ι _ _ M Λ c k hM hΛ y h j => ?_⟩
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (nonneg_of_mem h h₀) (pow_pos (pole_pos P 0) k)
  obtain ⟨f, hf, le, e⟩ := h
  have hg := (isSection_iteratedDeriv hf j).smul fun _ _ => differentiableAt_const (j ! : ℂ)⁻¹
  refine ⟨_, hg, fun i z m => ?_, by simp [e, hasse_series]⟩
  have hz := Chart.notMem m
  have p := pole_pos P z
  rw [hg.glued m (Chart.mem_at hz)]
  refine (hM _ _ _).trans ?_
  simp only [mul_assoc, ← mul_pow]; push_cast; gcongr
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a =>
    cauchy_pole hz (differentiableOn_pi.1 (hf.holo _) a) hc (fun w m => (norm_le_pi_norm _ a).trans (le _ w m)) j

theorem exists_quotient {ι : Type} [Fintype ι] [DecidableEq ι] {M : Cochain P (Matrix ι ι ℂ)} {f : Chart P → ℂ → ι → ℂ} (h₀ : 0 ∉ P)
    (hf : IsSection M f) {n} (h : ∀ a, PowerSeries.X ^ n ∣ series (f (.at P 0) · a)) :
    ∃ g, IsSection M g ∧ ∀ i : Chart P, ∀ z ∈ i.set, f i z = z ^ n • g i z := by
  have m := Chart.mem_at h₀
  have A := analyticAt_apply hf m
  choose u hu e using fun a => (natCast_le_analyticOrderAt (A a)).1 <| (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (A a)).2
    fun i (hi : i < n) => by simpa [coeff_series, Nat.factorial_ne_zero] using PowerSeries.X_pow_dvd_iff.1 (h a) i hi
  have (i : Chart P) : ∃ g : ℂ → ι → ℂ, ∀ z ∈ i.set, DifferentiableAt ℂ g z ∧ f i z = z ^ n • g z := by
    let v (z) := M i (.at P 0) *ᵥ (u · z)
    refine ⟨fun z => if z = 0 then v z else (z ^ n)⁻¹ • f i z, fun z hz => ?_⟩
    obtain rfl | ne := eq_or_ne z 0
    · have E : ∀ᶠ z in 𝓝 0, f i z = z ^ n • v z := by
        filter_upwards [Chart.mem_nhds hz, Chart.mem_nhds m, eventually_all.2 e] with z a b c
        rw [hf.glued a b, ← mulVec_smul, funext c, sub_zero]; rfl
      have : DifferentiableAt ℂ v 0 := differentiableAt_pi.2 fun a => .fun_sum fun b _ => (hu b).differentiableAt.const_mul _
      exact ⟨this.congr_of_eventuallyEq (E.mono fun z e => by simp +contextual [e]), by simpa using E.self_of_nhds⟩
    · exact ⟨(((differentiableAt_pow (x := z) n).fun_inv (pow_ne_zero n ne)).fun_smul ((hf.holo i).differentiableAt (Chart.mem_nhds hz))).congr_of_eventuallyEq
        ((eventually_ne_nhds ne).mono fun w h => by simp [h]), by simp [ne]⟩
  choose g d e using this
  refine ⟨g, ⟨fun i j z hi hj => ?_, fun i z hz => (d i z hz).differentiableWithinAt⟩, e⟩
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z) (d i z hi).continuousAt.continuousWithinAt
    ((continuous_const.matrix_mulVec continuous_id).continuousAt.comp (d j z hj).continuousAt).continuousWithinAt ?_
  filter_upwards [nhdsWithin_le_nhds (Chart.mem_nhds hi), nhdsWithin_le_nhds (Chart.mem_nhds hj), eventually_notMem {0} z] with w a b c
  have := hf.glued a b
  rw [e i w a, e j w b, smul_comm] at this
  exact smul_right_injective _ (pow_ne_zero n (by simpa using c)) this

theorem div_mem (h₀ : 0 ∉ P) : ∃ C : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Cochain P (Matrix ι ι ℂ)) (Λ c : ℝ) (k j : ℕ),
    NormLE (ι → ℂ) M Λ → 1 ≤ Λ → ∀ y : ι → ℂ⟦X⟧, (PowerSeries.X ^ j : ℂ⟦X⟧) • y ∈ germs M (c * far · ^ (k + j)) →
      y ∈ germs M (Λ * c * C ^ (k + j) * far · ^ k) := by
  have m := Chart.mem_at h₀
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.1 (Chart.mem_nhds m)
  obtain ⟨C, hC⟩ := exists_nat_ge (max (2 / r + 1) (2 + r))
  rw [max_le_iff] at hC
  refine ⟨C, fun ι _ _ M Λ c k j hM hΛ y h => ?_⟩
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (nonneg_of_mem h h₀) (pow_pos (far_pos 0) _)
  obtain ⟨f, hf, le, e⟩ := h
  obtain ⟨g, hg, E⟩ := exists_quotient h₀ hf fun a => ⟨y a, (e a).symm⟩
  have out (i : Chart P) (z) (hz : z ∈ i.set) (h : r ≤ ‖z‖) : ‖g i z‖ ≤ c * C ^ j * far z ^ k := by
    have p := far_pos z
    have : far z ≤ C * ‖z‖ := by grw [← hC.1, add_one_mul, far, add_le_add_iff_right, ← h, div_mul_cancel₀ _ hr.ne']
    refine le_of_mul_le_mul_left ?_ (pow_pos (hr.trans_le h) j)
    calc _ ≤ c * (far z ^ k * far z ^ j) := by simpa [E i z hz, norm_smul, pow_add] using le i z hz
      _ ≤ c * (far z ^ k * (C * ‖z‖) ^ j) := by gcongr
      _ = _ := by ring
  refine ⟨g, hg, fun i z hz => ?_, fun a => mul_left_cancel₀ (pow_ne_zero j PowerSeries.X_ne_zero) ((e a).trans ?_)⟩
  · have p := far_pos z
    obtain h | h := le_total r ‖z‖
    · calc _ ≤ 1 * c * C ^ j * far z ^ k := by simpa using out i z hz h
        _ ≤ Λ * c * C ^ (k + j) * far z ^ k := by gcongr; exacts [by linarith, by omega]
    · have h := mem_closedBall_zero_iff.2 h
      have : ‖g (.at P 0) z‖ ≤ c * C ^ j * C ^ k := by
        refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ((hg.holo _).diffContOnCl_ball sub) (fun w hw => ?_)
          (by rwa [closure_ball _ hr.ne'])
        have hw := mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hw)
        grw [out _ w (sub (by simp [hw])) hw.ge, far, hw, hC.2]
      calc _ ≤ Λ * (c * C ^ j * C ^ k) := by grw [hg.glued hz (sub h), hM _ _ _, this]
        _ = Λ * c * C ^ (k + j) * 1 ^ k := by ring
        _ ≤ Λ * c * C ^ (k + j) * far z ^ k := by gcongr; exact one_le_far z
  · rw [← series_id_pow, ← series_mul (by fun_prop) (analyticAt_apply hg m a)]
    exact series_congr (eventually_of_mem (Chart.mem_nhds m) fun z hz => congrFun (E _ z hz) a)

end PCurvatureTheory.Germ
