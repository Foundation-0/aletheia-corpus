import Ising.Shared.Analyticity.BlockDynamics.RelaxDefs
import Ising.Shared.Analyticity.BlockDynamics.BlockInfluence
import Ising.Shared.Analyticity.BlockDynamics.BlockChoice
import Ising.Shared.Analyticity.BlockDynamics.DynBasic
import Ising.Shared.Analyticity.BlockDynamics.DynLaw
import Ising.Shared.Analyticity.BlockDynamics.RelaxStep

/-!
# Stage D of the Ott route: uniform relaxation of the local chains

For `R ⊆ Λ` let `ρ_t(u) = ottRelax_rho β Λ R l S T t₀ t u` be the probability that the local
chains `X^{R,±}` started at time `t₀` disagree at `u` at time `t`.

* `ottRelax_one_step` (**D1**): the one-step inequality
  `ρ_{t+1}(x) ≤ (1 - π_x) ρ_t(x) + Σ_{w ∋ x} q_w · (…)`, where a block whose closure lies in `R`
  contributes `Σ_{y ∈ ∂Q_w} G(y - x) ρ_t(y) + 2 ε_S Σ_{u ∈ Q_w ∪ ∂Q_w} ρ_t(u)` (stages B and C) and
  a block whose closure meets `Λ \ R` contributes the trivial bound `1`.
* `ottRelax_rho_le` (**D**): `ρ_t(x) ≤ λ^{t - t₀} + 4 λ^{⌊d / (2 l + 2)⌋ - 2}` whenever all sites of
  `Λ` within sup-distance `d` of `x` belong to `R`. Uniform in `Λ`, `R`, `T` and `t`; only the
  finiteness of the susceptibility is used.

This replaces the Martinelli–Olivieri relaxation theorem in Ott's proof.
-/

namespace Ising3D

/-! ### The per-block bound -/

/-- `ε_S` is nonnegative. -/
theorem ottRelax_epsS_nonneg (β : ℝ) (l S : ℕ) : 0 ≤ ottConst_epsS β l S := by
  unfold ottConst_epsS
  have h := pow_le_one₀ (ottConst_delta_pos β).le (ottConst_delta_lt_one β).le
    (n := ottConst_b l)
  exact pow_nonneg (by linarith) S

/-- If the closure of the block of `w` lies in `R ⊆ Λ`, the set updated by `w` in the dynamics
restricted to `R` is the whole block `Q_w`. -/
theorem ottRelax_inter_ball_eq_block {Λ R : Finset Site} (hR : R ⊆ Λ) {l : ℕ} {w : Site}
    (hcl : ottRelax_closure Λ l w ⊆ R) : R ∩ ottBlock_ball w l = ottRelax_block Λ l w := by
  ext u
  simp only [ottRelax_block, Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hR h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hcl (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h1, h2⟩)), h2⟩

/-- Two configurations of `Λ` that agree on the closure of the block of `w` have block updates
that agree on the block. -/
theorem ottRelax_blockUpdate_congr {Λ R : Finset Site} (hR : R ⊆ Λ) (l S : ℕ)
    (c : ℕ → Site → Fin 14) (w : Site) {σ τ : Finset Site} (hσ : σ ⊆ Λ) (hτ : τ ⊆ Λ)
    (h : ∀ u ∈ ottRelax_closure Λ l w, (u ∈ σ ↔ u ∈ τ)) {x : Site}
    (hx : x ∈ ottRelax_block Λ l w) :
    x ∈ ottDyn_blockUpdate Λ R l S c w σ ↔ x ∈ ottDyn_blockUpdate Λ R l S c w τ := by
  refine ottDyn_sweeps_congr Λ _ c S
    (A := (ottBlock_ball w (l + 1)).filter fun u ↦ (u ∈ σ ↔ u ∈ τ)) ?_
    (fun u hu ↦ (Finset.mem_filter.1 hu).2) x ?_
  · intro y hy u hu
    obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
    have hyb := ottDyn_mem_blockList.1 hy1
    have hyR : y ∈ R := of_decide_eq_true hy2
    refine Finset.mem_filter.2 ⟨ottBlock_mem_ball_add hyb (ottDyn_adj_mem_ball hu), ?_⟩
    by_cases huΛ : u ∈ Λ
    · refine h u ?_
      by_cases hub : u ∈ ottBlock_ball w l
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨huΛ, hub⟩)
      · exact Finset.mem_union_right _ (ottBlock_mem_bdry.2
          ⟨⟨huΛ, fun h' ↦ hub (Finset.mem_inter.1 h').2⟩, y,
            Finset.mem_inter.2 ⟨hR hyR, hyb⟩, hu⟩)
    · exact ⟨fun h' ↦ absurd (hσ h') huΛ, fun h' ↦ absurd (hτ h') huΛ⟩
  · exact Finset.mem_filter.2 ⟨ottBlock_ball_mono w (by omega) (Finset.mem_inter.1 hx).2,
      h x (Finset.mem_union_left _ hx)⟩

/-- **Per-block bound.** Let the closure of the block `Q_w` lie in `R`, `1 ≤ t ≤ T`, `x ∈ Q_w`
and `σ ⊆ τ ⊆ Λ` (`σ` has fewer minus spins). The block updates of `σ` and `τ` with the codes
`(t, w, ·, ·)` disagree at `x` with probability at most
`Σ_{y ∈ ∂Q_w, σ_y ≠ τ_y} ⟨σ_0 σ_{y-x}⟩_β + 2 ε_S #{u ∈ Q_w ∪ ∂Q_w : σ_u ≠ τ_u}`
(C4b twice and B1′; no disagreement in the closure gives no disagreement after the update). -/
theorem ottRelax_block_disagree_le {β : ℝ} (hβ : 0 ≤ β) (q : ℝ) {Λ R : Finset Site}
    (hR : R ⊆ Λ) (l S T : ℕ) {t : ℕ} (ht : 1 ≤ t ∧ t ≤ T) {w : Site}
    (hcl : ottRelax_closure Λ l w ⊆ R) {σ τ : Finset Site} (hστ : σ ⊆ τ) (hτ : τ ⊆ Λ)
    {x : Site} (hx : x ∈ ottRelax_block Λ l w) :
    ottProb_mean β q Λ l S T (fun ω ↦
        if ¬(x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ ↔
            x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w τ)
          then (1 : ℝ) else 0) ≤
      ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w),
          twoPoint β (y - x) * (if ¬(y ∈ σ ↔ y ∈ τ) then (1 : ℝ) else 0) +
        2 * ottConst_epsS β l S *
          ∑ u ∈ ottRelax_closure Λ l w, (if ¬(u ∈ σ ↔ u ∈ τ) then (1 : ℝ) else 0) := by
  have heps := ottRelax_epsS_nonneg β l S
  have hind : ∀ u : Site, (0 : ℝ) ≤ if ¬(u ∈ σ ↔ u ∈ τ) then (1 : ℝ) else 0 := fun u ↦ by
    split_ifs <;> norm_num
  have hrhs1 : 0 ≤ ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w),
      twoPoint β (y - x) * (if ¬(y ∈ σ ↔ y ∈ τ) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (twoPoint_nonneg β hβ _) (hind y)
  have hrhs2 : 0 ≤ ∑ u ∈ ottRelax_closure Λ l w, (if ¬(u ∈ σ ↔ u ∈ τ) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun u _ ↦ hind u
  by_cases hag : ∃ u ∈ ottRelax_closure Λ l w, ¬(u ∈ σ ↔ u ∈ τ)
  · obtain ⟨u₀, hu₀, hne⟩ := hag
    have hpt : (fun ω : ottProb_space Λ l S T ↦
        if ¬(x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ ↔
            x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w τ)
          then (1 : ℝ) else 0) = fun ω ↦
        (1 / 2) * (spin (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ) x -
          spin (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w τ) x) := by
      funext ω
      have hmono := ottDyn_blockUpdate_mono Λ R l S ((ottProb_noise Λ l S T ω).code t w) w hστ
      by_cases h1 : x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ
      · have h2 := hmono h1
        simp [spin, h1, h2]
      · by_cases h2 : x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w τ
        · simp only [spin, h1, h2, ↓reduceIte]
          norm_num
        · simp [spin, h1, h2]
    rw [hpt, ottRelax_mean_const_mul, ottDyn_mean_sub]
    have hQ := ottRelax_inter_ball_eq_block hR hcl
    have hxQ : x ∈ R ∩ ottBlock_ball w l := hQ ▸ hx
    have c1 := ottDyn_blockUpdate_mean_sub_le hβ q hR l S T ht (w := w) σ hxQ
    have c2 := ottDyn_blockUpdate_mean_sub_le hβ q hR l S T ht (w := w) τ hxQ
    have b1 := ottBlock_gibbs_spin_sub_le hβ Λ (R ∩ ottBlock_ball w l) hστ hxQ
    rw [hQ] at c1 c2 b1
    have hsum : ∑ y ∈ (ottBlock_bdry Λ (ottRelax_block Λ l w)).filter
          (fun y ↦ y ∈ τ ∧ y ∉ σ), twoPoint β (y - x) ≤
        ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w),
          twoPoint β (y - x) * (if ¬(y ∈ σ ↔ y ∈ τ) then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : y ∈ τ ∧ y ∉ σ
      · have hne' : ¬(y ∈ σ ↔ y ∈ τ) := fun h ↦ hy.2 (h.2 hy.1)
        rw [ite_eq_left hy, ite_eq_left hne', mul_one]
      · simp only [hy, ↓reduceIte]
        exact mul_nonneg (twoPoint_nonneg β hβ _) (hind y)
    have hone : (1 : ℝ) ≤
        ∑ u ∈ ottRelax_closure Λ l w, (if ¬(u ∈ σ ↔ u ∈ τ) then (1 : ℝ) else 0) := by
      refine le_trans ?_ (Finset.single_le_sum (fun u _ ↦ hind u) hu₀)
      simp only [hne, not_false_eq_true, ↓reduceIte, le_refl]
    have ha1 := abs_le.1 c1
    have ha2 := abs_le.1 c2
    have hmul := mul_le_mul_of_nonneg_left hone (mul_nonneg zero_le_two heps)
    linarith [ha1.2, ha2.1]
  · have hag' : ∀ u ∈ ottRelax_closure Λ l w, (u ∈ σ ↔ u ∈ τ) := fun u hu ↦ by
      by_contra h
      exact hag ⟨u, hu, h⟩
    have h0 : (fun ω : ottProb_space Λ l S T ↦
        if ¬(x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ ↔
            x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w τ)
          then (1 : ℝ) else 0) = fun _ ↦ 0 := by
      funext ω
      have h1 := ottRelax_blockUpdate_congr hR l S ((ottProb_noise Λ l S T ω).code t w) w
        (hστ.trans hτ) hτ hag' hx
      simp only [h1, not_true_eq_false, ↓reduceIte]
    rw [h0, ottDyn_mean_const]
    exact add_nonneg hrhs1 (mul_nonneg (mul_nonneg zero_le_two heps) hrhs2)

/-! ### The one-step inequality -/

/-- The activity probabilities `q_w` are nonnegative. -/
theorem ottRelax_actProb_nonneg (Λ : Finset Site) (l : ℕ) (w : Site) :
    0 ≤ ottRelax_actProb Λ l w := by
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  unfold ottRelax_actProb
  exact mul_nonneg (ottConst_q_pos l).le (pow_nonneg (by linarith) _)

/-- **D1 (one step).** For `x ∈ R ⊆ Λ` and `t₀ ≤ t < T`:
`ρ_{t+1}(x) ≤ (1 - Σ_w q_w) ρ_t(x) + Σ_w q_w · c_w`, the sums running over the centres `w` with
`x ∈ B_l(w)`, where `q_w` is the probability that `w` is active and
`c_w = Σ_{y ∈ ∂Q_w} ⟨σ_0 σ_{y-x}⟩_β ρ_t(y) + 2 ε_S Σ_{u ∈ Q_w ∪ ∂Q_w} ρ_t(u)` if the closure of the
block `Q_w` lies in `R`, and `c_w = 1` otherwise. -/
theorem ottRelax_one_step {β : ℝ} (hβ : 0 ≤ β) {Λ R : Finset Site} (hR : R ⊆ Λ) (l S T : ℕ)
    {t₀ t : ℕ} (ht₀ : t₀ ≤ t) (ht : t < T) {x : Site} (hx : x ∈ R) :
    ottRelax_rho β Λ R l S T t₀ (t + 1) x ≤
      (1 - ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w) * ottRelax_rho β Λ R l S T t₀ t x +
        ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w *
          (if ottRelax_closure Λ l w ⊆ R then
            ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w),
                twoPoint β (y - x) * ottRelax_rho β Λ R l S T t₀ t y +
              2 * ottConst_epsS β l S *
                ∑ u ∈ ottRelax_closure Λ l w, ottRelax_rho β Λ R l S T t₀ t u
          else 1) := by
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  have ht1 : 1 ≤ t + 1 ∧ t + 1 ≤ T := ⟨by omega, ht⟩
  have hcen : ∀ w ∈ ottBlock_ball x l, w ∈ ottDyn_centres Λ l := fun w hw ↦
    ottDyn_mem_centres.2 ⟨x, hR hx, hw⟩
  -- the three families of observables: disagreement at time `t`, activity at the step `t + 1`,
  -- disagreement at `x` of the two block updates of `w` at the step `t + 1`
  set Dp : Site → ottProb_space Λ l S T → ℝ := fun u ω ↦
    if ¬(u ∈ ottDyn_plus Λ R l S (ottProb_noise Λ l S T ω) t₀ t ↔
        u ∈ ottDyn_minus Λ R l S (ottProb_noise Λ l S T ω) t₀ t) then 1 else 0 with hDp
  set Ac : Site → ottProb_space Λ l S T → ℝ := fun w ω ↦
    if ottDyn_active l ((ottProb_noise Λ l S T ω).coin (t + 1)) w then 1 else 0 with hAc
  set De : Site → ottProb_space Λ l S T → ℝ := fun w ω ↦
    if ¬(x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code (t + 1) w) w
          (ottDyn_plus Λ R l S (ottProb_noise Λ l S T ω) t₀ t) ↔
        x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code (t + 1) w) w
          (ottDyn_minus Λ R l S (ottProb_noise Λ l S T ω) t₀ t)) then 1 else 0 with hDe
  have hρ : ∀ u, ottRelax_rho β Λ R l S T t₀ t u =
      ottProb_mean β (ottConst_q l) Λ l S T (Dp u) := fun u ↦
    ottProb_prob_eq_mean β (ottConst_q l) Λ l S T _
  -- pointwise decomposition of the disagreement at time `t + 1`
  have hstep : ottRelax_rho β Λ R l S T t₀ (t + 1) x =
      ottProb_mean β (ottConst_q l) Λ l S T (fun ω ↦
        Dp x ω - ∑ w ∈ ottBlock_ball x l, Ac w ω * Dp x ω +
          ∑ w ∈ ottBlock_ball x l, Ac w ω * De w ω) := by
    unfold ottRelax_rho
    rw [ottProb_prob_eq_mean]
    congr 1
    funext ω
    rw [ottRelax_plus_succ Λ R l S _ ht₀, ottRelax_minus_succ Λ R l S _ ht₀]
    exact ottRelax_step_indicator Λ R l S _ _ _ _ hx
  -- the past does not read the coordinates of the step `t + 1`
  have hpast : ∀ ω ω' : ottProb_space Λ l S T,
      (∀ i, ottRelax_kind Λ l S T i ≠ (t + 1, true) → ω i = ω' i) →
        ∀ i, (ottRelax_kind Λ l S T i).1 ≤ t → ω i = ω' i := fun ω ω' h i hi ↦
    h i fun e ↦ by
      rw [e] at hi
      exact absurd hi (Nat.not_succ_le_self t)
  -- independence of the coins of the step `t + 1`
  have hB : ∀ w ∈ ottBlock_ball x l,
      ottProb_mean β (ottConst_q l) Λ l S T (fun ω ↦ Ac w ω * Dp x ω) =
        ottRelax_actProb Λ l w * ottRelax_rho β Λ R l S T t₀ t x := by
    intro w hw
    rw [hρ x]
    exact ottRelax_mean_active_mul β (ottConst_q l) Λ l S T ht1 (hcen w hw) (Dp x)
      fun ω ω' h ↦ by
        have hp := hpast ω ω' h
        simp only [hDp, ottRelax_plus_congr Λ R l S T ht₀ hp,
          ottRelax_minus_congr Λ R l S T ht₀ hp]
  have hC : ∀ w ∈ ottBlock_ball x l,
      ottProb_mean β (ottConst_q l) Λ l S T (fun ω ↦ Ac w ω * De w ω) =
        ottRelax_actProb Λ l w * ottProb_mean β (ottConst_q l) Λ l S T (De w) := by
    intro w hw
    exact ottRelax_mean_active_mul β (ottConst_q l) Λ l S T ht1 (hcen w hw) (De w)
      fun ω ω' h ↦ by
        have hp := hpast ω ω' h
        have hc := ottRelax_noise_code_congr Λ l S T (ω := ω) (ω' := ω') (t := t + 1)
          fun i hi ↦ h i (by
            rw [hi]
            exact fun e ↦ Bool.noConfusion (Prod.mk.inj e).2)
        simp only [hDe, ottRelax_plus_congr Λ R l S T ht₀ hp,
          ottRelax_minus_congr Λ R l S T ht₀ hp, hc]
  -- the bound on the block updates, conditionally on the past
  have hDe_le : ∀ w ∈ ottBlock_ball x l, ottProb_mean β (ottConst_q l) Λ l S T (De w) ≤
      if ottRelax_closure Λ l w ⊆ R then
        ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w),
            twoPoint β (y - x) * ottRelax_rho β Λ R l S T t₀ t y +
          2 * ottConst_epsS β l S *
            ∑ u ∈ ottRelax_closure Λ l w, ottRelax_rho β Λ R l S T t₀ t u
      else 1 := by
    intro w hw
    split_ifs with hcl
    · have hxb : x ∈ ottRelax_block Λ l w :=
        Finset.mem_inter.2 ⟨hR hx, ottBlock_mem_ball_comm.1 hw⟩
      have hdiag := ottDyn_mean_diag β (ottConst_q l)
        (Finset.univ.filter fun i ↦ (ottRelax_kind Λ l S T i).1 ≤ t)
        (fun ω ω' ↦
          if ¬(x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω').code (t + 1) w) w
                (ottDyn_plus Λ R l S (ottProb_noise Λ l S T ω) t₀ t) ↔
              x ∈ ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω').code (t + 1) w) w
                (ottDyn_minus Λ R l S (ottProb_noise Λ l S T ω) t₀ t)) then (1 : ℝ) else 0)
        (fun ω₁ ω₂ ω' h ↦ by
          have hp : ∀ i, (ottRelax_kind Λ l S T i).1 ≤ t → ω₁ i = ω₂ i := fun i hi ↦
            h i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
          simp only [ottRelax_plus_congr Λ R l S T ht₀ hp,
            ottRelax_minus_congr Λ R l S T ht₀ hp])
        (fun ω ω₁ ω₂ h ↦ by
          have hc := ottRelax_noise_code_congr Λ l S T (ω := ω₁) (ω' := ω₂) (t := t + 1)
            fun i hi ↦ h i fun hmem ↦ by
              have h1 := (Finset.mem_filter.1 hmem).2
              rw [hi] at h1
              exact absurd h1 (Nat.not_succ_le_self t)
          simp only [hc])
      calc ottProb_mean β (ottConst_q l) Λ l S T (De w)
          = ottProb_mean β (ottConst_q l) Λ l S T fun ω ↦
              ottProb_mean β (ottConst_q l) Λ l S T fun ω' ↦
                if ¬(x ∈ ottDyn_blockUpdate Λ R l S
                        ((ottProb_noise Λ l S T ω').code (t + 1) w) w
                        (ottDyn_plus Λ R l S (ottProb_noise Λ l S T ω) t₀ t) ↔
                      x ∈ ottDyn_blockUpdate Λ R l S
                        ((ottProb_noise Λ l S T ω').code (t + 1) w) w
                        (ottDyn_minus Λ R l S (ottProb_noise Λ l S T ω) t₀ t))
                  then (1 : ℝ) else 0 := hdiag
        _ ≤ ottProb_mean β (ottConst_q l) Λ l S T fun ω ↦
              ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w), twoPoint β (y - x) * Dp y ω +
                2 * ottConst_epsS β l S * ∑ u ∈ ottRelax_closure Λ l w, Dp u ω :=
            ottProb_mean_mono hβ hq hq1 fun ω ↦
              ottRelax_block_disagree_le hβ (ottConst_q l) hR l S T ht1 hcl
                (ottRelax_plus_subset_minus Λ R l S _ t₀ t)
                (ottRelax_minus_subset hR l S _ t₀ t) hxb
        _ = _ := by
            rw [ottRelax_mean_add, ottDyn_mean_sum_mul, ottRelax_mean_const_mul,
              ottRelax_mean_sum]
            simp only [hρ]
    · refine (ottProb_mean_mono hβ hq hq1 (G := fun _ ↦ 1) fun ω ↦ ?_).trans
        (ottProb_mean_one β (ottConst_q l) Λ l S T).le
      simp only [hDe]
      split_ifs <;> norm_num
  -- assembly
  rw [hstep, ottRelax_mean_add, ottDyn_mean_sub, ottRelax_mean_sum, ottRelax_mean_sum,
    Finset.sum_congr rfl hB, Finset.sum_congr rfl hC, ← hρ x, ← Finset.sum_mul]
  have hfin := Finset.sum_le_sum fun w hw ↦
    mul_le_mul_of_nonneg_left (hDe_le w hw) (ottRelax_actProb_nonneg Λ l w)
  linarith

/-! ### Solution of the recursion -/

/-- `q_w ≤ q`. -/
theorem ottRelax_actProb_le (Λ : Finset Site) (l : ℕ) (w : Site) :
    ottRelax_actProb Λ l w ≤ ottConst_q l := by
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  unfold ottRelax_actProb
  exact mul_le_of_le_one_right hq (pow_le_one₀ (by linarith) (by linarith))

/-- `q / 2 ≤ q_w`: at most `m = (4 l + 5)³` centres lie within sup-distance `2 l + 2` of `w`, and
`(1 - q)^m ≥ 1 - m q = 1/2` (Bernoulli). -/
theorem ottRelax_half_le_actProb (Λ : Finset Site) (l : ℕ) (w : Site) :
    ottConst_q l / 2 ≤ ottRelax_actProb Λ l w := by
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  set n := (ottDyn_centres Λ l ∩ ottBlock_ball w (2 * l + 2)).card - 1 with hn
  have hnm : n ≤ ottConst_m l := by
    have h1 : (ottDyn_centres Λ l ∩ ottBlock_ball w (2 * l + 2)).card ≤
        (ottBlock_ball w (2 * l + 2)).card := Finset.card_le_card Finset.inter_subset_right
    rw [ottBlock_card_ball] at h1
    have h2 : (2 * (2 * l + 2) + 1) ^ 3 = ottConst_m l := by
      unfold ottConst_m
      congr 1
      omega
    omega
  have hm : (0 : ℝ) < ottConst_m l := by
    exact_mod_cast (by have := ottConst_m_ge l; omega : 0 < ottConst_m l)
  have hmq : (ottConst_m l : ℝ) * ottConst_q l = 1 / 2 := by
    unfold ottConst_q
    field_simp
  have hnq : (n : ℝ) * ottConst_q l ≤ 1 / 2 := by
    rw [← hmq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hq
  have hbern := one_add_mul_le_pow (a := -ottConst_q l) (by linarith) n
  have hpow : (1 : ℝ) / 2 ≤ (1 - ottConst_q l) ^ n := by
    have e : (1 : ℝ) + -ottConst_q l = 1 - ottConst_q l := by ring
    rw [e] at hbern
    linarith
  unfold ottRelax_actProb
  rw [← hn]
  calc ottConst_q l / 2 = ottConst_q l * (1 / 2) := by ring
    _ ≤ ottConst_q l * (1 - ottConst_q l) ^ n := mul_le_mul_of_nonneg_left hpow hq

/-- `b q / 2 ≤ π_x ≤ b q` for `π_x = Σ_{w ∈ B_l(x)} q_w`. -/
theorem ottRelax_sum_actProb_mem (Λ : Finset Site) (l : ℕ) (x : Site) :
    (ottConst_b l : ℝ) * ottConst_q l / 2 ≤ ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w ∧
      ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w ≤ (ottConst_b l : ℝ) * ottConst_q l := by
  have hcard : ((ottBlock_ball x l).card : ℝ) = ottConst_b l := by
    rw [ottBlock_card_ball, ottConst_b]
  constructor
  · calc (ottConst_b l : ℝ) * ottConst_q l / 2
        = ∑ _w ∈ ottBlock_ball x l, ottConst_q l / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
      _ ≤ _ := Finset.sum_le_sum fun w _ ↦ ottRelax_half_le_actProb Λ l w
  · calc ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w
        ≤ ∑ _w ∈ ottBlock_ball x l, ottConst_q l :=
          Finset.sum_le_sum fun w _ ↦ ottRelax_actProb_le Λ l w
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- The closure of the block of `w` lies in `Λ ∩ B_{l+1}(w)`. -/
theorem ottRelax_mem_of_mem_closure {Λ : Finset Site} {l : ℕ} {w u : Site}
    (hu : u ∈ ottRelax_closure Λ l w) : u ∈ Λ ∧ u ∈ ottBlock_ball w (l + 1) := by
  rcases Finset.mem_union.1 hu with h | h
  · exact ⟨(Finset.mem_inter.1 h).1, ottBlock_ball_mono w (by omega) (Finset.mem_inter.1 h).2⟩
  · obtain ⟨⟨h1, -⟩, y, hy, hadj⟩ := ottBlock_mem_bdry.1 h
    exact ⟨h1, ottBlock_mem_ball_add (Finset.mem_inter.1 hy).2 (ottDyn_adj_mem_ball hadj)⟩

/-- The closure of a block has at most `(2 l + 3)³` sites. -/
theorem ottRelax_card_closure_le (Λ : Finset Site) (l : ℕ) (w : Site) :
    ((ottRelax_closure Λ l w).card : ℝ) ≤ (2 * (l : ℝ) + 3) ^ 3 := by
  have h : (ottRelax_closure Λ l w).card ≤ (2 * (l + 1) + 1) ^ 3 := by
    rw [← ottBlock_card_ball w (l + 1)]
    exact Finset.card_le_card fun u hu ↦ (ottRelax_mem_of_mem_closure hu).2
  have h2 : ((2 * (l + 1) + 1) ^ 3 : ℕ) = ((2 * (l : ℝ) + 3) ^ 3 : ℝ) := by
    push_cast
    ring
  rw [← h2]
  exact_mod_cast h

/-- **Contraction.** If the closures of all the blocks containing `x` lie in `R`, `ρ_t(x) ≤ a`
and `ρ_t(u) ≤ c` on these closures, then `ρ_{t+1}(x) ≤ (1 - b q / 2) a + (b q / 4) c`
(D1, B2, `ottConst_blockOK` and `ottConst_sweepOK`). -/
theorem ottRelax_one_step_le {β : ℝ} {l S : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) {Λ R : Finset Site} (hR : R ⊆ Λ) {T t₀ t : ℕ} (ht₀ : t₀ ≤ t)
    (ht : t < T) {x : Site} (hx : x ∈ R)
    (hcl : ∀ w ∈ ottBlock_ball x l, ottRelax_closure Λ l w ⊆ R) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hxa : ottRelax_rho β Λ R l S T t₀ t x ≤ a)
    (hu : ∀ w ∈ ottBlock_ball x l, ∀ u ∈ ottRelax_closure Λ l w,
      ottRelax_rho β Λ R l S T t₀ t u ≤ c) :
    ottRelax_rho β Λ R l S T t₀ (t + 1) x ≤
      (1 - (ottConst_b l : ℝ) * ottConst_q l / 2) * a +
        (ottConst_b l : ℝ) * ottConst_q l / 4 * c := by
  have hβ : 0 ≤ β := hB.1.le
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have heps := ottRelax_epsS_nonneg β l S
  have hl3 : (0 : ℝ) < (2 * (l : ℝ) + 3) ^ 3 := by positivity
  have hbcast : (ottConst_b l : ℝ) = (2 * (l : ℝ) + 1) ^ 3 := by
    unfold ottConst_b
    push_cast
    ring
  obtain ⟨hπ1, hπ2⟩ := ottRelax_sum_actProb_mem Λ l x
  have hbq := ottConst_b_mul_q_le l
  have hstep := ottRelax_one_step hβ hR l S T ht₀ ht hx
  -- the term of the centre `w`
  have hterm : ∀ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w *
      (if ottRelax_closure Λ l w ⊆ R then
        ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w),
            twoPoint β (y - x) * ottRelax_rho β Λ R l S T t₀ t y +
          2 * ottConst_epsS β l S *
            ∑ u ∈ ottRelax_closure Λ l w, ottRelax_rho β Λ R l S T t₀ t u
      else 1) ≤
      ottConst_q l * ((∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l), twoPoint β (y - x) +
        2 * ottConst_epsS β l S * (2 * (l : ℝ) + 3) ^ 3) * c) := by
    intro w hw
    rw [ite_eq_left (hcl w hw)]
    have h1 : ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w),
        twoPoint β (y - x) * ottRelax_rho β Λ R l S T t₀ t y ≤
        (∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l), twoPoint β (y - x)) * c := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
        (hu w hw y (Finset.mem_union_right _ hy)) (twoPoint_nonneg β hβ _)
    have h2 : ∑ u ∈ ottRelax_closure Λ l w, ottRelax_rho β Λ R l S T t₀ t u ≤
        (2 * (l : ℝ) + 3) ^ 3 * c := by
      calc ∑ u ∈ ottRelax_closure Λ l w, ottRelax_rho β Λ R l S T t₀ t u
          ≤ ∑ _u ∈ ottRelax_closure Λ l w, c := Finset.sum_le_sum fun u hu' ↦ hu w hw u hu'
        _ = (ottRelax_closure Λ l w).card * c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (ottRelax_card_closure_le Λ l w) hc
    have h3 : 0 ≤ ∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l), twoPoint β (y - x) :=
      Finset.sum_nonneg fun y _ ↦ twoPoint_nonneg β hβ _
    have h4 : ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w),
          twoPoint β (y - x) * ottRelax_rho β Λ R l S T t₀ t y +
        2 * ottConst_epsS β l S *
          ∑ u ∈ ottRelax_closure Λ l w, ottRelax_rho β Λ R l S T t₀ t u ≤
        (∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l), twoPoint β (y - x) +
          2 * ottConst_epsS β l S * (2 * (l : ℝ) + 3) ^ 3) * c := by
      have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two heps)
      nlinarith [h1, h5]
    have h6 : 0 ≤ (∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l), twoPoint β (y - x) +
        2 * ottConst_epsS β l S * (2 * (l : ℝ) + 3) ^ 3) * c :=
      mul_nonneg (add_nonneg h3 (by positivity)) hc
    exact (mul_le_mul_of_nonneg_left h4 (ottRelax_actProb_nonneg Λ l w)).trans
      (mul_le_mul_of_nonneg_right (ottRelax_actProb_le Λ l w) h6)
  -- the sum over the centres
  have hB2 := ottBlock_sum_bdry_twoPoint_le hβ hB.2.1 Λ l x
  have hχ : 6 * (2 * (l : ℝ) + 1) ^ 2 * ottConst_chi β ≤ (ottConst_b l : ℝ) / 8 := by
    rw [hbcast]
    have h := mul_le_mul_of_nonneg_left hB.2.2 (by positivity : (0 : ℝ) ≤ (2 * (l : ℝ) + 1) ^ 2)
    nlinarith [h]
  have hε : 2 * ottConst_epsS β l S * (2 * (l : ℝ) + 3) ^ 3 ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_right hS hl3.le
    have e : 1 / (16 * (2 * (l : ℝ) + 3) ^ 3) * (2 * (l : ℝ) + 3) ^ 3 = 1 / 16 := by
      field_simp
    rw [e] at h
    linarith
  have hcard : ((ottBlock_ball x l).card : ℝ) = ottConst_b l := by
    rw [ottBlock_card_ball, ottConst_b]
  have hb0 : (0 : ℝ) ≤ ottConst_b l := Nat.cast_nonneg _
  have hsum : ∑ w ∈ ottBlock_ball x l, ottConst_q l *
      ((∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l), twoPoint β (y - x) +
        2 * ottConst_epsS β l S * (2 * (l : ℝ) + 3) ^ 3) * c) =
      ottConst_q l * c *
        (∑ w ∈ ottBlock_ball x l, ∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l),
            twoPoint β (y - x) +
          (ottConst_b l : ℝ) * (2 * ottConst_epsS β l S * (2 * (l : ℝ) + 3) ^ 3)) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, hcard]
    ring
  have hgain : ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w *
      (if ottRelax_closure Λ l w ⊆ R then
        ∑ y ∈ ottBlock_bdry Λ (ottRelax_block Λ l w),
            twoPoint β (y - x) * ottRelax_rho β Λ R l S T t₀ t y +
          2 * ottConst_epsS β l S *
            ∑ u ∈ ottRelax_closure Λ l w, ottRelax_rho β Λ R l S T t₀ t u
      else 1) ≤ (ottConst_b l : ℝ) * ottConst_q l / 4 * c := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [hsum]
    have h7 : ∑ w ∈ ottBlock_ball x l, ∑ y ∈ ottBlock_bdry Λ (Λ ∩ ottBlock_ball w l),
          twoPoint β (y - x) +
        (ottConst_b l : ℝ) * (2 * ottConst_epsS β l S * (2 * (l : ℝ) + 3) ^ 3) ≤
        (ottConst_b l : ℝ) / 4 := by
      have h8 := mul_le_mul_of_nonneg_left hε hb0
      linarith
    have h9 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hq hc)
    linarith
  have hkeep : (1 - ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w) *
      ottRelax_rho β Λ R l S T t₀ t x ≤ (1 - (ottConst_b l : ℝ) * ottConst_q l / 2) * a := by
    have h8 : 0 ≤ 1 - ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w := by linarith
    calc (1 - ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w) *
          ottRelax_rho β Λ R l S T t₀ t x
        ≤ (1 - ∑ w ∈ ottBlock_ball x l, ottRelax_actProb Λ l w) * a :=
          mul_le_mul_of_nonneg_left hxa h8
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ha
  linarith

/-- The arithmetic of one induction step: with `s = b q ∈ [0, 1/2]` and `λ = 1 - s/4`,
`(1 - s/2) (L + 4 λ M) + (s/4) (L + 4 M) ≤ λ L + 4 λ M` for `M ≥ 0`. -/
theorem ottRelax_contract_arith {s L M : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) (hM : 0 ≤ M) :
    (1 - s / 2) * (L + 4 * (M * (1 - s / 4))) + s / 4 * (L + 4 * M) ≤
      L * (1 - s / 4) + 4 * (M * (1 - s / 4)) := by
  have h : 0 ≤ s * M * (1 - s / 2) := mul_nonneg (mul_nonneg hs0 hM) (by linarith)
  nlinarith [h]

/-- **D, induction.** If every site of `Λ` within sup-distance `j (2 l + 1)` of `x ∈ R` lies in
`R`, then `ρ_{t₀ + n}(x) ≤ λ^n + 4 λ^j`. -/
theorem ottRelax_rho_le_aux {β : ℝ} {l S : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) {Λ R : Finset Site} (hR : R ⊆ Λ) (T t₀ : ℕ) :
    ∀ (n : ℕ) (x : Site) (j : ℕ), x ∈ R → t₀ + n ≤ T →
      (∀ y ∈ Λ, y ∈ ottBlock_ball x (j * (2 * l + 1)) → y ∈ R) →
      ottRelax_rho β Λ R l S T t₀ (t₀ + n) x ≤ ottConst_lam l ^ n + 4 * ottConst_lam l ^ j := by
  have hβ : 0 ≤ β := hB.1.le
  have hq : 0 ≤ ottConst_q l := (ottConst_q_pos l).le
  have hq1 : ottConst_q l ≤ 1 := (ottConst_q_le_half l).trans (by norm_num)
  have hlam : 0 ≤ ottConst_lam l := (ottConst_lam_pos l).le
  have hbq := ottConst_b_mul_q_le l
  have hbq0 : 0 ≤ (ottConst_b l : ℝ) * ottConst_q l := mul_nonneg (Nat.cast_nonneg _) hq
  have hone : ∀ (t : ℕ) (x : Site), ottRelax_rho β Λ R l S T t₀ t x ≤ 1 := fun t x ↦
    ottProb_prob_le_one hβ hq hq1 _
  intro n
  induction n with
  | zero =>
    intro x j _ _ _
    have h := pow_nonneg hlam j
    rw [pow_zero]
    linarith [hone (t₀ + 0) x]
  | succ n ih =>
    intro x j hx hT hd
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h := pow_nonneg hlam (n + 1)
      rw [pow_zero]
      linarith [hone (t₀ + (n + 1)) x]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hrad : (j' + 1) * (2 * l + 1) = 2 * l + 1 + j' * (2 * l + 1) := by ring
      -- all sites of the closures of the blocks containing `x` are deep in `R`
      have hdeep : ∀ w ∈ ottBlock_ball x l, ∀ u ∈ ottRelax_closure Λ l w,
          u ∈ ottBlock_ball x (2 * l + 1) := by
        intro w hw u hu
        exact ottBlock_ball_mono x (by omega)
          (ottBlock_mem_ball_add hw (ottRelax_mem_of_mem_closure hu).2)
      have hcl : ∀ w ∈ ottBlock_ball x l, ottRelax_closure Λ l w ⊆ R := by
        intro w hw u hu
        refine hd u (ottRelax_mem_of_mem_closure hu).1 ?_
        rw [hrad]
        exact ottBlock_ball_mono x (by omega) (hdeep w hw u hu)
      have hu : ∀ w ∈ ottBlock_ball x l, ∀ u ∈ ottRelax_closure Λ l w,
          ottRelax_rho β Λ R l S T t₀ (t₀ + n) u ≤
            ottConst_lam l ^ n + 4 * ottConst_lam l ^ j' := by
        intro w hw u hu
        refine ih u j' (hcl w hw hu) (by omega) fun y hy hyu ↦ hd y hy ?_
        rw [hrad]
        exact ottBlock_mem_ball_add (hdeep w hw u hu) hyu
      have hxa := ih x (j' + 1) hx (by omega) hd
      have hLn := pow_nonneg hlam n
      have hMj := pow_nonneg hlam j'
      have hMj1 := pow_nonneg hlam (j' + 1)
      have hstep := ottRelax_one_step_le hB hS hR (t₀ := t₀) (t := t₀ + n) (by omega)
        (by omega) hx hcl (a := ottConst_lam l ^ n + 4 * ottConst_lam l ^ (j' + 1))
        (c := ottConst_lam l ^ n + 4 * ottConst_lam l ^ j') (by linarith) (by linarith) hxa hu
      refine hstep.trans ?_
      have harith := ottRelax_contract_arith (L := ottConst_lam l ^ n)
        (M := ottConst_lam l ^ j') hbq0 hbq hMj
      rw [pow_succ, pow_succ]
      unfold ottConst_lam at harith ⊢
      linarith [harith]

/-- **D (relaxation).** Let `ottConst_blockOK β l` and `ottConst_sweepOK β l S` hold, `R ⊆ Λ`,
`t₀ ≤ t ≤ T`, `x ∈ R`, and suppose every site of `Λ` within sup-distance `d` of `x` lies in `R`.
Then the local chains on `R` started at time `t₀` disagree at `x` at time `t` with probability at
most `λ^{t - t₀} + 4 λ^{⌊d / (2 l + 2)⌋ - 2}` (natural-number subtraction in the exponent). -/
theorem ottRelax_rho_le {β : ℝ} {l S : ℕ} (hB : ottConst_blockOK β l)
    (hS : ottConst_sweepOK β l S) {Λ R : Finset Site} (hR : R ⊆ Λ) {T t₀ t : ℕ} (ht₀ : t₀ ≤ t)
    (ht : t ≤ T) {x : Site} (hx : x ∈ R) (d : ℕ)
    (hd : ∀ y ∈ Λ, y ∈ ottBlock_ball x d → y ∈ R) :
    ottRelax_rho β Λ R l S T t₀ t x ≤
      ottConst_lam l ^ (t - t₀) + 4 * ottConst_lam l ^ (d / (2 * l + 2) - 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht₀
  rw [Nat.add_sub_cancel_left]
  have haux := ottRelax_rho_le_aux hB hS hR T t₀ n x (d / (2 * l + 1)) hx ht fun y hy hyx ↦
    hd y hy (ottBlock_ball_mono x (Nat.div_mul_le_self d (2 * l + 1)) hyx)
  have hexp : d / (2 * l + 2) - 2 ≤ d / (2 * l + 1) :=
    (Nat.sub_le _ _).trans (Nat.div_le_div_left (by omega) (by omega))
  have hpow : ottConst_lam l ^ (d / (2 * l + 1)) ≤ ottConst_lam l ^ (d / (2 * l + 2) - 2) :=
    pow_le_pow_of_le_one (ottConst_lam_pos l).le (ottConst_lam_lt_one l).le hexp
  linarith

end Ising3D
