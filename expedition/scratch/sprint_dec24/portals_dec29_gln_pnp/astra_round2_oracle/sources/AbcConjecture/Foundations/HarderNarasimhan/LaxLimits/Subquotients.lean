module

public import AbcConjecture.Foundations.HarderNarasimhan.LaxLimits.RestrictionMaps
public import AbcConjecture.Foundations.HarderNarasimhan.FiberContinuity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LaxLimits
open HCone HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) (s : OnePoint K)

omit [Infinite K] in
theorem lax_intPart {M' : FiniteLengthSystem.{0} K} (π : Lax M M') {x : M.F} {y : M'.F}
    (h : ∀ a, π.app Unit (x.step a) ≤ y.step a) (R : ℕ) (a : ℝ) :
    π.app Unit ((intPart R x).step a) ≤ (intPart R y).step a := by
  simp only [intPart, Fil.round_step, Fil.step_clip_eq_ite]
  split_ifs
  exacts [le_top, h _, (π.app_bot Unit).le]

theorem lax_hLev {M' : FiniteLengthSystem.{0} K} (π : Lax M M') (Λ : Lev K) (z' : OnePoint K → FiberFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (f : ℕ) (a : ℝ) :
    π.app Unit ((hLev Λ N z s f).step a) ≤ (hLev Λ N z' s f).step a := by
  classical
  have hQ : Λ.Q f ≠ 0 := (Λ.Q_pos f).ne'
  rw [hLev, hLev, Fil.smul_step (inv_ne_zero hQ), Fil.smul_step (inv_ne_zero hQ)]
  refine π.hn_le (levData Λ N z f) (levData Λ N z' f) rfl (fun v b => ?_) (pt_ne_zero _) _
  refine lax_intPart π (fun c => ?_) _ b
  rw [Fil.smul_step hQ, Fil.smul_step hQ]
  obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (Finset.equivFin _ |>.symm v).2
  refine hz _ ?_ _
  rwa [← e, Lev.up_root]

theorem lax {M' : FiniteLengthSystem.{0} K} (π : Lax M M') (z' : OnePoint K → FiberFiltration M')
    (hz : ∀ v ∈ N, ∀ a, π.app Unit ((z v).step a) ≤ (z' v).step a) (a : ℝ) :
    π.app Unit ((hInf p N z s).step a) ≤ (hInf p N z' s).step a :=
  Fil.map_step_le_of_tendsto (π.app Unit).mono (fun _ _ h => π.lip h) (tendsto_hLev p N z s) (tendsto_hLev p N z' s)
    (lax_hLev N z s π _ z' hz) a

theorem sum_inner_le (V : FiberFiltration M) : ∑ v ∈ N, ip V (z v) ≤ ip V (hInf p N z s) := by
  simpa only [coneInner_comm V] using hInf_pos p N z s V

theorem hInf_res_bot (A : Lat M) (hA : ip (Fil.ind A) (hInf p N z s) ≤ ∑ v ∈ N, ip (Fil.ind A) (z v)) :
    hInf p N (fun v => inducedFiltration₂ A ⊥ bot_le (z v)) s = inducedFiltration₂ A ⊥ bot_le (hInf p N z s) := by
  obtain ⟨π, hπ⟩ := exists_lax_incl A
  refine Fil.eq_of_step_le_of_mean (fun a => ?_) ?_
  · have := lax p N (fun v => inducedFiltration₂ A ⊥ bot_le (z v)) s π z (fun v _ b => by rw [inducedFiltration_step, hπ]; exact inf_le_left) a
    obtain ⟨T, hT⟩ := res_surjective A ⊥ bot_le Unit ((hInf p N (fun v => inducedFiltration₂ A ⊥ bot_le (z v)) s).step a)
    rw [← hT, hπ, directSumSub_unit_eq] at this
    rw [← hT, ← res_inf_self]
    exact (res A ⊥ bot_le Unit).mono this
  · simpa only [hInf_mean, mean_inducedFiltration, Fil.ind_bot, coneInner_zero_left, sub_zero] using hA

theorem gr_step_le {M' : FiniteLengthSystem.{0} K} {J : Type} (A : J → Lat M) (ρ : ∀ j, Lax (sq (A j) ⊥ bot_le) M')
    (gr : Lat M → Lat M') (hgr : ∀ S H, gr S ≤ H ↔ ∀ j, (ρ j).app Unit (res (A j) ⊥ bot_le Unit S) ≤ H)
    (hA : ∀ j, ip (Fil.ind (A j)) (hInf p N z s) ≤ ∑ v ∈ N, ip (Fil.ind (A j)) (z v))
    (z' : OnePoint K → FiberFiltration M') (hz : ∀ v a, (z' v).step a = gr ((z v).step a)) (a : ℝ) :
    gr ((hInf p N z s).step a) ≤ (hInf p N z' s).step a := by
  refine (hgr _ _).2 fun j => ?_
  rw [← inducedFiltration_step, ← hInf_res_bot p N z s (A j) (hA j)]
  exact lax p N _ s (ρ j) z' (fun v _ b => (hgr _ _).1 (hz v b).ge j) a

theorem within_hInf {R : ℝ} (hz : ∀ v ∈ N, (z v).Within R) : (hInf p N z s).Within (N.card * R) := by
  have const : ∀ c : ℝ, hInf p N (fun _ => (Fil.const c : FiberFiltration M)) s = Fil.const (N.card * c) := fun c => by
    have := hInf_addConst p N (fun _ => (0 : FiberFiltration M)) s fun _ => c
    simpa only [hInf_zero, Fil.zero_addConst, Finset.sum_const, nsmul_eq_mul] using this
  refine Fil.within_iff.2 ⟨fun a => ?_, fun a => ?_⟩
  · rw [← mul_neg, ← const]
    exact hInf_mono p N _ _ s (fun v hv => (Fil.within_iff.1 (hz v hv)).1) a
  · rw [← const]
    exact hInf_mono p N _ _ s (fun v hv => (Fil.within_iff.1 (hz v hv)).2) a

theorem sq_bounded {R : ℝ} (hR : 0 ≤ R) (hz : ∀ v ∈ N, (z v).Within R) (O : Lat M) :
    dist (inducedFiltration₂ ⊤ O le_top (hInf p N z s)) (hInf p N (fun v => inducedFiltration₂ ⊤ O le_top (z v)) s) ^ 2 ≤
      2 * (N.card * R) * (2 * ∑ v ∈ N, nrm (z v)) * √(FiniteLengthSystem.lg O) := by
  obtain ⟨π, hπ⟩ := exists_lax_quot O
  have le := lax p N z s π (fun v => inducedFiltration₂ ⊤ O le_top (z v)) fun v _ a => by rw [hπ, inducedFiltration_step]
  rw [hπ] at le
  refine (Fil.dist_sq_le_of_step_le (within_inducedFiltration _ _ _ (within_hInf p N z s hz))
    (within_hInf p N _ s fun v hv => within_inducedFiltration _ _ _ (hz v hv)) le).trans ?_
  rw [mul_assoc (2 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have nO : nrm (Fil.ind O) = √(FiniteLengthSystem.lg O) := by
    rw [← FiniteLengthSystem.val_eq_length, ← Fil.nrm_ind_sq, Real.sqrt_sq (nrm_nonneg _)]
  have h₁ : ip (Fil.ind O) (hInf p N z s) ≤ √(FiniteLengthSystem.lg O) * ∑ v ∈ N, nrm (z v) :=
    (le_abs_self _).trans ((abs_coneInner_le _ _).trans
      (nO ▸ mul_le_mul_of_nonneg_left (nrm_hInf_le p N z s) (nrm_nonneg _)))
  have h₂ : -∑ v ∈ N, ip (Fil.ind O) (z v) ≤ √(FiniteLengthSystem.lg O) * ∑ v ∈ N, nrm (z v) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => (neg_le_abs _).trans (nO ▸ abs_coneInner_le _ _)
  simp only [hInf_mean, mean_inducedFiltration, Fil.ind_top, Fil.inner_const_left, one_mul, Finset.sum_sub_distrib]
  linarith

omit [Infinite K] in
theorem exists_sum_dist_clip_lt {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∑ v ∈ N, dist (z v) ((z v).clip A) < ε := by
  have := tendsto_finsetSum N fun v _ => Fil.tendsto_dist_clip (z v)
  rw [Finset.sum_const_zero] at this
  obtain ⟨n, hn⟩ := (this.eventually_lt_const hε).exists
  exact ⟨n, hn⟩

end AbcFoundations.JetTheory.LaxLimits
