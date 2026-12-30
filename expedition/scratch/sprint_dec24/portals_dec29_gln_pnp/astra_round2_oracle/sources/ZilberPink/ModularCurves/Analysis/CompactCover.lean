import Mathlib
import ZilberPink.ModularCurves.Analysis.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.DominationCoverEstimate

open Metric

noncomputable section

theorem mono_kappa {μ : ℕ} {κ κ' ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (hρ : 0 ≤ ρ) (h : κ ≤ κ')
    (htd : TaylorDomination μ κ ρ f ζ) : TaylorDomination μ κ' ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1.trans h, hd, l, hl, ha, fun t ht => (hb t ht).trans ?_⟩
  have h0 : 0 ≤ ‖aC l f ζ‖ * ρ ^ l := by positivity
  nlinarith

theorem taylorDomination_congr {μ : ℕ} {κ ρ : ℝ} {f f' : ℂ → ℂ} {ζ : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hρ : 0 < ρ) (hsub : ball ζ (2 * ρ) ⊆ O) (heq : Set.EqOn f f' O) (htd : TaylorDomination μ κ ρ f ζ) :
    TaylorDomination μ κ ρ f' ζ := by
  have hζ : ζ ∈ O := hsub (mem_ball_self (by linarith))
  have hev : f =ᶠ[nhds ζ] f' := Filter.eventuallyEq_of_mem (hO.mem_nhds hζ) heq
  have haC : ∀ l : ℕ, aC l f ζ = aC l f' ζ := fun l => by
    unfold ZilberPinkModularCurves.aC
    rw [hev.iteratedDeriv_eq l]
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1, hd.congr (fun x hx => (heq (hsub hx)).symm), l, hl, by rwa [← haC l], ?_⟩
  intro t ht
  have ht' : t ∈ ball ζ (2 * ρ) := by
    rw [mem_closedBall] at ht
    rw [mem_ball]
    linarith
  rw [← heq (hsub ht'), ← haC l]
  exact hb t ht

theorem aC_eq_zero_of_ball {f : ℂ → ℂ} {ζ : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ ball ζ s, f z = 0) (l : ℕ) : aC l f ζ = 0 := by
  have hev : f =ᶠ[nhds ζ] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) (fun z hz => h z hz)
  unfold ZilberPinkModularCurves.aC
  rw [hev.iteratedDeriv_eq l]
  simp

theorem theta_le_one (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : theta μ κ ≤ 1 := by
  unfold theta
  have h8 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

end

end ZilberPinkModularCurves.A.DominationCoverEstimate

namespace ZilberPinkModularCurves.A

open Metric ZilberPinkModularCurves.A.DominationCoverEstimate

theorem discCover_of_localCover (h1 : TaylorDominationCompact) (h6 : A6) (hmono : ZilberPinkModularCurves.Cov_mono) (hun : ZilberPinkModularCurves.Cov_iUnion) : DiscCover := by
  intro N g m p hg
  obtain ⟨μ, κ, hTD⟩ := h1 N g (ball 0 1) (closedBall 0 (1 / 2)) (1 / 8) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hg
    (isCompact_closedBall _ _) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith))
  set κ1 := max κ 1 with hκ1
  have hκ1' : 1 ≤ κ1 := le_max_right _ _
  obtain ⟨C6, hC6⟩ := h6 μ κ1 m p
  have hθ : 0 < theta μ κ1 := theta_pos μ κ1 hκ1'
  have hθ1 : theta μ κ1 ≤ 1 := theta_le_one μ κ1 hκ1'
  have hε : 0 < theta μ κ1 * (1 / 8) / 2 := by positivity
  obtain ⟨t, hts, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (1 / 4)) hε
  refine ⟨(htf.toFinset.card : ℝ) * C6, ?_⟩
  intro ι _ J _ c w r η hι hJ hc hne hr0 hr1 hη0 hη1
  let e := htf.toFinset.equivFin
  let ctr : Fin htf.toFinset.card → ℂ := fun j => ((e.symm j : htf.toFinset) : ℂ)
  have hctr : ∀ j, ctr j ∈ closedBall (0 : ℂ) (1 / 4) := fun j =>
    hts (htf.mem_toFinset.1 (e.symm j).2)
  have hloc : ∀ j, Cov c r η (ball (ctr j) (theta μ κ1 * (1 / 8) / 2))
      (C6 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro j
    have hz0 := hctr j
    rw [mem_closedBall] at hz0
    have hsub3 : ball (ctr j) (3 * (1 / 8)) ⊆ ball 0 1 := ball_subset_ball' (by linarith)
    apply hC6 ι J c (ctr j) (1 / 8) r η hι hJ (by norm_num) ?_ ?_ hr0 hr1 hη0 hη1
    · intro a α
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0
      · right
        intro ζ hζ
        have hζK : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_ball] at hζ
          rw [mem_closedBall]
          have := dist_triangle ζ (ctr j) 0
          nlinarith
        have htd := mono_kappa (by norm_num) (le_max_left κ 1) (hTD (w a α) hz ζ hζK)
        refine taylorDomination_congr isOpen_ball (by norm_num) ?_ (fun q hq => (hc a α q hq).symm) htd
        rw [mem_closedBall] at hζK
        exact ball_subset_ball' (by linarith)
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (hsub3 hz')]
        exact hz z (hsub3 hz')
    · intro a
      obtain ⟨α, q, hq, hqne⟩ := hne a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0 :=
        ⟨q, hq, by rwa [← hc a α q hq]⟩
      have hζK : ctr j ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall]
        linarith
      obtain ⟨-, -, l, -, hal, -⟩ := hTD (w a α) hz (ctr j) hζK
      by_contra hall
      push Not at hall
      apply hal
      refine aC_eq_zero_of_ball (s := 3 * (1 / 8)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (hsub3 hz')]
      exact hall z hz'
  have hU := hun ι J c r η htf.toFinset.card (fun j => ball (ctr j) (theta μ κ1 * (1 / 8) / 2))
    (fun _ => C6 * r⁻¹ ^ 2 * Real.log (1 / η)) hloc
  refine hmono ι J c r r η η _ _ _ _ le_rfl le_rfl ?_ ?_ hU
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
    refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
    show z ∈ ball ((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) _
    rw [Equiv.symm_apply_apply]
    exact hzx
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    ring

end ZilberPinkModularCurves.A
