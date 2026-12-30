import Mathlib
import ZilberPink.ModularCurves.Analysis.DominationMonotonicity
import ZilberPink.ModularCurves.Analysis.CoverGrouping
import ZilberPink.ModularCurves.Analysis.CompactCover
import ZilberPink.ModularCurves.Analysis.TaylorEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.A.DominationCoverEstimate

open Metric ZilberPinkModularCurves.A.FlatTaylorEstimate

noncomputable section

theorem re_im_near {z ζ : ℂ} {s : ℝ} (h : z ∈ ball ζ s) : |z.re - ζ.re| < s ∧ |z.im - ζ.im| < s := by
  rw [mem_ball, dist_eq_norm] at h
  exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - ζ)) h,
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - ζ)) h⟩

theorem ball_sub_Hc {ζ : ℂ} {s : ℝ} (h : s ≤ ζ.im) : ball ζ s ⊆ UpperHalfPlaneSet₅ := fun z hz => by
  have := (re_im_near hz).2
  show 0 < z.im
  rw [abs_lt] at this
  linarith

def boxQ (y1 : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ y1 ≤ u.im ∧ u.im ≤ y1 + 1}

theorem isCompact_unitBox (y1 : ℝ) : IsCompact (boxQ y1) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|y1| + 2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1]
    have : |u.im| ≤ |y1| + 1 := by
      rw [abs_le]
      constructor <;> cases abs_cases y1 <;> linarith
    linarith

theorem strip_cover (h6 : A6) (h7 : TaylorDominationHalfStrip) (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ UpperHalfPlaneSet₅, c a u α = polynomialPeriodicSum g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ UpperHalfPlaneSet₅, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → ∀ y0 y1 : ℝ,
      Cov c r η (R ∩ {u | y0 ≤ u.im ∧ u.im ≤ y1})
        ((max (y1 - y0) 0 + 2) * (D * r⁻¹ ^ 2 * Real.log (1 / η))) := by
  obtain ⟨μ, κ, h7'⟩ := h7 N δ g hg
  set κ1 := max κ 1 with hκ1
  have hκ1' : 1 ≤ κ1 := le_max_right _ _
  obtain ⟨C6, hC6⟩ := h6 μ κ1 m p
  have hθ : 0 < theta μ κ1 := theta_pos μ κ1 hκ1'
  have hθ1 : theta μ κ1 ≤ 1 := theta_le_one μ κ1 hκ1'
  have hε : 0 < theta μ κ1 * (1 / 4) / 2 := by positivity
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_unitBox 1) hε
  refine ⟨max ((htf.toFinset.card : ℝ) * C6) 0, le_max_right _ _, ?_⟩
  intro ι _ J _ c w r η hι hJ hc hne hr0 hr1 hη0 hη1 y0 y1
  have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  have hNn : 0 ≤ r⁻¹ ^ 2 * Real.log (1 / η) := by positivity
  have hball : ∀ ζ0 ∈ R, Cov c r η (ball ζ0 (theta μ κ1 * (1 / 4) / 2))
      (C6 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro ζ0 hζ0
    obtain ⟨hre0, hre1, him⟩ := hζ0
    have hsub3 : ball ζ0 (3 * (1 / 4)) ⊆ UpperHalfPlaneSet₅ := ball_sub_Hc (by linarith)
    apply hC6 ι J c ζ0 (1 / 4) r η hι hJ (by norm_num) ?_ ?_ hr0 hr1 hη0 hη1
    · intro a α
      by_cases hz : ∃ u ∈ UpperHalfPlaneSet₅, polynomialPeriodicSum g (w a α) u ≠ 0
      · right
        intro ζ hζ
        obtain ⟨hr, hi⟩ := re_im_near hζ
        rw [abs_lt] at hr hi
        have hζR : ζ ∈ WideHalfStrip := ⟨by nlinarith, by nlinarith, by nlinarith⟩
        have htd := taylorDominationMono_holds _ _ _ _ _ _ _ (h7' (w a α) hz ζ hζR) le_rfl (le_max_left κ 1)
        refine taylorDomination_congr ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open (by norm_num) (ball_sub_Hc ?_) (fun u hu => (hc a α u hu).symm) htd
        have : (3 : ℝ) / 4 ≤ ζ.im := hζR.2.2
        linarith
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (hsub3 hz')]
        exact hz z (hsub3 hz')
    · intro a
      obtain ⟨α, u, hu, hune⟩ := hne a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ UpperHalfPlaneSet₅, polynomialPeriodicSum g (w a α) u ≠ 0 := ⟨u, hu, by rwa [← hc a α u hu]⟩
      have hζR : ζ0 ∈ WideHalfStrip := ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨-, -, l, -, hal, -⟩ := h7' (w a α) hz ζ0 hζR
      by_contra hall
      push Not at hall
      apply hal
      refine aC_eq_zero_of_ball (s := 3 * (1 / 4)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (hsub3 hz')]
      exact hall z hz'
  have hbox : ∀ y1 : ℝ, 1 ≤ y1 → Cov c r η (boxQ y1)
      (max ((htf.toFinset.card : ℝ) * C6) 0 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro y1 hy1
    let e := htf.toFinset.equivFin
    let ctr : Fin htf.toFinset.card → ℂ :=
      fun j => ((e.symm j : htf.toFinset) : ℂ) + ((y1 - 1 : ℝ) : ℂ) * Complex.I
    have hctr : ∀ j, ctr j ∈ R := fun j => by
      obtain ⟨h1, h2, h3, -⟩ := hts (htf.mem_toFinset.1 (e.symm j).2)
      refine ⟨?_, ?_, ?_⟩ <;> simp [ctr] <;> linarith
    have hU := Cov_iUnion_holds ι J c r η htf.toFinset.card
      (fun j => ball (ctr j) (theta μ κ1 * (1 / 4) / 2))
      (fun _ => C6 * r⁻¹ ^ 2 * Real.log (1 / η)) (fun j => hball (ctr j) (hctr j))
    refine cov_mono_set c r η hU ?_ ?_
    · intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have hz1 : z - ((y1 - 1 : ℝ) : ℂ) * Complex.I ∈ boxQ 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz1)
      refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
      show z ∈ ball (((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) +
        ((y1 - 1 : ℝ) : ℂ) * Complex.I) _
      rw [Equiv.symm_apply_apply]
      rw [mem_ball, dist_eq_norm] at hzx ⊢
      convert hzx using 2
      simp only
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := le_max_left ((htf.toFinset.card : ℝ) * C6) 0
      nlinarith
  obtain ⟨S, hS, hSm⟩ := int_count 1 y0 y1 one_pos
  have := cov_group c r η (R ∩ {u | y0 ≤ u.im ∧ u.im ≤ y1}) (fun u => ⌊u.im / 1⌋) S
    (max (y1 - y0) 0 + 2) (max ((htf.toFinset.card : ℝ) * C6) 0 * r⁻¹ ^ 2 * Real.log (1 / η))
    (fun u hu => hSm u.im hu.2.1 hu.2.2) (by simpa using hS) (by positivity) ?_
  · convert this using 1
  · intro n _
    refine cov_mono_set c r η (hbox (max (n : ℝ) 1) (le_max_right _ _)) ?_ le_rfl
    rintro u ⟨⟨⟨h1, h2, h3⟩, -⟩, hn⟩
    simp only [div_one] at hn
    have hfl := Int.floor_le u.im
    have hlt := Int.lt_floor_add_one u.im
    rw [hn] at hfl hlt
    have hn1 : (1 : ℝ) ≤ n := by
      have : (1 : ℤ) ≤ n := by
        rw [← hn]
        exact Int.le_floor.2 (by simpa using h3)
      exact_mod_cast this
    rw [max_eq_left hn1]
    exact ⟨h1, h2, hfl, by linarith⟩

end

end ZilberPinkModularCurves.A.DominationCoverEstimate
