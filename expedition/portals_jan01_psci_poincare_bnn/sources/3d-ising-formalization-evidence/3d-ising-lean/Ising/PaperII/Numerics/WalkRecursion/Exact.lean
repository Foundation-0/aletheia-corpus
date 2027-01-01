import Ising.PaperII.Numerics.WalkRecursion.Step

/-!
# Stage SawT: exactness of the recursion (steps 5 and 6)

`evidence/compnote_2026_12_03/ANCHOR.md`, steps 5 and 6.

* `sawT_R_zero`, `sawT_R_succ`, `sawT_R_one`: the recursion unfolded; budget one returns the
  activity `z Y^{d u}` of the site.
* `sawT_exact_ball`, `sawT_exact` (**step 5, exactness**): for every finite `V` containing the
  ball of radius `r - 1` about `u`, the recursion with budget `r` agrees with the occupation
  ratio `𝓡_{V∖P}(u; d)` in all coefficients of index at most `r`. The induction is on `r`,
  for all `P`, `d`, `u` at once: budget one is computed directly, and for budget `r + 1 ≥ 2`
  the six neighbours of `u` lie in `V`, the children agree with the exact ratios through order
  `z^r` by induction (`ball(u + δ, r - 1) ⊆ ball(u, r)`), `sawT_step_congr` lifts this to order
  `z^{r+1}` and `sawT_step_ratio` (telescoping) identifies the result.
  The hypotheses `u ∈ V`, `u ∉ P` of the planned statement are not needed: `sawT_exact_ball`
  is the statement without them and `sawT_exact` the planned signature.
* `sawT_density_coeff`, `sawT_rho_coeff` (**step 6, the density**): `R/(1 + R)` computed from
  the recursion agrees with `Ξ_{W,u}/Ξ_W`, `W = V∖P`, through order `z^r`; in particular
  `sawT_rho n ≡ Ξ_{V,0}(0)/Ξ_V(0)` modulo `z^{n+1}` for `V ⊇ ball(0, n - 1)`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### The recursion unfolded -/

/-- Budget zero returns zero. -/
theorem sawT_R_zero (P : Finset Site) (d : Site → ℕ) (u : Site) : sawT_R 0 P d u = 0 := rfl

/-- Budget `r + 1` is one level of the recursion on top of budget `r`. -/
theorem sawT_R_succ (r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_R (r + 1) P d u = sawT_step (sawT_R r) P d u := rfl

/-- Budget one returns the activity `z Y^{d u}` of the site. -/
theorem sawT_R_one (P : Finset Site) (d : Site → ℕ) (u : Site) :
    sawT_R 1 P d u = sawT_act (d u) :=
  sawT_step_zero P d u

/-- The value of the recursion has no constant term. -/
theorem sawT_R_coeff_zero (r : ℕ) (P : Finset Site) (d : Site → ℕ) (u : Site) :
    PowerSeries.coeff 0 (sawT_R r P d u) = 0 := by
  cases r with
  | zero => rw [sawT_R_zero, map_zero]
  | succ r => rw [sawT_R_succ, sawT_step_eq, sawT_act_mul_coeff_zero]

/-! ### Step 5: exactness -/

/-- **Exactness of the recursion (step 5).** For every finite `V` containing the ball of radius
`r - 1` about `u`, every removed set `P` and all boosts `d`, the recursion with budget `r`
agrees with the occupation ratio of `u` in `V ∖ P` in all coefficients of index at most `r`:
`sawT_R r P d u ≡ 𝓡_{V∖P}(u; d)` modulo `z^{r+1}`. -/
theorem sawT_exact_ball (r : ℕ) (V : Finset Site) :
    ∀ (P : Finset Site) (d : Site → ℕ) (u : Site), exAH_ball u (r - 1) ⊆ V →
      ∀ k ≤ r, PowerSeries.coeff k (sawT_R r P d u) =
        PowerSeries.coeff k (sawT_ratio (V \ P) d u) := by
  induction r with
  | zero =>
    intro P d u _ k hk
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    rw [sawT_R_zero, map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      sawT_ratio_constantCoeff]
  | succ r ih =>
    intro P d u hball k hk
    rw [Nat.add_sub_cancel] at hball
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h0 := sawT_act_mul_coeff_zero (d u) 1
      have h1 := sawT_act_mul_coeff_one (d u) 1
      rw [mul_one] at h0 h1
      rw [sawT_R_one]
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, sawT_ratio_constantCoeff]
      · rw [h1, sawT_ratio_coeff_one, map_one, mul_one]
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have hnb : ∀ δ ∈ sawT_dirs, u + δ ∈ V := fun δ hδ ↦ hball (sawT_nbr_mem_ball u hδ s)
      rw [sawT_R_succ, ← sawT_step_ratio V P d u hnb]
      refine sawT_step_congr (s + 1) _ _ P d u (fun δ hδ _ e j hj ↦ ?_) k hk
      refine ih (insert u P) e (u + δ) ?_ j hj
      rw [Nat.add_sub_cancel]
      exact (sawT_ball_step u hδ s).trans hball

/-- **Exactness of the recursion (step 5), the planned signature.** The recursion with budget
`r` equals the occupation ratio of `u` in any finite region `V ∖ P` with `V` containing the
ball of radius `r - 1` about `u`, in all coefficients of index at most `r`. (The hypotheses
`u ∈ V` and `u ∉ P` are not used: see `sawT_exact_ball`.) -/
theorem sawT_exact (r : ℕ) (V P : Finset Site) (d : Site → ℕ) (u : Site) (_hu : u ∈ V)
    (_huP : u ∉ P) (hball : exAH_ball u (r - 1) ⊆ V) (k : ℕ) (hk : k ≤ r) :
    PowerSeries.coeff k (sawT_R r P d u) = PowerSeries.coeff k (sawT_ratio (V \ P) d u) :=
  sawT_exact_ball r V P d u hball k hk

/-! ### Step 6: the density -/

/-- **The density (step 6), general form.** For `u ∈ V ∖ P` and `V ⊇ ball(u, r - 1)`, the
density `R/(1 + R)` computed from `R = sawT_R r P d u` agrees with the rooted polynomial over
the polynomial, `Ξ_{W,u}(d)/Ξ_W(d)`, `W = V ∖ P`, in all coefficients of index at most `r`. -/
theorem sawT_density_coeff (r : ℕ) (V P : Finset Site) (d : Site → ℕ) (u : Site) (hu : u ∈ V)
    (huP : u ∉ P) (hball : exAH_ball u (r - 1) ⊆ V) (k : ℕ) (hk : k ≤ r) :
    PowerSeries.coeff k
        (sawT_R r P d u * PowerSeries.invOfUnit (1 + sawT_R r P d u) 1) =
      PowerSeries.coeff k
        (sawT_XiRoot (V \ P) d u * PowerSeries.invOfUnit (sawT_Xi (V \ P) d) 1) := by
  rw [sawT_root_quot (V \ P) d u (Finset.mem_sdiff.2 ⟨hu, huP⟩)]
  exact sawT_quot_congr r (sawT_exact_ball r V P d u hball) k hk

/-- **The density at the origin (step 6).** For every finite `V` containing the ball of radius
`n - 1` about the origin, `sawT_rho n ≡ Ξ_{V,0}(0)/Ξ_V(0)` modulo `z^{n+1}`. -/
theorem sawT_rho_coeff (n : ℕ) (V : Finset Site) (hV : exAH_ball 0 (n - 1) ⊆ V) (k : ℕ)
    (hk : k ≤ n) :
    PowerSeries.coeff k (sawT_rho n) =
      PowerSeries.coeff k (sawT_XiRoot V (fun _ ↦ 0) 0 *
        PowerSeries.invOfUnit (sawT_Xi V (fun _ ↦ 0)) 1) := by
  have h := sawT_density_coeff n V ∅ (fun _ ↦ 0) 0 (hV (exAH_self_mem_ball 0 (n - 1)))
    (Finset.notMem_empty 0) hV k hk
  rwa [Finset.sdiff_empty] at h

end

end Ising3D
