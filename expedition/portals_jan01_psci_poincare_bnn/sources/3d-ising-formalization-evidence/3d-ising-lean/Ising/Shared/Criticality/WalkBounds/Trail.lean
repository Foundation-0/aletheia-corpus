import Ising.Shared.Criticality.WalkBounds.GKS

/-!
# EVAL-HT part A: the path inequality (trail form) and its lift to nonbacktracking walks

Upstream sections 1 and 2 bound the plus magnetization by a sum over self-avoiding lattice paths
from `x` to the first exit from `Λ` (high-temperature path inequality (9) on the ghost multigraph,
ghost identity (10)). Here the same bound is proved directly on the plus-boundary model: the
spins outside `Λ` are frozen to `+1` and play the role of the ghost, and every crossing bond is a
separate bond (no merging of parallel ghost edges).

* `quickEvalHt_trail Λ K E u`, the **trail sum**: `1` if `u ∉ Λ`, and otherwise
  `Σ_e [b_e ∈ E] t_e T(E - b_e, u + e)` over the six steps `e` from `u` (`b_e` the bond of the
  step, `t_e = tanh K_{e.1}`). Unfolding the recursion, it is the sum of `∏ t` over the walks from
  `u` that use distinct bonds of `E`, stay in `Λ` and stop at the first site outside `Λ`.
* `quickEvalHt_gibbs_le_trail` (**path inequality, trail form**): `⟨σ_u⟩_{Λ,E,K} ≤ T(E, u)` for
  `K ≥ 0`, by induction on `|E|` with the one-bond removal bound `quickEvalHt_gibbs_le_erase`.
  (Upstream (9) sums over vertex-simple paths only; trails contain these paths, and the trail
  form is what the walk bound needs.)
* `quickEvalHt_trail_le_walks` (**lift to nonbacktracking walks**): if every site at `ℓ¹`
  distance `< L` from `x` lies in `Λ`, then `T(E, x) ≤ Σ_{L ≤ n ≤ |E|} W_n(K)`. A trail never
  reuses a bond, so it never reverses its last step; it needs at least `L` steps to leave `Λ`. The
  proof compares the recursion of `T` with the first-step recursion
  `R_{n+1}(d) = Σ_{e ≠ -d} t_e R_n(e)` of `QuickEvalHtWalks`.
-/

open Finset

namespace Ising3D

/-! ### The trail sum -/

/-- **The trail sum** `T(E, u)`: `1` for `u ∉ Λ`; for `u ∈ Λ`, the sum over the six steps `e`
from `u` whose bond `b_e` lies in `E` of `t_e T(E - b_e, u + e)`. It is the weighted number of
walks from `u` that use distinct bonds of `E`, stay in `Λ` and stop at their first exit. -/
noncomputable def quickEvalHt_trail (Λ : Finset Site) (K : Fin 3 → ℝ)
    (E : Finset (Site × Fin 3)) (u : Site) : ℝ :=
  if u ∈ Λ then
    ∑ e : Fin 3 × Bool, if _h : quickEvalHt_bond u e ∈ E then
      quickEvalHt_t K e *
        quickEvalHt_trail Λ K (E.erase (quickEvalHt_bond u e)) (quickEvalHt_step u e)
    else 0
  else 1
termination_by E.card
decreasing_by exact Finset.card_erase_lt_of_mem (by assumption)

/-- The recursion of the trail sum. -/
theorem quickEvalHt_trail_eq (Λ : Finset Site) (K : Fin 3 → ℝ) (E : Finset (Site × Fin 3))
    (u : Site) :
    quickEvalHt_trail Λ K E u =
      if u ∈ Λ then
        ∑ e : Fin 3 × Bool, if quickEvalHt_bond u e ∈ E then
          quickEvalHt_t K e *
            quickEvalHt_trail Λ K (E.erase (quickEvalHt_bond u e)) (quickEvalHt_step u e)
        else 0
      else 1 := by
  rw [quickEvalHt_trail]
  simp only [dite_eq_ite]

/-- The trail sum is nonnegative for `K ≥ 0`. -/
theorem quickEvalHt_trail_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    (E : Finset (Site × Fin 3)) (u : Site) : 0 ≤ quickEvalHt_trail Λ K E u := by
  induction hn : E.card using Nat.strong_induction_on generalizing E u with
  | _ n ih =>
    rw [quickEvalHt_trail_eq]
    split_ifs
    · refine Finset.sum_nonneg fun e _ ↦ ?_
      split_ifs with hb
      · exact mul_nonneg (quickEvalHt_t_nonneg hK e)
          (ih _ (hn ▸ Finset.card_erase_lt_of_mem hb) _ _ rfl)
      · exact le_rfl
    · exact zero_le_one

/-- The trail sum is monotone in the set of bonds. -/
theorem quickEvalHt_trail_mono {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    {E' E : Finset (Site × Fin 3)} (h : E' ⊆ E) (u : Site) :
    quickEvalHt_trail Λ K E' u ≤ quickEvalHt_trail Λ K E u := by
  induction hn : E.card using Nat.strong_induction_on generalizing E' E u with
  | _ n ih =>
    rw [quickEvalHt_trail_eq Λ K E', quickEvalHt_trail_eq Λ K E]
    split_ifs
    · refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hb' : quickEvalHt_bond u e ∈ E'
      · have hb := h hb'
        simp only [hb', hb, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left
          (ih _ (hn ▸ Finset.card_erase_lt_of_mem hb) (Finset.erase_subset_erase _ h) _ rfl)
          (quickEvalHt_t_nonneg hK e)
      · simp only [hb', ↓reduceIte]
        split_ifs
        · exact mul_nonneg (quickEvalHt_t_nonneg hK e) (quickEvalHt_trail_nonneg hK _ _ _)
        · exact le_rfl
    · exact le_rfl

/-! ### The path inequality, trail form -/

/-- **Path inequality (trail form).** For `K ≥ 0`, every finite region `Λ`, every finite set `E`
of bonds and every site `u`, `⟨σ_u⟩_{Λ,E,K} ≤ T(E, u)`. -/
theorem quickEvalHt_gibbs_le_trail {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    (E : Finset (Site × Fin 3)) (u : Site) :
    quickEvalHt_gibbs Λ E K (fun S ↦ spin S u) ≤ quickEvalHt_trail Λ K E u := by
  induction hn : E.card using Nat.strong_induction_on generalizing E u with
  | _ n ih =>
    by_cases hu : u ∈ Λ
    swap
    · rw [quickEvalHt_gibbs_spin_outside Λ E K hu, quickEvalHt_trail_eq]
      simp only [hu, ↓reduceIte, le_refl]
    by_cases hex : ∃ e, quickEvalHt_bond u e ∈ E
    swap
    · push Not at hex
      rw [quickEvalHt_gibbs_spin_isolated Λ K hu hex]
      exact quickEvalHt_trail_nonneg hK Λ E u
    obtain ⟨e, he⟩ := hex
    have hlt : (E.erase (quickEvalHt_bond u e)).card < n :=
      hn ▸ Finset.card_erase_lt_of_mem he
    refine (quickEvalHt_gibbs_le_erase hK Λ he).trans ?_
    refine (add_le_add (ih _ hlt _ _ rfl)
      (mul_le_mul_of_nonneg_left (ih _ hlt _ _ rfl) (quickEvalHt_t_nonneg hK e))).trans ?_
    rw [quickEvalHt_trail_eq Λ K (E.erase _) u, quickEvalHt_trail_eq Λ K E u]
    simp only [hu, ↓reduceIte]
    have hsingle : quickEvalHt_t K e *
        quickEvalHt_trail Λ K (E.erase (quickEvalHt_bond u e)) (quickEvalHt_step u e) =
        ∑ e' : Fin 3 × Bool, if e = e' then quickEvalHt_t K e' *
          quickEvalHt_trail Λ K (E.erase (quickEvalHt_bond u e')) (quickEvalHt_step u e')
        else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e' _ ↦ ?_
    by_cases hee : e = e'
    · subst hee
      simp only [Finset.notMem_erase, ↓reduceIte, he, zero_add, le_refl]
    · simp only [hee, ↓reduceIte, add_zero]
      by_cases hb' : quickEvalHt_bond u e' ∈ E.erase (quickEvalHt_bond u e)
      · have hb := Finset.mem_of_mem_erase hb'
        simp only [hb', hb, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left
          (quickEvalHt_trail_mono hK Λ (Finset.erase_subset_erase _ (Finset.erase_subset _ _)) _)
          (quickEvalHt_t_nonneg hK e')
      · simp only [hb', ↓reduceIte]
        split_ifs
        · exact mul_nonneg (quickEvalHt_t_nonneg hK e') (quickEvalHt_trail_nonneg hK _ _ _)
        · exact le_rfl

/-! ### Lift to nonbacktracking walks -/

/-- The empty walk: `R_0(d) = 1`. -/
theorem quickEvalHt_R_zero (K : Fin 3 → ℝ) (d : Fin 3 × Bool) : quickEvalHt_R K 0 d = 1 := by
  rw [quickEvalHt_R, Finset.sum_eq_single (fun i ↦ Fin.elim0 i)]
  · simp
  · intro w _ hw
    exact absurd (funext fun i ↦ Fin.elim0 i) hw
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun i ↦ i.elim0⟩, fun j ↦ j.elim0⟩) h

/-- `R_n(d) ≥ 0` for `K ≥ 0`. -/
theorem quickEvalHt_R_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (n : ℕ) (d : Fin 3 × Bool) :
    0 ≤ quickEvalHt_R K n d :=
  Finset.sum_nonneg fun w _ ↦ Finset.prod_nonneg fun i _ ↦ quickEvalHt_t_nonneg hK (w i)

/-- `W_n(K) ≥ 0` for `K ≥ 0`. -/
theorem quickEvalHt_W_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (n : ℕ) :
    0 ≤ quickEvalHt_W K n :=
  Finset.sum_nonneg fun w _ ↦ Finset.prod_nonneg fun i _ ↦ quickEvalHt_t_nonneg hK (w i)

/-- The `ℓ¹` norm is subadditive. -/
theorem quickEvalHt_l1_add (v w : Site) :
    quickEvalHt_l1 (v + w) ≤ quickEvalHt_l1 v + quickEvalHt_l1 w := by
  unfold quickEvalHt_l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le _ _

/-- A unit step has `ℓ¹` norm `1`. -/
theorem quickEvalHt_l1_vec (e : Fin 3 × Bool) : quickEvalHt_l1 (quickEvalHt_vec e) = 1 := by
  rcases e with ⟨i, s⟩
  cases s <;> fin_cases i <;> decide

/-- A step changes the `ℓ¹` distance from `x` by at most one. -/
theorem quickEvalHt_l1_step_le (u x : Site) (e : Fin 3 × Bool) :
    quickEvalHt_l1 (quickEvalHt_step u e - x) ≤ quickEvalHt_l1 (u - x) + 1 := by
  have h : quickEvalHt_step u e - x = (u - x) + quickEvalHt_vec e := by
    rw [quickEvalHt_step]
    abel
  rw [h, ← quickEvalHt_l1_vec e]
  exact quickEvalHt_l1_add _ _

/-- The first-step recursion summed over a range: `Σ_{e ≠ -d} t_e Σ_{a ≤ n < N} R_n(e)` is
`Σ_{a+1 ≤ m < N+1} R_m(d)`. -/
theorem quickEvalHt_sum_dir_R (K : Fin 3 → ℝ) (d : Fin 3 × Bool) (a N : ℕ) :
    ∑ e : Fin 3 × Bool, (if e = quickEvalHt_rev d then 0 else
      quickEvalHt_t K e * ∑ n ∈ Finset.Ico a N, quickEvalHt_R K n e) =
      ∑ m ∈ Finset.Ico (a + 1) (N + 1), quickEvalHt_R K m d := by
  rw [← Finset.sum_Ico_add' (fun m ↦ quickEvalHt_R K m d)]
  simp only [quickEvalHt_R_succ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- The same over all six first steps: `Σ_e t_e Σ_{a ≤ n < N} R_n(e) = Σ_{a+1 ≤ m < N+1} W_m`. -/
theorem quickEvalHt_sum_dir_W (K : Fin 3 → ℝ) (a N : ℕ) :
    ∑ e : Fin 3 × Bool, quickEvalHt_t K e * ∑ n ∈ Finset.Ico a N, quickEvalHt_R K n e =
      ∑ m ∈ Finset.Ico (a + 1) (N + 1), quickEvalHt_W K m := by
  rw [← Finset.sum_Ico_add' (fun m ↦ quickEvalHt_W K m)]
  simp only [quickEvalHt_W_succ, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Trail sums after a step.** Let every site at `ℓ¹` distance `< L` from `x` lie in `Λ`, and
let `u` be reached by a step in the direction `d` whose bond is no longer in `E`. Then
`T(E, u) ≤ Σ_{j ≤ n ≤ |E|} R_n(d)` with `j = L - |u - x|₁` (truncated): the trails from `u` are
nonbacktracking walks that may follow `d`, and they need at least `j` steps to leave `Λ`. -/
theorem quickEvalHt_trail_le_R {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    {x : Site} {L : ℕ} (hΛ : ∀ z, quickEvalHt_l1 (z - x) < L → z ∈ Λ)
    (E : Finset (Site × Fin 3)) (u : Site) (d : Fin 3 × Bool)
    (hd : quickEvalHt_bond u (quickEvalHt_rev d) ∉ E) :
    quickEvalHt_trail Λ K E u ≤
      ∑ n ∈ Finset.Ico (L - quickEvalHt_l1 (u - x)) (E.card + 1), quickEvalHt_R K n d := by
  induction hn : E.card using Nat.strong_induction_on generalizing E u d with
  | _ n ih =>
    rw [quickEvalHt_trail_eq]
    split_ifs with hu
    · set j := L - quickEvalHt_l1 (u - x) with hj
      have hterm : ∀ e : Fin 3 × Bool, (if quickEvalHt_bond u e ∈ E then
          quickEvalHt_t K e *
            quickEvalHt_trail Λ K (E.erase (quickEvalHt_bond u e)) (quickEvalHt_step u e)
          else 0) ≤ (if e = quickEvalHt_rev d then 0 else
            quickEvalHt_t K e * ∑ m ∈ Finset.Ico (j - 1) n, quickEvalHt_R K m e) := by
        intro e
        by_cases hb : quickEvalHt_bond u e ∈ E
        · have hne : e ≠ quickEvalHt_rev d := fun h ↦ hd (h ▸ hb)
          simp only [hb, hne, ↓reduceIte]
          refine mul_le_mul_of_nonneg_left ?_ (quickEvalHt_t_nonneg hK e)
          have hlt : (E.erase (quickEvalHt_bond u e)).card < n :=
            hn ▸ Finset.card_erase_lt_of_mem hb
          have hrev : quickEvalHt_bond (quickEvalHt_step u e) (quickEvalHt_rev e) ∉
              E.erase (quickEvalHt_bond u e) := by
            rw [quickEvalHt_bond_step_rev]
            exact Finset.notMem_erase _ _
          refine (ih _ hlt _ _ e hrev rfl).trans ?_
          have hcard : (E.erase (quickEvalHt_bond u e)).card + 1 = n :=
            hn ▸ Finset.card_erase_add_one hb
          rw [hcard]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun m _ _ ↦ quickEvalHt_R_nonneg hK m e
          refine Finset.Ico_subset_Ico ?_ le_rfl
          have := quickEvalHt_l1_step_le u x e
          omega
        · simp only [hb, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (quickEvalHt_t_nonneg hK e)
              (Finset.sum_nonneg fun m _ ↦ quickEvalHt_R_nonneg hK m e)
      refine (Finset.sum_le_sum fun e _ ↦ hterm e).trans ?_
      rw [quickEvalHt_sum_dir_R]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
        fun m _ _ ↦ quickEvalHt_R_nonneg hK m d
    · have hL : L ≤ quickEvalHt_l1 (u - x) := by
        by_contra h
        exact hu (hΛ u (by omega))
      rw [Nat.sub_eq_zero_of_le hL]
      calc (1 : ℝ) = quickEvalHt_R K 0 d := (quickEvalHt_R_zero K d).symm
        _ ≤ _ := Finset.single_le_sum (f := fun m ↦ quickEvalHt_R K m d)
            (fun m _ ↦ quickEvalHt_R_nonneg hK m d) (by simp)

/-- **Lift to nonbacktracking walks.** If every site at `ℓ¹` distance `< L` from `x` lies in `Λ`,
then `T(E, x) ≤ Σ_{L ≤ n ≤ |E|} W_n(K)` for `K ≥ 0`. -/
theorem quickEvalHt_trail_le_walks {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    {x : Site} {L : ℕ} (hΛ : ∀ z, quickEvalHt_l1 (z - x) < L → z ∈ Λ)
    (E : Finset (Site × Fin 3)) :
    quickEvalHt_trail Λ K E x ≤ ∑ n ∈ Finset.Ico L (E.card + 1), quickEvalHt_W K n := by
  rw [quickEvalHt_trail_eq]
  split_ifs with hx
  · have hterm : ∀ e : Fin 3 × Bool, (if quickEvalHt_bond x e ∈ E then
        quickEvalHt_t K e *
          quickEvalHt_trail Λ K (E.erase (quickEvalHt_bond x e)) (quickEvalHt_step x e)
        else 0) ≤
          quickEvalHt_t K e * ∑ m ∈ Finset.Ico (L - 1) E.card, quickEvalHt_R K m e := by
      intro e
      by_cases hb : quickEvalHt_bond x e ∈ E
      · simp only [hb, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (quickEvalHt_t_nonneg hK e)
        have hrev : quickEvalHt_bond (quickEvalHt_step x e) (quickEvalHt_rev e) ∉
            E.erase (quickEvalHt_bond x e) := by
          rw [quickEvalHt_bond_step_rev]
          exact Finset.notMem_erase _ _
        refine (quickEvalHt_trail_le_R hK Λ hΛ _ _ e hrev).trans (le_of_eq ?_)
        have hstep : quickEvalHt_step x e - x = quickEvalHt_vec e := by
          rw [quickEvalHt_step]
          abel
        rw [hstep, quickEvalHt_l1_vec, Finset.card_erase_add_one hb]
      · simp only [hb, ↓reduceIte]
        exact mul_nonneg (quickEvalHt_t_nonneg hK e)
          (Finset.sum_nonneg fun m _ ↦ quickEvalHt_R_nonneg hK m e)
    refine (Finset.sum_le_sum fun e _ ↦ hterm e).trans ?_
    rw [quickEvalHt_sum_dir_W]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
      fun m _ _ ↦ quickEvalHt_W_nonneg hK m
  · have hL : L = 0 := by
      by_contra h
      exact hx (hΛ x (by simp [quickEvalHt_l1]; omega))
    subst hL
    calc (1 : ℝ) = quickEvalHt_W K 0 := (quickEvalHt_W_zero K).symm
      _ ≤ _ := Finset.single_le_sum (f := fun m ↦ quickEvalHt_W K m)
          (fun m _ ↦ quickEvalHt_W_nonneg hK m) (by simp)

end Ising3D
