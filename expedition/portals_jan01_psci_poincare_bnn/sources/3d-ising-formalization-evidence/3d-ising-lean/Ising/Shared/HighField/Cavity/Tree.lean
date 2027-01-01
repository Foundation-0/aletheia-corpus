import Ising.Shared.HighField.Cavity.TreeGeom

/-!
# The cavity equations on `T₆`: the depth recursion (stage K4a, part 6)

On the tree `T₆` let `τ_{u,m}` be the occupation series of the root `1` of the cone of the
letter `u` of depth `m` (`blockEq_cav_tree_tau`) and `ρ_m` that of the root of the ball of
radius `m` (`blockEq_cav_tree_rho`).  Removing the root leaves the branches of the letters
`s ≠ u` (of all six letters), and the branch of `s` rooted at `s` is the left translate of the
cone of `s⁻¹` rooted at `1`; the factorisation at a cut vertex gives
`τ_{u,m+1} = (1 - τ_{u,m+1}) X Π_{s ≠ u} (1 + (β-1) τ_{s⁻¹,m})` and
`ρ_{m+1} = (1 - ρ_{m+1}) X Π_s (1 + (β-1) τ_{s⁻¹,m})`.  By induction on the depth the series
`τ_{u,m}` do not depend on `u` (`blockEq_cav_tree_tau_symm`), so with `τ_m = τ_{u₀,m}`:
`τ_{m+1} = (1 - τ_{m+1}) X (1 + (β-1) τ_m)⁵`, `ρ_{m+1} = (1 - ρ_{m+1}) X (1 + (β-1) τ_m)⁶`;
`ρ_m` agrees with the rooted connected series of the tree modulo `X^{m+2}`.
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- `τ_{u,m}`: the occupation series of the root of the cone of the letter `u` of depth `m`. -/
def blockEq_cav_tree_tau (β : ℝ) (u : Fin 3 × Bool) (m : ℕ) : ℝ⟦X⟧ :=
  blockEq_cav_occ blockRed_treeGraph β (blockEq_cav_tree_cone u m) 1

/-- `ρ_m`: the occupation series of the root of the ball of radius `m` of the tree. -/
def blockEq_cav_tree_rho (β : ℝ) (m : ℕ) : ℝ⟦X⟧ :=
  blockEq_cav_occ blockRed_treeGraph β (blockEq_cav_tree_ball m) 1

/-- The branch of `s` rooted at `s` is the left translate of the cone of the inverse letter
rooted at `1`. -/
theorem blockEq_cav_tree_occ_branch (β : ℝ) (s : Fin 3 × Bool) (m : ℕ) :
    blockEq_cav_occ blockRed_treeGraph β (blockEq_cav_tree_branch s m) (FreeGroup.mk [s]) =
      blockEq_cav_tree_tau β (s.1, !s.2) m := by
  have h := blockEq_cav_occ_map blockRed_treeGraph blockRed_treeGraph β
    (fun g ↦ FreeGroup.mk [s] * g) (mul_right_injective _)
    (fun x y ↦ blockEq_local_tree_adj_mul x y _) (blockEq_cav_tree_cone (s.1, !s.2) m)
    (blockEq_cav_tree_branch s m) (blockEq_cav_tree_mem_branch_iff s m) 1
  simp only [mul_one] at h
  exact h

/-- The depth recursion at the centre of the tree, before symmetrisation:
`ρ_{m+1} = (1 - ρ_{m+1}) X Π_s (1 + (β-1) τ_{s⁻¹,m})`. -/
theorem blockEq_cav_tree_rho_succ_prod (β : ℝ) (m : ℕ) :
    blockEq_cav_tree_rho β (m + 1) = (1 - blockEq_cav_tree_rho β (m + 1)) * PowerSeries.X *
      ∏ s : Fin 3 × Bool,
        (1 + PowerSeries.C (β - 1) * blockEq_cav_tree_tau β (s.1, !s.2) m) := by
  have h := blockEq_cav_occ_factor blockRed_treeGraph β 1 (blockEq_cav_tree_ball (m + 1))
    (fun s ↦ blockEq_cav_tree_branch s m) (fun s ↦ FreeGroup.mk [s])
    (blockEq_cav_tree_mem_ball_succ m)
    (fun s h ↦ by
      have := (blockEq_cav_tree_mem_branch.mp h).2
      simp at this)
    (fun s s' hs v hv hv' ↦ hs (Option.some.inj
      ((blockEq_cav_tree_mem_branch.mp hv).2.symm.trans (blockEq_cav_tree_mem_branch.mp hv').2)))
    (fun s s' hs x hx y hy ↦ blockEq_cav_tree_not_adj hs (blockEq_cav_tree_mem_branch.mp hx).2
      (blockEq_cav_tree_mem_branch.mp hy).2)
    (fun s ↦ by
      rw [blockEq_cav_tree_mem_branch, blockEq_cav_tree_toWord_mk]
      exact ⟨by simp, rfl⟩)
    (fun s v hv ↦ blockEq_cav_tree_adj_one (blockEq_cav_tree_mem_branch.mp hv).2)
  simp only [blockEq_cav_tree_occ_branch] at h
  exact h

/-- The depth recursion in a cone, before symmetrisation:
`τ_{u,m+1} = (1 - τ_{u,m+1}) X Π_{s ≠ u} (1 + (β-1) τ_{s⁻¹,m})`. -/
theorem blockEq_cav_tree_tau_succ_prod (β : ℝ) (u : Fin 3 × Bool) (m : ℕ) :
    blockEq_cav_tree_tau β u (m + 1) =
      (1 - blockEq_cav_tree_tau β u (m + 1)) * PowerSeries.X *
        ∏ s : {s : Fin 3 × Bool // s ≠ u},
          (1 + PowerSeries.C (β - 1) * blockEq_cav_tree_tau β (s.1.1, !s.1.2) m) := by
  have h := blockEq_cav_occ_factor blockRed_treeGraph β 1 (blockEq_cav_tree_cone u (m + 1))
    (fun s : {s : Fin 3 × Bool // s ≠ u} ↦ blockEq_cav_tree_branch s.1 m)
    (fun s ↦ FreeGroup.mk [s.1])
    (blockEq_cav_tree_mem_cone_succ u m)
    (fun s h ↦ by
      have := (blockEq_cav_tree_mem_branch.mp h).2
      simp at this)
    (fun s s' hs v hv hv' ↦ hs (Subtype.ext (Option.some.inj
      ((blockEq_cav_tree_mem_branch.mp hv).2.symm.trans (blockEq_cav_tree_mem_branch.mp hv').2))))
    (fun s s' hs x hx y hy ↦ blockEq_cav_tree_not_adj (fun h ↦ hs (Subtype.ext h))
      (blockEq_cav_tree_mem_branch.mp hx).2 (blockEq_cav_tree_mem_branch.mp hy).2)
    (fun s ↦ by
      rw [blockEq_cav_tree_mem_branch, blockEq_cav_tree_toWord_mk]
      exact ⟨by simp, rfl⟩)
    (fun s v hv ↦ blockEq_cav_tree_adj_one (blockEq_cav_tree_mem_branch.mp hv).2)
  simp only [blockEq_cav_tree_occ_branch] at h
  exact h

/-- There are five letters different from a given one. -/
theorem blockEq_cav_tree_card_ne (u : Fin 3 × Bool) :
    Fintype.card {s : Fin 3 × Bool // s ≠ u} = 5 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp

/-- **Symmetry.** The occupation series of the root of a cone does not depend on the letter. -/
theorem blockEq_cav_tree_tau_symm (β : ℝ) (m : ℕ) (u u' : Fin 3 × Bool) :
    blockEq_cav_tree_tau β u m = blockEq_cav_tree_tau β u' m := by
  induction m generalizing u u' with
  | zero =>
    unfold blockEq_cav_tree_tau
    congr 1
    ext g
    rw [blockEq_cav_tree_mem_cone_zero, blockEq_cav_tree_mem_cone_zero]
  | succ m ih =>
    have key : ∀ v : Fin 3 × Bool, blockEq_cav_tree_tau β v (m + 1) =
        (1 - blockEq_cav_tree_tau β v (m + 1)) * PowerSeries.X *
          (1 + PowerSeries.C (β - 1) * blockEq_cav_tree_tau β (0, true) m) ^ 5 := by
      intro v
      have h := blockEq_cav_tree_tau_succ_prod β v m
      simp only [fun s : {s : Fin 3 × Bool // s ≠ v} ↦ ih (s.1.1, !s.1.2) (0, true),
        Finset.prod_const, Finset.card_univ, blockEq_cav_tree_card_ne] at h
      exact h
    exact blockEq_cav_occ_unique (key u) (key u')

/-- **The depth recursion in a cone**: `τ_{m+1} = (1 - τ_{m+1}) X (1 + (β-1) τ_m)⁵`. -/
theorem blockEq_cav_tree_tau_succ (β : ℝ) (m : ℕ) :
    blockEq_cav_tree_tau β (0, true) (m + 1) =
      (1 - blockEq_cav_tree_tau β (0, true) (m + 1)) * PowerSeries.X *
        (1 + PowerSeries.C (β - 1) * blockEq_cav_tree_tau β (0, true) m) ^ 5 := by
  have h := blockEq_cav_tree_tau_succ_prod β (0, true) m
  simp only [fun s : {s : Fin 3 × Bool // s ≠ ((0, true) : Fin 3 × Bool)} ↦
      blockEq_cav_tree_tau_symm β m (s.1.1, !s.1.2) (0, true),
    Finset.prod_const, Finset.card_univ, blockEq_cav_tree_card_ne] at h
  exact h

/-- **The depth recursion at the centre of the tree**:
`ρ_{m+1} = (1 - ρ_{m+1}) X (1 + (β-1) τ_m)⁶`. -/
theorem blockEq_cav_tree_rho_succ (β : ℝ) (m : ℕ) :
    blockEq_cav_tree_rho β (m + 1) = (1 - blockEq_cav_tree_rho β (m + 1)) * PowerSeries.X *
      (1 + PowerSeries.C (β - 1) * blockEq_cav_tree_tau β (0, true) m) ^ (5 + 1) := by
  have h := blockEq_cav_tree_rho_succ_prod β m
  have hcard : Fintype.card (Fin 3 × Bool) = 5 + 1 := by simp
  simp only [fun s : Fin 3 × Bool ↦ blockEq_cav_tree_tau_symm β m (s.1, !s.2) (0, true),
    Finset.prod_const, Finset.card_univ, hcard] at h
  exact h

/-- The occupation series `ρ_m` of the ball of radius `m` agrees with the rooted connected
series of the tree modulo `X^{m+2}`. -/
theorem blockEq_cav_tree_rho_dvd (β : ℝ) (m : ℕ) :
    (PowerSeries.X : ℝ⟦X⟧) ^ (m + 2) ∣
      blockRed_rhoSer blockRed_treeGraph 1 β - blockEq_cav_tree_rho β m :=
  blockEq_cav_dvd_rhoSer_sub_occ blockRed_treeGraph β 1 m _ (blockEq_cav_tree_ball_sup m)

/-- **Cavity equations on `T₆`**, in the form delivered by the depth recursion. -/
theorem blockEq_cav_tree_main (β : ℝ) :
    ∃ t : ℝ⟦X⟧, PowerSeries.constantCoeff t = 0 ∧
      t * (1 + t) ^ 5 = PowerSeries.X * (1 + PowerSeries.C β * t) ^ 5 ∧
      blockRed_rhoSer blockRed_treeGraph 1 β * (1 + t) ^ (5 + 1) =
        (1 - blockRed_rhoSer blockRed_treeGraph 1 β) * PowerSeries.X *
          (1 + PowerSeries.C β * t) ^ (5 + 1) :=
  blockEq_cav_limit β 5 (blockEq_cav_tree_tau β (0, true)) (blockEq_cav_tree_rho β) _
    (fun _ ↦ blockEq_cav_X_dvd_occ _ _ _ _) (blockEq_cav_tree_tau_succ β)
    (blockEq_cav_tree_rho_succ β) (blockEq_cav_tree_rho_dvd β)

end

end Ising3D
