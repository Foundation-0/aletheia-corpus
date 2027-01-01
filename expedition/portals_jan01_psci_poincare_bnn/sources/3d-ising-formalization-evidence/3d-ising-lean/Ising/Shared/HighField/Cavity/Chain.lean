import Ising.Shared.HighField.Cavity.Limit

/-!
# The cavity equations on the chain: the depth recursion (stage K4a, part 4)

On the chain `ℤ` let `τ_m` be the occupation series of the end point `0` of the segment
`[0, m]` (`blockEq_cav_chain_tau`) and `ρ_m` that of the centre `0` of `[-m, m]`
(`blockEq_cav_chain_rho`).  Removing the root leaves one segment (two segments), each isometric
to `[0, m]` rooted at its end point, so the factorisation at a cut vertex gives
`τ_{m+1} = (1 - τ_{m+1}) X (1 + (β-1) τ_m)` and `ρ_{m+1} = (1 - ρ_{m+1}) X (1 + (β-1) τ_m)²`
(`blockEq_cav_chain_tau_succ`, `blockEq_cav_chain_rho_succ`); the segment `[-m, m]` contains the
ball of radius `m`, so `ρ_m` agrees with the rooted connected series of the chain modulo
`X^{m+2}` (`blockEq_cav_chain_rho_dvd`).
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- Adjacency in the chain: the two integers differ by `1`. -/
theorem blockEq_cav_chain_adj (x y : ℤ) :
    blockRed_chainGraph.Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  unfold blockRed_chainGraph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- A walk of the chain of length `ℓ` moves by at most `ℓ`. -/
theorem blockEq_cav_chain_walk {x y : ℤ} (p : blockRed_chainGraph.Walk x y) :
    |y - x| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h1 := (blockEq_cav_chain_adj u v).mp h
    push_cast
    rw [abs_le] at ih ⊢
    omega

/-- The segment `[-m, m]` contains the ball of radius `m` around `0`. -/
theorem blockEq_cav_chain_ball (m : ℕ) (v : ℤ) (hr : blockRed_chainGraph.Reachable 0 v)
    (hd : blockRed_chainGraph.dist 0 v ≤ m) : v ∈ Finset.Icc (-(m : ℤ)) m := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have h1 := blockEq_cav_chain_walk p
  rw [abs_le] at h1
  rw [Finset.mem_Icc]
  omega

/-- `τ_m`: the occupation series of the end point `0` of the segment `[0, m]` of the chain. -/
def blockEq_cav_chain_tau (β : ℝ) (m : ℕ) : ℝ⟦X⟧ :=
  blockEq_cav_occ blockRed_chainGraph β (Finset.Icc 0 (m : ℤ)) 0

/-- `ρ_m`: the occupation series of the centre `0` of the segment `[-m, m]` of the chain. -/
def blockEq_cav_chain_rho (β : ℝ) (m : ℕ) : ℝ⟦X⟧ :=
  blockEq_cav_occ blockRed_chainGraph β (Finset.Icc (-(m : ℤ)) m) 0

/-- The right half `[1, m+1]` rooted at `1` is a translate of `[0, m]` rooted at `0`. -/
theorem blockEq_cav_chain_occ_right (β : ℝ) (m : ℕ) :
    blockEq_cav_occ blockRed_chainGraph β (Finset.Icc 1 ((m + 1 : ℕ) : ℤ)) 1 =
      blockEq_cav_chain_tau β m := by
  have h := blockEq_cav_occ_map blockRed_chainGraph blockRed_chainGraph β (fun x ↦ x + 1)
    (add_left_injective 1)
    (fun x y ↦ by
      simp only [blockEq_cav_chain_adj]
      omega) (Finset.Icc 0 (m : ℤ)) (Finset.Icc 1 ((m + 1 : ℕ) : ℤ))
    (fun v ↦ by
      simp only [Finset.mem_Icc]
      constructor
      · intro h
        push_cast at h
        exact ⟨v - 1, by omega, by ring⟩
      · rintro ⟨w, hw, rfl⟩
        push_cast
        omega) 0
  simp only [zero_add] at h
  exact h

/-- The left half `[-(m+1), -1]` rooted at `-1` is a reflected copy of `[0, m]` rooted at
`0`. -/
theorem blockEq_cav_chain_occ_left (β : ℝ) (m : ℕ) :
    blockEq_cav_occ blockRed_chainGraph β (Finset.Icc (-((m + 1 : ℕ) : ℤ)) (-1)) (-1) =
      blockEq_cav_chain_tau β m := by
  have h := blockEq_cav_occ_map blockRed_chainGraph blockRed_chainGraph β (fun x ↦ -1 - x)
    (fun x y h ↦ by
      simp only at h
      omega)
    (fun x y ↦ by
      simp only [blockEq_cav_chain_adj]
      omega) (Finset.Icc 0 (m : ℤ)) (Finset.Icc (-((m + 1 : ℕ) : ℤ)) (-1))
    (fun v ↦ by
      simp only [Finset.mem_Icc]
      constructor
      · intro h
        push_cast at h
        exact ⟨-1 - v, by omega, by ring⟩
      · rintro ⟨w, hw, rfl⟩
        push_cast
        omega) 0
  simp only [sub_zero] at h
  exact h

/-- **The depth recursion on the half-line**:
`τ_{m+1} = (1 - τ_{m+1}) X (1 + (β-1) τ_m)`. -/
theorem blockEq_cav_chain_tau_succ (β : ℝ) (m : ℕ) :
    blockEq_cav_chain_tau β (m + 1) = (1 - blockEq_cav_chain_tau β (m + 1)) * PowerSeries.X *
      (1 + PowerSeries.C (β - 1) * blockEq_cav_chain_tau β m) ^ 1 := by
  have h := blockEq_cav_occ_factor blockRed_chainGraph β 0 (Finset.Icc 0 ((m + 1 : ℕ) : ℤ))
    (fun _ : Unit ↦ Finset.Icc 1 ((m + 1 : ℕ) : ℤ)) (fun _ ↦ 1)
    (fun v ↦ by
      simp only [Finset.mem_Icc, exists_const]
      omega)
    (fun _ ↦ by simp) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (fun _ ↦ by simp)
    (fun _ v hv ↦ by
      rw [blockEq_cav_chain_adj]
      rw [Finset.mem_Icc] at hv
      omega)
  simp only [Finset.univ_unique, Finset.prod_singleton, blockEq_cav_chain_occ_right] at h
  rw [pow_one]
  exact h

/-- **The depth recursion at the centre of the chain**:
`ρ_{m+1} = (1 - ρ_{m+1}) X (1 + (β-1) τ_m)²`. -/
theorem blockEq_cav_chain_rho_succ (β : ℝ) (m : ℕ) :
    blockEq_cav_chain_rho β (m + 1) = (1 - blockEq_cav_chain_rho β (m + 1)) * PowerSeries.X *
      (1 + PowerSeries.C (β - 1) * blockEq_cav_chain_tau β m) ^ (1 + 1) := by
  have h := blockEq_cav_occ_factor blockRed_chainGraph β 0
    (Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ))
    (fun b : Bool ↦
      if b then Finset.Icc 1 ((m + 1 : ℕ) : ℤ) else Finset.Icc (-((m + 1 : ℕ) : ℤ)) (-1))
    (fun b ↦ if b then 1 else -1) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true, blockEq_cav_chain_occ_right,
      blockEq_cav_chain_occ_left] at h
    rw [blockEq_cav_chain_rho]
    linear_combination h
  · intro v
    simp only [Finset.mem_Icc, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro b
    cases b <;> simp
  · intro i j hij v
    cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] <;>
      first | exact absurd rfl hij | omega
  · intro i j hij x hx y hy
    rw [blockEq_cav_chain_adj]
    cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at hx hy <;>
      first | exact absurd rfl hij | omega
  · intro b
    cases b <;> simp
  · intro b v hv
    rw [blockEq_cav_chain_adj]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at hv ⊢ <;> omega

/-- The occupation series `ρ_m` of the segment `[-m, m]` agrees with the rooted connected series
of the chain modulo `X^{m+2}`. -/
theorem blockEq_cav_chain_rho_dvd (β : ℝ) (m : ℕ) :
    (PowerSeries.X : ℝ⟦X⟧) ^ (m + 2) ∣
      blockRed_rhoSer blockRed_chainGraph 0 β - blockEq_cav_chain_rho β m :=
  blockEq_cav_dvd_rhoSer_sub_occ blockRed_chainGraph β 0 m _ (blockEq_cav_chain_ball m)

/-- **Cavity equations on the chain**, in the form delivered by the depth recursion. -/
theorem blockEq_cav_chain_main (β : ℝ) :
    ∃ t : ℝ⟦X⟧, PowerSeries.constantCoeff t = 0 ∧
      t * (1 + t) ^ 1 = PowerSeries.X * (1 + PowerSeries.C β * t) ^ 1 ∧
      blockRed_rhoSer blockRed_chainGraph 0 β * (1 + t) ^ (1 + 1) =
        (1 - blockRed_rhoSer blockRed_chainGraph 0 β) * PowerSeries.X *
          (1 + PowerSeries.C β * t) ^ (1 + 1) :=
  blockEq_cav_limit β 1 (blockEq_cav_chain_tau β) (blockEq_cav_chain_rho β) _
    (fun _ ↦ blockEq_cav_X_dvd_occ _ _ _ _) (blockEq_cav_chain_tau_succ β)
    (blockEq_cav_chain_rho_succ β) (blockEq_cav_chain_rho_dvd β)

end

end Ising3D
