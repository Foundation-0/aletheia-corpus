import Ising.Shared.LowTemperature.Expansion.GasBasic
import Ising.Shared.Lattice.Clusters.BoxFormula

/-!
# The low-temperature obstruction: plus bonds and the energy of a minus set

For the cube `Λ_L` (`L ≥ 1`), the plus bonds of direction `i` (those meeting `Λ_L`) are encoded by
their lower ends `D_i = Λ_L ∪ (Λ_L - e_i) = [0, L)³` extended by one layer below in direction `i`,
so `|D_i| = (L + 1) L² = L³ + L²`. For a minus set `S ⊆ Λ_L`, `σ_v σ_{v + e_i} = -1` exactly on the
boundary bonds `∂_i S ⊆ D_i`, so the energy is
`Σ_i K_i (L³ + L² - 2 |∂_i S|) = (K_x + 2K_⊥)(L³ + L²) - 4 K_x A(S) - 4 K_⊥ B(S)`.
-/

namespace Ising3D

/-- `x ∈ Λ - e_i` iff `x + e_i ∈ Λ`. -/
theorem lowTM_mem_image_sub {Λ : Finset Site} {i : Fin 3} {x : Site} :
    x ∈ Λ.image (· - unitVec i) ↔ x + unitVec i ∈ Λ := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    simpa using hy
  · intro hx
    exact Finset.mem_image.2 ⟨x + unitVec i, hx, add_sub_cancel_right x _⟩

/-- The plus bonds of direction `i` are the pairs `(v, i)` with `v ∈ Λ ∪ (Λ - e_i)`. -/
theorem lowTM_plusBonds_filter (Λ : Finset Site) (i : Fin 3) :
    (quickEvalHt_plusBonds Λ).filter (fun b ↦ b.2 = i) =
      (Λ ∪ Λ.image (· - unitVec i)).image fun v ↦ (v, i) := by
  ext ⟨v, j⟩
  simp only [quickEvalHt_plusBonds, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
    Finset.mem_univ, and_true, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨h | ⟨a, d, ha, rfl, rfl⟩, rfl⟩
    · exact ⟨v, Or.inl h, rfl, rfl⟩
    · exact ⟨a - unitVec d, Or.inr ⟨a, ha, rfl⟩, rfl, rfl⟩
  · rintro ⟨w, h | ⟨a, ha, rfl⟩, rfl, rfl⟩
    · exact ⟨Or.inl h, rfl⟩
    · exact ⟨Or.inr ⟨a, i, ha, rfl, rfl⟩, rfl⟩

/-- The lower ends of the plus bonds of direction `i` of the cube: `[0, L)³` extended by one layer
below in direction `i`. -/
theorem lowTM_dirEnds_eq (L : ℕ) (hL : 1 ≤ L) (i : Fin 3) :
    lowT_cube L ∪ (lowT_cube L).image (· - unitVec i) =
      Fintype.piFinset fun j ↦ if j = i then Finset.Ico (-1 : ℤ) L else Finset.Ico (0 : ℤ) L := by
  have hstep : ∀ (x : Site) (j : Fin 3), (x + unitVec i) j = x j + if j = i then 1 else 0 := by
    intro x j
    simp [unitVec, Pi.single_apply]
  ext x
  rw [Finset.mem_union, lowTM_mem_image_sub, lowT_cube, mem_box, mem_box, Fintype.mem_piFinset]
  simp only [hstep]
  constructor
  · rintro (h | h) j
    · have := h j
      split_ifs with hj <;> simp only [Finset.mem_Ico] <;> omega
    · have := h j
      split_ifs at this ⊢ with hj <;> simp only [Finset.mem_Ico] <;> omega
  · intro h
    by_cases hi : 0 ≤ x i
    · left
      intro j
      have := h j
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte, Finset.mem_Ico] at this
        omega
      · simp only [hj, ↓reduceIte, Finset.mem_Ico] at this
        exact this
    · right
      intro j
      have := h j
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte, Finset.mem_Ico] at this ⊢
        omega
      · simp only [hj, ↓reduceIte, Finset.mem_Ico, add_zero] at this ⊢
        exact this

/-- Each direction has `L³ + L²` plus bonds. -/
theorem lowTM_card_dirEnds (L : ℕ) (hL : 1 ≤ L) (i : Fin 3) :
    (lowT_cube L ∪ (lowT_cube L).image (· - unitVec i)).card = L ^ 3 + L ^ 2 := by
  rw [lowTM_dirEnds_eq L hL i, Fintype.card_piFinset, Fin.prod_univ_three]
  fin_cases i <;> simp [Int.card_Ico] <;> ring_nf

/-- `σ_v σ_{v + e_i} = -1` on the boundary bonds `∂_i S` and `1` elsewhere. -/
theorem lowTM_spin_mul_spin (S : Finset Site) (i : Fin 3) (v : Site) :
    spin S v * spin S (v + unitVec i) = if v ∈ lowT_bdry i S then -1 else 1 := by
  by_cases h1 : v ∈ S <;> by_cases h2 : v + unitVec i ∈ S <;> simp [spin, h1, h2, lowTM_mem_bdry]

/-- The boundary bonds of a minus set inside `Λ` are plus bonds. -/
theorem lowTM_bdry_subset_dirEnds {Λ S : Finset Site} (hS : S ⊆ Λ) (i : Fin 3) :
    lowT_bdry i S ⊆ Λ ∪ Λ.image (· - unitVec i) := by
  intro v hv
  rw [lowTM_mem_bdry] at hv
  rw [Finset.mem_union, lowTM_mem_image_sub]
  by_cases h : v ∈ S
  · exact Or.inl (hS h)
  · exact Or.inr (hS (by tauto))

/-- The energy of the direction-`i` plus bonds of the cube: `K (L³ + L² - 2 |∂_i S|)`. -/
theorem lowTM_dir_energy (L : ℕ) (hL : 1 ≤ L) (i : Fin 3) (K : ℝ) {S : Finset Site}
    (hS : S ⊆ lowT_cube L) :
    ∑ v ∈ lowT_cube L ∪ (lowT_cube L).image (· - unitVec i),
        K * (spin S v * spin S (v + unitVec i)) =
      K * (((L : ℝ) ^ 3 + (L : ℝ) ^ 2) - 2 * (lowT_bdry i S).card) := by
  have h : ∀ v, K * (spin S v * spin S (v + unitVec i)) =
      K * 1 - 2 * K * (if v ∈ lowT_bdry i S then 1 else 0) := by
    intro v
    rw [lowTM_spin_mul_spin]
    split_ifs <;> ring
  simp only [h]
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (lowTM_bdry_subset_dirEnds hS i),
    lowTM_card_dirEnds L hL i, nsmul_eq_mul]
  push_cast
  ring

/-- **Energy of a minus set.** For `S ⊆ Λ_L`, the plus-boundary energy at couplings
`(K_x, K_⊥, K_⊥)` is `(K_x + 2K_⊥)(L³ + L²) - 4 K_x A(S) - 4 K_⊥ B(S)`. -/
theorem lowTM_energy_eq (L : ℕ) (hL : 1 ≤ L) (Kx Kp : ℝ) {S : Finset Site}
    (hS : S ⊆ lowT_cube L) :
    quickEvalHt_energy (quickEvalHt_plusBonds (lowT_cube L)) ![Kx, Kp, Kp] S =
      (Kx + 2 * Kp) * ((L : ℝ) ^ 3 + (L : ℝ) ^ 2) - 4 * Kx * lowT_A S -
        4 * Kp * lowT_B S := by
  have hdir : ∀ i : Fin 3,
      ∑ b ∈ (quickEvalHt_plusBonds (lowT_cube L)).filter (fun b ↦ b.2 = i),
        ![Kx, Kp, Kp] b.2 * (spin S b.1 * spin S (b.1 + unitVec b.2)) =
      ![Kx, Kp, Kp] i * (((L : ℝ) ^ 3 + (L : ℝ) ^ 2) - 2 * (lowT_bdry i S).card) := by
    intro i
    rw [lowTM_plusBonds_filter, Finset.sum_image fun v _ w _ h ↦ (Prod.mk.inj h).1]
    exact lowTM_dir_energy L hL i _ hS
  rw [quickEvalHt_energy, ← Finset.sum_fiberwise _ Prod.snd, Fin.sum_univ_three, hdir, hdir,
    hdir]
  have hA : ((lowT_bdry 0 S).card : ℝ) = 2 * lowT_A S := by
    rw [lowT_A]
    exact_mod_cast (Nat.two_mul_div_two_of_even (lowT_bdry_card_even 0 S)).symm
  have hB : ((lowT_bdry 1 S).card : ℝ) + (lowT_bdry 2 S).card = 2 * lowT_B S := by
    rw [lowT_B]
    exact_mod_cast (Nat.two_mul_div_two_of_even
      ((lowT_bdry_card_even 1 S).add (lowT_bdry_card_even 2 S))).symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-2 * Kx) * hA + (-2 * Kp) * hB

end Ising3D
