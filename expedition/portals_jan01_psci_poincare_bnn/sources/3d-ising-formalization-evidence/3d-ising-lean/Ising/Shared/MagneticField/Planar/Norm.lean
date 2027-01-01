import Ising.Shared.MagneticField.Planar.Limit
import Ising.Shared.LowTemperature.Expansion.NormBonds

/-!
# The two-dimensional model in a field: the energy of a minus set and the normalisation

For a box `Λ = [L₀] × [L₁] × [L₂]` with `L_i ≥ 1`, the plus bonds of direction `i` are encoded by
their lower ends `D_i = Λ ∪ (Λ - e_i)`, the box extended by one layer below in direction `i`. For
the square `{0} × [0, L)²` and `i = 1, 2` this gives `|D_i| = L² + L`. With couplings `(0, K, K)`
the energy of the minus set `S` is `Σ_{i = 1, 2} K (L² + L - 2 |∂_i S|) = 2K(L² + L) - 4K B(S)`;
with the field term `h (L² - 2|S|)` this gives
`Z_L = exp(2K(L² + L) + hL²) Ξ_L(e^{-2h}, e^{-4K})`.
-/

namespace Ising3D

/-- The lower ends of the plus bonds of direction `i` of a box `[L₀] × [L₁] × [L₂]` with
`L_i ≥ 1`: the box extended by one layer below in direction `i`. -/
theorem planeFldM_dirEnds_eq (Lv : Fin 3 → ℕ) (i : Fin 3) (hL : 1 ≤ Lv i) :
    box Lv ∪ (box Lv).image (· - unitVec i) =
      Fintype.piFinset fun j ↦
        if j = i then Finset.Ico (-1 : ℤ) (Lv j) else Finset.Ico (0 : ℤ) (Lv j) := by
  have hstep : ∀ (x : Site) (j : Fin 3), (x + unitVec i) j = x j + if j = i then 1 else 0 := by
    intro x j
    simp [unitVec, Pi.single_apply]
  ext x
  rw [Finset.mem_union, lowTM_mem_image_sub, mem_box, mem_box, Fintype.mem_piFinset]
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

/-- In each of the directions `y`, `z` the square has `L² + L` plus bonds (`L ≥ 1`). -/
theorem planeFldM_card_dirEnds (L : ℕ) (hL : 1 ≤ L) (i : Fin 3) (hi : i ≠ 0) :
    (planeFld_square L ∪ (planeFld_square L).image (· - unitVec i)).card = L ^ 2 + L := by
  rw [planeFldM_square_eq_box, planeFldM_dirEnds_eq _ i (by fin_cases i <;> simp_all),
    Fintype.card_piFinset, Fin.prod_univ_three]
  fin_cases i <;> simp_all [Int.card_Ico] <;> ring

/-- The energy of the direction-`i` plus bonds of a region `Λ ⊇ S`:
`K (|D_i| - 2 |∂_i S|)` with `D_i = Λ ∪ (Λ - e_i)`. -/
theorem planeFldM_dir_energy (Λ : Finset Site) (i : Fin 3) (K : ℝ) {S : Finset Site}
    (hS : S ⊆ Λ) :
    ∑ v ∈ Λ ∪ Λ.image (· - unitVec i), K * (spin S v * spin S (v + unitVec i)) =
      K * (((Λ ∪ Λ.image (· - unitVec i)).card : ℝ) - 2 * (lowT_bdry i S).card) := by
  have h : ∀ v, K * (spin S v * spin S (v + unitVec i)) =
      K * 1 - 2 * K * (if v ∈ lowT_bdry i S then 1 else 0) := by
    intro v
    rw [lowTM_spin_mul_spin]
    split_ifs <;> ring
  simp only [h]
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (lowTM_bdry_subset_dirEnds hS i),
    nsmul_eq_mul]
  ring

/-- **Energy of a minus set in the square.** For `S ⊆ {0} × [0, L)²` (`L ≥ 1`), the
plus-boundary energy at couplings `(0, K, K)` is `2K(L² + L) - 4K B(S)`. -/
theorem planeFldM_energy_eq (L : ℕ) (hL : 1 ≤ L) (K : ℝ) {S : Finset Site}
    (hS : S ⊆ planeFld_square L) :
    quickEvalHt_energy (quickEvalHt_plusBonds (planeFld_square L)) ![0, K, K] S =
      2 * K * ((L : ℝ) ^ 2 + (L : ℝ)) - 4 * K * lowT_B S := by
  have hdir : ∀ i : Fin 3,
      ∑ b ∈ (quickEvalHt_plusBonds (planeFld_square L)).filter (fun b ↦ b.2 = i),
        ![0, K, K] b.2 * (spin S b.1 * spin S (b.1 + unitVec b.2)) =
      ![0, K, K] i * (((planeFld_square L ∪ (planeFld_square L).image (· - unitVec i)).card :
        ℝ) - 2 * (lowT_bdry i S).card) := by
    intro i
    rw [lowTM_plusBonds_filter, Finset.sum_image fun v _ w _ h ↦ (Prod.mk.inj h).1]
    exact planeFldM_dir_energy _ i _ hS
  rw [quickEvalHt_energy, ← Finset.sum_fiberwise _ Prod.snd, Fin.sum_univ_three, hdir, hdir,
    hdir, planeFldM_card_dirEnds L hL 1 (by decide), planeFldM_card_dirEnds L hL 2 (by decide)]
  have hB : ((lowT_bdry 1 S).card : ℝ) + (lowT_bdry 2 S).card = 2 * lowT_B S := by
    rw [lowT_B]
    exact_mod_cast (Nat.two_mul_div_two_of_even
      ((lowT_bdry_card_even 1 S).add (lowT_bdry_card_even 2 S))).symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  push_cast
  linear_combination (-2 * K) * hB

/-- **Normalisation.** `Z_L = exp(2K(L² + L) + hL²) Ξ_L(e^{-2h}, e^{-4K})` for `L ≥ 1`. -/
theorem planeFldM_normalization (L : ℕ) (hL : 1 ≤ L) (K h : ℝ) :
    planeFld_Z L K h = Real.exp (2 * K * ((L : ℝ) ^ 2 + (L : ℝ)) + h * (L : ℝ) ^ 2) *
      MvPolynomial.eval ![Real.exp (-2 * h), Real.exp (-4 * K)]
        (MvPolynomial.map (Int.castRingHom ℝ) (planeFld_Xi L)) := by
  rw [planeFld_Z, quickEvalHt_sum, planeFld_Xi, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [planeFldM_energy_eq L hL K (Finset.mem_powerset.1 hS)]
  simp only [map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

end Ising3D
