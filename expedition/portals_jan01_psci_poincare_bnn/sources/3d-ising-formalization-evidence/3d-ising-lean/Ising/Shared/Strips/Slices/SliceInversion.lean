import Ising.Shared.Strips.Bonds.InversionLog
import Ising.Shared.Strips.Slices.SlicePole
import Ising.Shared.Lattice.Coefficients.BoxDigits

/-!
# The inversion relation for the slices of the free energy

Let `R_{j,k} = slice htFreeEnergy j k` be the coefficient of `u^j v^k` in the anisotropic
high-temperature free energy `f(q, u, v)`, the expansion of a rational function of `q`, and
`reciprocal R = R(1/q)`.

* `slice_htFreeEnergy_reciprocal`: for `j, k ≥ 1`, `R_{j,k}(1/q) = -R_{j,k}(q)`.
* `slice_htFreeEnergy_reciprocal_left`, `slice_htFreeEnergy_reciprocal_right`: for `m ≥ 1` the
  planar slices satisfy `R_{m,0}(1/q) = -R_{m,0}(q) - 1/m` and `R_{0,m}(1/q) = -R_{0,m}(q) - 1/m`
  (for instance `R_{1,0} = q / (1 - q)`).

Together: `f(q, u, v) + f(1/q, u, v) = log (1 - u) + log (1 - v)`, slice by slice.

The proof: `R_{j,k}` is the mixed difference over four cross-sections of the graded sums
`bondDirSum _ (2j + 2k) (2k)` of the coefficients of `log λ` of per-bond strips
(`eq_sliceRat_of_coe_eq`), and `log λ + σ(log λ) = Σ_b log (1 - w_b²)` for every per-bond strip
(`inversionRat_bondDirSum`). The correction term only involves the monomials `w_b^{2m}`: it is
absent for `j, k ≥ 1`, and for `(j, k) = (m, 0)` (resp. `(0, m)`) it is `-1/m` times the number
of bonds of direction `1` (resp. `2`) of the cross-section, whose mixed difference over the
four cross-sections is `1`.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### Counting the bonds of a cross-section -/

/-- A cross-section `W × W'` has `(W - 1) W'` bonds of direction `1`: the bonds whose direction
is not `2`. -/
theorem card_filter_snd_ne_two_bonds_crossSection (W W' : ℕ) :
    ((bonds (crossSection W W')).filter fun b ↦ b.2 ≠ 2).card = (W - 1) * W' := by
  have h : (bonds (crossSection W W')).filter (fun b ↦ b.2 ≠ 2) =
      (bonds (crossSection W W')).filter (fun b ↦ b.2 = 1) := by
    refine Finset.filter_congr fun b hb ↦ ?_
    have h0 := dir_ne_zero_of_mem_bonds_crossSection hb
    generalize b.2 = d at h0 ⊢
    fin_cases d <;> simp_all
  have hc := dirCount_bonds_box_eq_prod ![1, W, W'] 1
  rw [dirCount, Fin.prod_univ_three] at hc
  rw [h, crossSection, hc]
  simp

/-- A cross-section `W × W'` has `W (W' - 1)` bonds of direction `2`. -/
theorem card_filter_snd_eq_two_bonds_crossSection (W W' : ℕ) :
    ((bonds (crossSection W W')).filter fun b ↦ b.2 = 2).card = W * (W' - 1) := by
  have hc := dirCount_bonds_box_eq_prod ![1, W, W'] 2
  rw [dirCount, Fin.prod_univ_three] at hc
  rw [crossSection, hc]
  simp

/-! ### The graded sums of a cross-section -/

/-- No correction term between the two planes: for `j, k ≥ 1`,
`(bondDirSum Ω (2j + 2k) (2k))(1/q) = -bondDirSum Ω (2j + 2k) (2k)`. -/
theorem inversionRat_bondDirSum_of_pos (Ω : Finset Site) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    inversionRat (bondDirSum Ω (2 * j + 2 * k) (2 * k)) =
      -bondDirSum Ω (2 * j + 2 * k) (2 * k) := by
  have h := inversionRat_bondDirSum Ω (j + k) (2 * k)
  have hempty : ((bonds Ω).filter fun b ↦ (if b.2 = 2 then 2 * (j + k) else 0) = 2 * k) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun b _ ↦ ?_
    split_ifs <;> omega
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, mul_add] at h
  exact h

/-- The planar case `k = 0` for a cross-section: the correction is `-1/m` times the number
`(W - 1) W'` of bonds of direction `1`. -/
theorem inversionRat_bondDirSum_crossSection_zero {m : ℕ} (hm : 1 ≤ m) (W W' : ℕ) :
    inversionRat (bondDirSum (crossSection W W') (2 * m) 0) =
      -bondDirSum (crossSection W W') (2 * m) 0 - (((W - 1) * W' : ℕ) : RatFunc ℚ) / m := by
  have hf : ((bonds (crossSection W W')).filter fun b ↦ (if b.2 = 2 then 2 * m else 0) = 0) =
      (bonds (crossSection W W')).filter fun b ↦ b.2 ≠ 2 := by
    refine Finset.filter_congr fun b _ ↦ ?_
    split_ifs with hb
    · simp only [hb, ne_eq, not_true_eq_false, iff_false]
      omega
    · simp only [hb, ne_eq, not_false_eq_true]
  rw [inversionRat_bondDirSum, hf, card_filter_snd_ne_two_bonds_crossSection]

/-- The planar case `j = 0` for a cross-section: the correction is `-1/m` times the number
`W (W' - 1)` of bonds of direction `2`. -/
theorem inversionRat_bondDirSum_crossSection_top {m : ℕ} (hm : 1 ≤ m) (W W' : ℕ) :
    inversionRat (bondDirSum (crossSection W W') (2 * m) (2 * m)) =
      -bondDirSum (crossSection W W') (2 * m) (2 * m) -
        ((W * (W' - 1) : ℕ) : RatFunc ℚ) / m := by
  have hf : ((bonds (crossSection W W')).filter
      fun b ↦ (if b.2 = 2 then 2 * m else 0) = 2 * m) =
      (bonds (crossSection W W')).filter fun b ↦ b.2 = 2 := by
    refine Finset.filter_congr fun b _ ↦ ?_
    split_ifs with hb
    · simp only [hb]
    · simp only [hb, iff_false]
      omega
  rw [inversionRat_bondDirSum, hf, card_filter_snd_eq_two_bonds_crossSection]

/-! ### The rational functions `sliceRat` -/

/-- `sliceRat j k N` is reciprocal-odd for `j, k ≥ 1`. -/
theorem inversionRat_sliceRat {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (N : ℕ) :
    inversionRat (sliceRat j k N) = -sliceRat j k N := by
  simp only [sliceRat, map_sum, map_mul, map_pow, map_neg, map_one,
    inversionRat_bondDirSum_of_pos _ hj hk, mul_neg, Finset.sum_neg_distrib]

/-- The planar case `k = 0`: `(sliceRat m 0 N)(1/q) = -sliceRat m 0 N - 1/m` for `m, N ≥ 1`. -/
theorem inversionRat_sliceRat_left {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    inversionRat (sliceRat m 0 N) = -sliceRat m 0 N - 1 / (m : RatFunc ℚ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hm' : (m : RatFunc ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [sliceRat]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Nat.mul_zero, Nat.add_zero,
    inversionRat_bondDirSum_crossSection_zero hm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- The planar case `j = 0`: `(sliceRat 0 m N)(1/q) = -sliceRat 0 m N - 1/m` for `m, N ≥ 1`. -/
theorem inversionRat_sliceRat_right {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    inversionRat (sliceRat 0 m N) = -sliceRat 0 m N - 1 / (m : RatFunc ℚ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hm' : (m : RatFunc ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [sliceRat]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, Nat.mul_zero, Nat.zero_add,
    inversionRat_bondDirSum_crossSection_top hm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-! ### The inversion relation for the slices -/

/-- **The inversion relation.** For `j, k ≥ 1` the slice `R_{j,k}` of the free energy is
reciprocal-odd: every rational function `R` whose expansion at `q = 0` is `R_{j,k}` satisfies
`R(1/q) = -R(q)`. -/
theorem slice_htFreeEnergy_reciprocal {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    reciprocal R = -R := by
  rw [eq_sliceRat_of_coe_eq (N := 2 * j + 2 * k) (by omega) (by omega) hR, ← inversionRat_apply]
  exact inversionRat_sliceRat hj hk _

/-- **The inversion relation in the plane `v = 0`.** For `m ≥ 1`, every rational function `R`
whose expansion at `q = 0` is the slice `R_{m,0}` satisfies `R(1/q) = -R(q) - 1/m`. -/
theorem slice_htFreeEnergy_reciprocal_left {m : ℕ} (hm : 1 ≤ m) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy m 0 : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    reciprocal R = -R - RatFunc.C (1 / (m : ℚ)) := by
  rw [eq_sliceRat_of_coe_eq (N := 2 * m) (by omega) (by omega) hR, ← inversionRat_apply,
    inversionRat_sliceRat_left hm (by omega), ratFunc_C_eq_ratCast]
  push_cast
  rfl

/-- **The inversion relation in the plane `u = 0`.** For `m ≥ 1`, every rational function `R`
whose expansion at `q = 0` is the slice `R_{0,m}` satisfies `R(1/q) = -R(q) - 1/m`. -/
theorem slice_htFreeEnergy_reciprocal_right {m : ℕ} (hm : 1 ≤ m) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy 0 m : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    reciprocal R = -R - RatFunc.C (1 / (m : ℚ)) := by
  rw [eq_sliceRat_of_coe_eq (N := 2 * m) (by omega) (by omega) hR, ← inversionRat_apply,
    inversionRat_sliceRat_right hm (by omega), ratFunc_C_eq_ratCast]
  push_cast
  rfl

end Ising3D
