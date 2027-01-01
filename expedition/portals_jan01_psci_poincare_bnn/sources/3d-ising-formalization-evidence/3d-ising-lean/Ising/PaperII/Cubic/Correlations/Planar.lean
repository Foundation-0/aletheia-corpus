import Ising.PaperII.Cubic.Correlations.Translate

/-!
# Planar two-point correlations and infinite-plane correlations (stage AC)

`manuscript/cubic_ising_ams.tex`, the definition after Lemma 2.7 (tex 410-417) and the remark
closing Section 18 (tex 3823-3843).

* `cubAC_C2 r = C_2(r; b, c)`: `C_2({0, r}; b, c)` for `r ≠ 0`, and `1` for `r = 0`. For `u ≠ v`,
  `C_2({u, v}; b, c) = C_2(v - u; b, c)` (`cubAC_corr_pair_eq_C2`); `C_2(-r) = C_2(r)`.
* Coefficientwise finiteness of sums over `r ∈ ℤ²` (tex 415-417): `ord C_2(r) ≥ ‖r‖₁` for `r ≠ 0`,
  so for every monomial only finitely many `r` contribute to `Σ_r C_2(r; b, c)^k`, `k ≥ 1`
  (`cubAC_C2_pow_finite`).
* Infinite-plane correlations (tex 3830-3836): the correlations `C_V(S; b, c)` of finite planar
  rectangles `V` stabilise to `C_2(S; b, c)` once `V` contains the neighbourhood of the sources
  (`cubAC_coeff_rect_eq_corr`).
* Planar source sets (tex 3826-3829): `|S_ℓ(F)| ≤ |F|` (`cubAC_card_srcSet_le`); hence, in the
  ordered-subset logarithm for the coefficient of `a^{2m}`, `|S_ℓ(F_j)| ≤ |F_j| ≤ 2m`
  (`cubAC_card_srcSet_le_two_mul`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### Two-point correlations -/

/-- `C_d({u, v}; t) = C_d({0, v - u}; t)`, by translation invariance. -/
theorem cubAC_corr_pair_eq {d : ℕ} [NeZero d] (u v : Fin d → ℤ) :
    cubAC_corr d {u, v} = cubAC_corr d {0, v - u} := by
  rw [← cubAC_corr_translate {u, v} (-u)]
  congr 1
  rw [Finset.image_insert, Finset.image_singleton, add_neg_cancel, ← sub_eq_add_neg]

/-- `C_2(r; b, c) = C_2({0, r}; b, c)` for `r ≠ 0`. -/
theorem cubAC_C2_of_ne_zero {r : Fin 2 → ℤ} (hr : r ≠ 0) : cubAC_C2 r = cubAC_corr 2 {0, r} := by
  simp only [cubAC_C2, hr, ↓reduceIte]

/-- `C_2(0; b, c) = 1`. -/
theorem cubAC_C2_zero : cubAC_C2 0 = 1 := by
  simp [cubAC_C2]

/-- For distinct `u, v ∈ ℤ²`, `C_2({u, v}; b, c) = C_2(v - u; b, c)`. -/
theorem cubAC_corr_pair_eq_C2 {u v : Fin 2 → ℤ} (huv : u ≠ v) :
    cubAC_corr 2 {u, v} = cubAC_C2 (v - u) := by
  rw [cubAC_C2_of_ne_zero (sub_ne_zero.2 huv.symm), cubAC_corr_pair_eq]

/-- `C_2(-r; b, c) = C_2(r; b, c)`. -/
theorem cubAC_C2_neg (r : Fin 2 → ℤ) : cubAC_C2 (-r) = cubAC_C2 r := by
  by_cases hr : r = 0
  · rw [hr, neg_zero]
  · have h1 := cubAC_corr_pair_eq_C2 (u := r) (v := 0) hr
    rw [zero_sub, Finset.pair_comm, ← cubAC_C2_of_ne_zero hr] at h1
    exact h1.symm

/-! ### Orders and coefficientwise finiteness -/

/-- `ord C_2(r; b, c) ≥ ‖r‖₁` for `r ≠ 0` (Lemma 2.7). -/
theorem cubAC_order_C2 {r : Fin 2 → ℤ} (hr : r ≠ 0) :
    ((cubAC_l1 r : ℕ) : ℕ∞) ≤ (cubAC_C2 r).order := by
  rw [cubAC_C2_of_ne_zero hr]
  have h := cubAC_order_corr_pair (d := 2) 0 r
  rwa [zero_sub, cubAC_l1_neg] at h

/-- The order of a positive power is at least the order of the series. -/
theorem cubAC_order_le_order_pow {σ R : Type*} [CommSemiring R] (f : MvPowerSeries σ R)
    {k : ℕ} (hk : 1 ≤ k) : f.order ≤ (f ^ k).order := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rw [zero_add, pow_one]
    · rw [pow_succ']
      exact le_self_add.trans MvPowerSeries.le_order_mul

/-- A monomial `b^{α₀} c^{α₁}` with nonzero coefficient in `C_2(r; b, c)^k`, `k ≥ 1`, has total
degree at least `‖r‖₁`. -/
theorem cubAC_l1_le_of_coeff_C2_pow_ne_zero {r : Fin 2 → ℤ} {k : ℕ} (hk : 1 ≤ k)
    {α : Fin 2 →₀ ℕ} (h : MvPowerSeries.coeff α (cubAC_C2 r ^ k) ≠ 0) :
    cubAC_l1 r ≤ α.degree := by
  by_cases hr : r = 0
  · subst hr
    simp [cubAC_l1]
  · have h1 := MvPowerSeries.order_le h
    have h2 := ((cubAC_order_C2 hr).trans (cubAC_order_le_order_pow _ hk)).trans h1
    exact_mod_cast h2

/-- **Coefficientwise finiteness** (tex 415-417): for every monomial `t^α` and `k ≥ 1`, only
finitely many `r ∈ ℤ²` have a nonzero coefficient of `t^α` in `C_2(r; b, c)^k`; so sums over
`r ∈ ℤ²` of these powers are coefficientwise finite. -/
theorem cubAC_C2_pow_finite (α : Fin 2 →₀ ℕ) {k : ℕ} (hk : 1 ≤ k) :
    {r : Fin 2 → ℤ | MvPowerSeries.coeff α (cubAC_C2 r ^ k) ≠ 0}.Finite :=
  (cubAC_ball 2 α.degree {0}).finite_toSet.subset fun r hr ↦ Finset.mem_coe.2
    (cubAC_mem_ball.2 ⟨0, Finset.mem_singleton_self 0, by
      rw [sub_zero]
      exact cubAC_l1_le_of_coeff_C2_pow_ne_zero hk hr⟩)

/-- For every monomial, only finitely many `C_2(r; b, c)` have a nonzero coefficient. -/
theorem cubAC_C2_finite (α : Fin 2 →₀ ℕ) :
    {r : Fin 2 → ℤ | MvPowerSeries.coeff α (cubAC_C2 r) ≠ 0}.Finite := by
  simpa only [pow_one] using cubAC_C2_pow_finite α le_rfl

/-! ### Infinite-plane correlations from rectangles -/

/-- **Rectangles stabilise** (tex 3830-3836): if the planar rectangle `C_ℓ` contains the lattice
distance-`N` neighbourhood of the source set `S`, the coefficients of total degree at most `N` of
`C_{C_ℓ}(S; b, c)` are those of the infinite-plane correlation `C_2(S; b, c)`. -/
theorem cubAC_coeff_rect_eq_corr {S : Finset (Fin 2 → ℤ)} {N : ℕ} {ℓ : Fin 2 → ℕ}
    (h : cubAC_ball 2 N S ⊆ cubAB_box 2 ℓ) {α : Fin 2 →₀ ℕ} (hα : α.degree ≤ N) :
    MvPowerSeries.coeff α (cubAC_corrE 2 (cubAB_boxEdges 2 ℓ) S) =
      MvPowerSeries.coeff α (cubAC_corr 2 S) := by
  rw [cubAC_boxEdges_eq]
  exact cubAC_coeff_corrE_eq_corr h hα

/-! ### Planar source sets -/

section Source

variable {V : Type*} [DecidableEq V]

/-- Two different levels of `F` together have at most `|F|` elements. -/
theorem cubAC_card_fiber_add_le (F : Finset (ℕ × V)) {j k : ℕ} (hjk : j ≠ k) :
    (cubAC_fiber F j).card + (cubAC_fiber F k).card ≤ F.card := by
  calc (cubAC_fiber F j).card + (cubAC_fiber F k).card
      ≤ (F.filter fun p ↦ p.1 = j).card + (F.filter fun p ↦ p.1 = k).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = ((F.filter fun p ↦ p.1 = j) ∪ (F.filter fun p ↦ p.1 = k)).card :=
        (Finset.card_union_of_disjoint (Finset.disjoint_filter.2
          fun (p : ℕ × V) _ (h1 : p.1 = j) (h2 : p.1 = k) ↦ hjk (h1.symm.trans h2))).symm
    _ ≤ F.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))

/-- **Planar source sets are small** (tex 3826-3829): `|S_ℓ(F)| = |F_{ℓ-1} △ F_ℓ| ≤ |F|`. -/
theorem cubAC_card_srcSet_le (F : Finset (ℕ × V)) (ℓ : ℕ) :
    (cubAC_srcSet F ℓ).card ≤ F.card := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [cubAC_srcSet]
  · calc (cubAC_srcSet F ℓ).card
        ≤ (cubAC_fiber F (ℓ - 1) ∪ cubAC_fiber F ℓ).card :=
          Finset.card_le_card Finset.symmDiff_subset_union
      _ ≤ (cubAC_fiber F (ℓ - 1)).card + (cubAC_fiber F ℓ).card := Finset.card_union_le _ _
      _ ≤ F.card := cubAC_card_fiber_add_le F (by omega)

/-- In the ordered-subset logarithm for the coefficient of `a^{2m}` (tex 3826-3829): if
`|F_1| + ⋯ + |F_k| = 2m`, then `|S_ℓ(F_j)| ≤ |F_j| ≤ 2m` for every `j` and every level `ℓ`. -/
theorem cubAC_card_srcSet_le_two_mul {k m : ℕ} (F : Fin k → Finset (ℕ × V))
    (hF : ∑ j, (F j).card = 2 * m) (j : Fin k) (ℓ : ℕ) :
    (cubAC_srcSet (F j) ℓ).card ≤ (F j).card ∧ (F j).card ≤ 2 * m := by
  refine ⟨cubAC_card_srcSet_le _ _, ?_⟩
  rw [← hF]
  exact Finset.single_le_sum (f := fun i ↦ (F i).card) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)

end Source

end

end Ising3D
