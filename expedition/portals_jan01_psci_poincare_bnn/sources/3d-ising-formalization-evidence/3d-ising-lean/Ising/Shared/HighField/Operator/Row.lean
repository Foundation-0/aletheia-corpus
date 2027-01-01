import Ising.Shared.HighField.Operator.Algebra

/-!
# AOO construction, stage S2: activities and conditional rows

The conditional increment `H_i(u)` has norm `‖u‖` (`norm_aooHRow`, `norm_aooHRow_le`), and on
the parameter domain `w ∈ [0, 1]`, `|z| ≤ 1/32`, `‖u‖ < 1/3` the row `F_i = Y / (1 + Y)`,
`Y = α_i e^{H_i}`, has norm at most `ρ = 21/43` (`norm_aooRow_le`): `‖α_i‖ ≤ 7|z|`
(`norm_aooAlpha_le`), `e^{1/3} ≤ 3/2`, so `‖Y‖ ≤ β = 21/64` and `‖F_i‖ ≤ β / (1 - β)`. The row
is Lipschitz in `u` with constant `β / (1 - β)² = 1344/1849` (`norm_aooRow_sub_le`).

The Banach-algebra inputs are stated for an arbitrary commutative complex Banach algebra with
`‖1‖ = 1`: `‖e^x‖ ≤ e^{‖x‖}`, the Lipschitz bound `‖e^x - e^y‖ ≤ e^r ‖x - y‖` on the ball of
radius `r`, and the bounds for `Y ↦ Y / (1 + Y)` on the ball of radius `β < 1`.
-/

open Finset

namespace Ising3D

/-! ### Banach-algebra inputs -/

section Banach

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

/-- In a complex Banach algebra with `‖1‖ = 1`: `‖e^x‖ ≤ e^{‖x‖}`. -/
theorem aoo_norm_exp_le (x : 𝔸) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have h2 : HasSum (fun n : ℕ ↦ ‖x‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖x‖
  rw [← h1.tsum_eq]
  refine tsum_of_norm_bounded h2 fun n ↦ ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

/-- In a commutative complex Banach algebra with `‖1‖ = 1`, the exponential is Lipschitz with
constant `e^r` on the closed ball of radius `r`. -/
theorem aoo_norm_exp_sub_le {x y : 𝔸} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖NormedSpace.exp x - NormedSpace.exp y‖ ≤ Real.exp r * ‖x - y‖ := by
  have hconv : Convex ℝ (Metric.closedBall (0 : 𝔸) r) := convex_closedBall 0 r
  refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℂ)
    (f' := fun t ↦ NormedSpace.exp t • (1 : 𝔸 →L[ℂ] 𝔸))
    (fun t _ ↦ (hasFDerivAt_exp (𝕂 := ℂ)).hasFDerivWithinAt) (fun t ht ↦ ?_)
    (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hx)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos r).le fun h ↦ ?_
  have ht' : ‖t‖ ≤ r := mem_closedBall_zero_iff.1 ht
  calc ‖(NormedSpace.exp t • (1 : 𝔸 →L[ℂ] 𝔸)) h‖ = ‖NormedSpace.exp t * h‖ := rfl
    _ ≤ ‖NormedSpace.exp t‖ * ‖h‖ := norm_mul_le _ _
    _ ≤ Real.exp r * ‖h‖ :=
        mul_le_mul_of_nonneg_right ((aoo_norm_exp_le t).trans (Real.exp_le_exp.2 ht'))
          (norm_nonneg _)

omit [NormedAlgebra ℂ 𝔸] in
/-- For `‖Y‖ < 1`, `1 + Y` is invertible and `‖(1 + Y)⁻¹‖ ≤ (1 - ‖Y‖)⁻¹`. -/
theorem aoo_inverse_one_add {Y : 𝔸} (hY : ‖Y‖ < 1) :
    IsUnit (1 + Y) ∧ ‖Ring.inverse (1 + Y)‖ ≤ (1 - ‖Y‖)⁻¹ := by
  have h' : ‖-Y‖ < 1 := by rwa [norm_neg]
  have h1 : (1 : 𝔸) + Y = 1 - -Y := by rw [sub_neg_eq_add]
  refine ⟨h1 ▸ isUnit_one_sub_of_norm_lt_one h', ?_⟩
  rw [h1, ← geom_series_eq_inverse _ h']
  have h2 := tsum_geometric_le_of_norm_lt_one (-Y) h'
  rwa [norm_one, sub_self, zero_add, norm_neg] at h2

omit [NormedAlgebra ℂ 𝔸] in
/-- For `‖Y‖ < 1`: `Y / (1 + Y) = 1 - (1 + Y)⁻¹`. -/
theorem aoo_frac_eq {Y : 𝔸} (hY : ‖Y‖ < 1) :
    Y * Ring.inverse (1 + Y) = 1 - Ring.inverse (1 + Y) := by
  have h := Ring.mul_inverse_cancel _ (aoo_inverse_one_add hY).1
  linear_combination h

omit [NormedAlgebra ℂ 𝔸] in
/-- For `‖Y‖ ≤ β < 1`: `‖Y / (1 + Y)‖ ≤ β / (1 - β)`. -/
theorem aoo_norm_frac_le {Y : 𝔸} {β : ℝ} (hβ : β < 1) (hY : ‖Y‖ ≤ β) :
    ‖Y * Ring.inverse (1 + Y)‖ ≤ β / (1 - β) := by
  have h1 := (aoo_inverse_one_add (hY.trans_lt hβ)).2
  have h2 : (1 - ‖Y‖)⁻¹ ≤ (1 - β)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  calc ‖Y * Ring.inverse (1 + Y)‖ ≤ ‖Y‖ * ‖Ring.inverse (1 + Y)‖ := norm_mul_le _ _
    _ ≤ β * (1 - β)⁻¹ :=
        mul_le_mul hY (h1.trans h2) (norm_nonneg _) ((norm_nonneg _).trans hY)
    _ = β / (1 - β) := (div_eq_mul_inv _ _).symm

omit [NormedAlgebra ℂ 𝔸] in
/-- For `‖Y‖, ‖Y'‖ ≤ β < 1`:
`‖Y / (1 + Y) - Y' / (1 + Y')‖ ≤ ‖Y - Y'‖ / (1 - β)²`. -/
theorem aoo_norm_frac_sub_le {Y Y' : 𝔸} {β : ℝ} (hβ : β < 1) (hY : ‖Y‖ ≤ β) (hY' : ‖Y'‖ ≤ β) :
    ‖Y * Ring.inverse (1 + Y) - Y' * Ring.inverse (1 + Y')‖ ≤ ‖Y - Y'‖ / (1 - β) ^ 2 := by
  have hlt := hY.trans_lt hβ
  have hlt' := hY'.trans_lt hβ
  obtain ⟨hu, hn⟩ := aoo_inverse_one_add hlt
  obtain ⟨hu', hn'⟩ := aoo_inverse_one_add hlt'
  have e1 := Ring.mul_inverse_cancel _ hu
  have e2 := Ring.mul_inverse_cancel _ hu'
  have key : Y * Ring.inverse (1 + Y) - Y' * Ring.inverse (1 + Y') =
      Ring.inverse (1 + Y) * (Y - Y') * Ring.inverse (1 + Y') := by
    rw [aoo_frac_eq hlt, aoo_frac_eq hlt']
    linear_combination (-(Ring.inverse (1 + Y'))) * e1 + Ring.inverse (1 + Y) * e2
  have h2 : (1 - ‖Y‖)⁻¹ ≤ (1 - β)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h2' : (1 - ‖Y'‖)⁻¹ ≤ (1 - β)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hpos : 0 ≤ (1 - β)⁻¹ := inv_nonneg.2 (by linarith)
  rw [key]
  calc ‖Ring.inverse (1 + Y) * (Y - Y') * Ring.inverse (1 + Y')‖
      ≤ ‖Ring.inverse (1 + Y)‖ * ‖Y - Y'‖ * ‖Ring.inverse (1 + Y')‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 - β)⁻¹ * ‖Y - Y'‖ * (1 - β)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hn.trans h2) (norm_nonneg _)) (hn'.trans h2')
          (norm_nonneg _) (mul_nonneg hpos (norm_nonneg _))
    _ = ‖Y - Y'‖ / (1 - β) ^ 2 := by
        rw [div_eq_mul_inv, sq, mul_inv]
        ring

end Banach

/-- `e^{1/3} ≤ 3/2`. -/
theorem aoo_exp_third_le : Real.exp (1 / 3) ≤ 3 / 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 3) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ### Coefficients of arbitrary finite sets -/

/-- The coefficient of a finite set `B` can be computed by translating any of its points to the
origin. -/
theorem aooCoef_of_mem (u : AooX) {B : Finset AooL2} {b : AooL2} (hb : b ∈ B) :
    aooCoef u B =
      (u : lp (fun _ : AooRooted ↦ ℂ) 1) ⟨aooShiftSet (-b) B, aooShiftSet_neg_mem hb⟩ := by
  have hne : B.Nonempty := ⟨b, hb⟩
  unfold aooCoef
  simp only [hne, ↓reduceDIte]
  refine aooX_apply_eq_of_shift u (x := b - hne.choose) ?_
  show aooShiftSet (-hne.choose) B = aooShiftSet (b - hne.choose) (aooShiftSet (-b) B)
  rw [aooShiftSet_aooShiftSet]
  congr 1
  abel

/-- The coefficient of a translate of a rooted set is the coefficient of the rooted set. -/
theorem aooCoef_shift (u : AooX) (A : AooRooted) (x : AooL2) :
    aooCoef u (aooShiftSet x A.1) = (u : lp (fun _ : AooRooted ↦ ℂ) 1) A := by
  have hx : x ∈ aooShiftSet x A.1 := mem_aooShiftSet.2 (by simpa using A.2)
  rw [aooCoef_of_mem u hx]
  refine aooX_apply_eq_of_shift u (x := 0) ?_
  show aooShiftSet (-x) (aooShiftSet x A.1) = aooShiftSet 0 A.1
  rw [aooShiftSet_aooShiftSet, add_neg_cancel]

/-- The coefficients of arbitrary finite sets are linear in the interaction. -/
theorem aooCoef_sub (u u' : AooX) (B : Finset AooL2) :
    aooCoef (u - u') B = aooCoef u B - aooCoef u' B := by
  unfold aooCoef
  split
  · rfl
  · simp

/-! ### The conditional increment -/

/-- The outgoing index of the rooted set `A` in the conditional increment at the site `i`: the
set `(A + i) \ {i}`, with empty incoming set. -/
def aooRowIndex (i : AooL2) (A : AooRooted) : Finset AooL2 × Finset AooL2 :=
  ((aooShiftSet i A.1).erase i, ∅)

/-- The indexing of the conditional increment by rooted sets is injective. -/
theorem aooRowIndex_injective (i : AooL2) : Function.Injective (aooRowIndex i) := by
  intro A A' h
  have h1 : (aooShiftSet i A.1).erase i = (aooShiftSet i A'.1).erase i := congrArg Prod.fst h
  have hA : i ∈ aooShiftSet i A.1 := mem_aooShiftSet.2 (by simpa using A.2)
  have hA' : i ∈ aooShiftSet i A'.1 := mem_aooShiftSet.2 (by simpa using A'.2)
  have h2 : aooShiftSet i A.1 = aooShiftSet i A'.1 := by
    rw [← Finset.insert_erase hA, ← Finset.insert_erase hA', h1]
  exact Subtype.ext (aooShiftSet_injective_set i h2)

/-- The coefficient of the conditional increment at the index of the rooted set `A` is
`u_A`. -/
theorem aooHRowFun_aooRowIndex (u : AooX) (i : AooL2) (A : AooRooted) :
    aooHRowFun u i (aooRowIndex i A) = (u : lp (fun _ : AooRooted ↦ ℂ) 1) A := by
  have hA : i ∈ aooShiftSet i A.1 := mem_aooShiftSet.2 (by simpa using A.2)
  have h1 : aooHRowFun u i (aooRowIndex i A) =
      aooCoef u (insert i ((aooShiftSet i A.1).erase i)) := by
    simp [aooHRowFun, aooRowIndex]
  rw [h1, Finset.insert_erase hA, aooCoef_shift]

/-- The coefficients of the conditional increment vanish off the indices of rooted sets. -/
theorem aooHRowFun_eq_zero {u : AooX} {i : AooL2} {p : Finset AooL2 × Finset AooL2}
    (hp : p ∉ Set.range (aooRowIndex i)) : aooHRowFun u i p = 0 := by
  by_cases h : p.2 = ∅ ∧ i ∉ p.1
  · exfalso
    refine hp ⟨⟨aooShiftSet (-i) (insert i p.1),
      aooShiftSet_neg_mem (Finset.mem_insert_self i p.1)⟩, ?_⟩
    refine Prod.ext ?_ h.1.symm
    show (aooShiftSet i (aooShiftSet (-i) (insert i p.1))).erase i = p.1
    rw [aooShiftSet_aooShiftSet, neg_add_cancel, aooShiftSet_zero, Finset.erase_insert h.2]
  · simp [aooHRowFun, h]

/-- The coefficient family of the conditional increment is weighted summable. -/
theorem aooHRowFun_summable (u : AooX) (i : AooL2) :
    Summable fun p : Finset AooL2 × Finset AooL2 ↦ AooIndex.wt p * ‖aooHRowFun u i p‖ := by
  refine ((aooRowIndex_injective i).summable_iff
    (fun p hp ↦ by rw [aooHRowFun_eq_zero hp, norm_zero, mul_zero])).1 ?_
  refine (aooX_summable u).congr fun A ↦ ?_
  rw [Function.comp_apply, aooHRowFun_aooRowIndex, aooWt_prod]
  simp [aooRowIndex]

/-- **Coefficients of the conditional increment** `H_i(u; ξ) = Σ_{A ∋ i} u_A ξ_{A \ {i}}`:
the coefficient at `(C, B)` is `u_{C ∪ {i}}` if `B = ∅` and `i ∉ C`, and `0` otherwise. -/
theorem aooHRow_apply (u : AooX) (i : AooL2) (p : Finset AooL2 × Finset AooL2) :
    (aooHRow u i).1 p = aooHRowFun u i p := by
  unfold aooHRow
  simp only [aooHRowFun_summable u i, ↓reduceDIte]

/-- The conditional increment is isometric: `‖H_i(u)‖ = ‖u‖`. -/
theorem norm_aooHRow (u : AooX) (i : AooL2) : ‖aooHRow u i‖ = ‖u‖ := by
  rw [aooWl1_norm_eq, aooX_norm_eq, ← (aooRowIndex_injective i).tsum_eq]
  · refine tsum_congr fun A ↦ ?_
    rw [aooHRow_apply, aooHRowFun_aooRowIndex, aooWt_prod]
    simp [aooRowIndex]
  · intro p hp
    by_contra h
    refine hp ?_
    show AooIndex.wt p * ‖(aooHRow u i).1 p‖ = 0
    rw [aooHRow_apply, aooHRowFun_eq_zero h, norm_zero, mul_zero]

/-- **[S2]** The conditional increment is bounded by the interaction norm:
`‖H_i(u)‖ ≤ ‖u‖`. -/
theorem norm_aooHRow_le (u : AooX) (i : AooL2) : ‖aooHRow u i‖ ≤ ‖u‖ := (norm_aooHRow u i).le

/-- The conditional increment is linear in the interaction. -/
theorem aooHRow_sub (u u' : AooX) (i : AooL2) :
    aooHRow (u - u') i = aooHRow u i - aooHRow u' i := by
  refine Subtype.ext (funext fun p ↦ ?_)
  show (aooHRow (u - u') i).1 p = (aooHRow u i).1 p - (aooHRow u' i).1 p
  rw [aooHRow_apply, aooHRow_apply, aooHRow_apply]
  by_cases h : p.2 = ∅ ∧ i ∉ p.1
  · simp [aooHRowFun, h, aooCoef_sub]
  · simp [aooHRowFun, h]

/-! ### The activities -/

/-- **Norm of the activity**: `‖α_i‖ ≤ 7|z|` for `w ∈ [0, 1]` (the series `α_i / z` has
nonnegative coefficients of sum `1` and cardinality moment at most `3 (1 - v)`). -/
theorem norm_aooAlpha_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (z : ℂ) (i : AooL2) :
    ‖aooAlpha w z i‖ ≤ 7 * ‖z‖ := by
  set v : ℝ := w ^ 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := pow_le_one₀ hw0 hw1
  have ht0 : 0 ≤ 1 - v := by linarith
  set m : Fin 3 → AooAlg := fun j ↦ aooMono {i + aooDir j} with hm
  have hexp : ∏ j : Fin 3, (((v : ℝ) : ℂ) • (1 : AooAlg) + ((1 - v : ℝ) : ℂ) • m j) =
      ((v : ℂ) ^ 3) • (1 : AooAlg) + ((v : ℂ) ^ 2 * ((1 - v : ℝ) : ℂ)) • (m 0 + m 1 + m 2) +
        ((v : ℂ) * ((1 - v : ℝ) : ℂ) ^ 2) • (m 0 * m 1 + m 0 * m 2 + m 1 * m 2) +
        (((1 - v : ℝ) : ℂ) ^ 3) • (m 0 * m 1 * m 2) := by
    rw [Fin.prod_univ_three]
    simp only [Algebra.smul_def, map_mul, map_pow, mul_one]
    ring
  have n1 : ∀ j, ‖m j‖ = 3 := by
    intro j
    rw [hm, norm_aooMono, Finset.card_singleton]
    norm_num
  have n2 : ∀ j k, ‖m j * m k‖ ≤ 5 := by
    intro j k
    rw [hm, aooMono_mul, norm_aooMono]
    have h : ((({i + aooDir j} : Finset AooL2) ∪ {i + aooDir k}).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_union_le _ _).trans (by simp)
    linarith
  have n3 : ‖m 0 * m 1 * m 2‖ ≤ 7 := by
    rw [hm, aooMono_mul, aooMono_mul, norm_aooMono]
    have h2 : (({i + aooDir 0} : Finset AooL2) ∪ {i + aooDir 1}).card ≤ 2 :=
      (Finset.card_union_le _ _).trans (by simp)
    have h3 : ((({i + aooDir 0} : Finset AooL2) ∪ {i + aooDir 1}) ∪ {i + aooDir 2}).card ≤ 3 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_singleton]
      omega
    have h : (((({i + aooDir 0} : Finset AooL2) ∪ {i + aooDir 1}) ∪ {i + aooDir 2}).card : ℝ)
        ≤ 3 := by exact_mod_cast h3
    linarith
  have hnv : ‖((v : ℝ) : ℂ)‖ = v := by rw [Complex.norm_real, Real.norm_of_nonneg hv0]
  have hnt : ‖((1 - v : ℝ) : ℂ)‖ = 1 - v := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
  have hP : ‖∏ j : Fin 3, (((v : ℝ) : ℂ) • (1 : AooAlg) + ((1 - v : ℝ) : ℂ) • m j)‖ ≤ 7 := by
    rw [hexp]
    refine (norm_add₄_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_pow, norm_mul, norm_pow, norm_mul,
      norm_pow, norm_pow, hnv, hnt, norm_one]
    have b1 : ‖m 0 + m 1 + m 2‖ ≤ 9 := by
      refine (norm_add₃_le).trans ?_
      rw [n1, n1, n1]
      norm_num
    have b2 : ‖m 0 * m 1 + m 0 * m 2 + m 1 * m 2‖ ≤ 15 := by
      refine (norm_add₃_le).trans ?_
      linarith [n2 0 1, n2 0 2, n2 1 2]
    have c1 : v ^ 2 * (1 - v) * ‖m 0 + m 1 + m 2‖ ≤ v ^ 2 * (1 - v) * 9 :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    have c2 : v * (1 - v) ^ 2 * ‖m 0 * m 1 + m 0 * m 2 + m 1 * m 2‖ ≤ v * (1 - v) ^ 2 * 15 :=
      mul_le_mul_of_nonneg_left b2 (by positivity)
    have c3 : (1 - v) ^ 3 * ‖m 0 * m 1 * m 2‖ ≤ (1 - v) ^ 3 * 7 :=
      mul_le_mul_of_nonneg_left n3 (by positivity)
    have hid : v ^ 3 * 1 + v ^ 2 * (1 - v) * 9 + v * (1 - v) ^ 2 * 15 + (1 - v) ^ 3 * 7 =
        7 - 6 * v := by ring
    linarith
  unfold aooAlpha
  rw [norm_smul, mul_comm]
  have hcast : ((1 - w ^ 2 : ℝ) : ℂ) = ((1 - v : ℝ) : ℂ) := rfl
  exact mul_le_mul_of_nonneg_right hP (norm_nonneg z)

/-! ### The rows -/

/-- On the parameter domain, `‖Y_i‖ = ‖α_i e^{H_i}‖ ≤ β = 21/64`. -/
theorem norm_aooRowY_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u : AooX} (hu : ‖u‖ < 1 / 3) (i : AooL2) : ‖aooRowY w z u i‖ ≤ 21 / 64 := by
  have h1 : ‖aooMixOfAlg (aooAlpha w z i)‖ ≤ 7 / 32 := by
    rw [norm_aooMixOfAlg]
    exact (norm_aooAlpha_le hw0 hw1 z i).trans (by linarith)
  have h2 : ‖NormedSpace.exp (aooHRow u i)‖ ≤ 3 / 2 := by
    refine (aoo_norm_exp_le _).trans ((Real.exp_le_exp.2 ?_).trans aoo_exp_third_le)
    exact (norm_aooHRow_le u i).trans hu.le
  calc ‖aooRowY w z u i‖ ≤ ‖aooMixOfAlg (aooAlpha w z i)‖ * ‖NormedSpace.exp (aooHRow u i)‖ :=
        norm_mul_le _ _
    _ ≤ 7 / 32 * (3 / 2) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 21 / 64 := by norm_num

/-- On the parameter domain, `Y_i` is Lipschitz in `u` with constant `β = 21/64`. -/
theorem norm_aooRowY_sub_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u u' : AooX} (hu : ‖u‖ < 1 / 3) (hu' : ‖u'‖ < 1 / 3) (i : AooL2) :
    ‖aooRowY w z u i - aooRowY w z u' i‖ ≤ 21 / 64 * ‖u - u'‖ := by
  have h1 : ‖aooMixOfAlg (aooAlpha w z i)‖ ≤ 7 / 32 := by
    rw [norm_aooMixOfAlg]
    exact (norm_aooAlpha_le hw0 hw1 z i).trans (by linarith)
  have h2 : ‖NormedSpace.exp (aooHRow u i) - NormedSpace.exp (aooHRow u' i)‖ ≤
      3 / 2 * ‖u - u'‖ := by
    refine (aoo_norm_exp_sub_le (r := 1 / 3) ((norm_aooHRow_le u i).trans hu.le)
      ((norm_aooHRow_le u' i).trans hu'.le)).trans ?_
    rw [← aooHRow_sub, norm_aooHRow]
    exact mul_le_mul_of_nonneg_right aoo_exp_third_le (norm_nonneg _)
  unfold aooRowY
  rw [← mul_sub]
  calc ‖aooMixOfAlg (aooAlpha w z i) *
        (NormedSpace.exp (aooHRow u i) - NormedSpace.exp (aooHRow u' i))‖
      ≤ ‖aooMixOfAlg (aooAlpha w z i)‖ *
        ‖NormedSpace.exp (aooHRow u i) - NormedSpace.exp (aooHRow u' i)‖ := norm_mul_le _ _
    _ ≤ 7 / 32 * (3 / 2 * ‖u - u'‖) := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 21 / 64 * ‖u - u'‖ := by ring

/-- **[S2] Row bound**: `Σ_C ‖F_{i,C}‖ ≤ ρ = 21/43` for `|z| ≤ 1/32`, `‖u‖ < 1/3`,
`w ∈ [0, 1]`. -/
theorem norm_aooRow_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u : AooX} (hu : ‖u‖ < 1 / 3) (i : AooL2) : ‖aooRow w z u i‖ ≤ 21 / 43 := by
  have h := aoo_norm_frac_le (β := 21 / 64) (by norm_num) (norm_aooRowY_le hw0 hw1 hz hu i)
  norm_num at h
  exact h

/-- **Row Lipschitz bound**: on the parameter domain the row is Lipschitz in `u` with constant
`β / (1 - β)² = 1344/1849`. -/
theorem norm_aooRow_sub_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u u' : AooX} (hu : ‖u‖ < 1 / 3) (hu' : ‖u'‖ < 1 / 3) (i : AooL2) :
    ‖aooRow w z u i - aooRow w z u' i‖ ≤ 1344 / 1849 * ‖u - u'‖ := by
  have h := aoo_norm_frac_sub_le (β := 21 / 64) (by norm_num)
    (norm_aooRowY_le hw0 hw1 hz hu i) (norm_aooRowY_le hw0 hw1 hz hu' i)
  have h2 := norm_aooRowY_sub_le hw0 hw1 hz hu hu' i
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith

end Ising3D
