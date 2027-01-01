import Ising.Shared.Foundations.PressureSeries

/-!
# The number of bonds of a box
-/

open Filter Topology

namespace Ising3D

/-- The number of sites of a box is the product of its sides. -/
theorem card_box_eq_prod (L : Fin 3 → ℕ) : (box L).card = ∏ i, L i := by
  simp [box, Fintype.card_piFinset]

/-- A box has `L₀ L₁ L₂` sites. -/
theorem card_box (L : Fin 3 → ℕ) : (box L).card = L 0 * L 1 * L 2 := by
  rw [card_box_eq_prod, Fin.prod_univ_three]

/-- A box has at most three bonds per site. -/
theorem card_bonds_box_le_three_mul (L : Fin 3 → ℕ) :
    (bonds (box L)).card ≤ 3 * (L 0 * L 1 * L 2) := by
  calc (bonds (box L)).card ≤ (box L ×ˢ (Finset.univ : Finset (Fin 3))).card :=
        Finset.card_filter_le _ _
    _ = 3 * (L 0 * L 1 * L 2) := by
        rw [Finset.card_product, card_box, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The sites `x` of a box with `x + e_d` still in the box form the box whose side in direction
`d` is shortened by one. -/
theorem filter_box_add_unitVec (L : Fin 3 → ℕ) (d : Fin 3) :
    (box L).filter (fun x ↦ x + unitVec d ∈ box L) =
      box fun i ↦ L i - if i = d then 1 else 0 := by
  ext x
  simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Ico, Pi.add_apply,
    unitVec, Pi.single_apply]
  constructor
  · rintro ⟨h1, h2⟩ i
    have a := h1 i
    have b := h2 i
    split_ifs at b ⊢ <;> omega
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> have a := h i <;> split_ifs at a ⊢ <;> omega

/-- The exact number of bonds of a box: in direction `d` there are as many bonds as sites in the
box with side `L d` shortened by one. -/
theorem card_bonds_box (L : Fin 3 → ℕ) :
    (bonds (box L)).card = ∑ d : Fin 3, ∏ i, (L i - if i = d then 1 else 0) := by
  rw [bonds, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← card_box_eq_prod, ← filter_box_add_unitVec, Finset.card_filter]

/-- `(n - k) / n → 1` in `ℝ` as `n → ∞` (truncated subtraction). -/
theorem tendsto_natSub_div_self_real (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_sub 1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Nat.cast_sub (by omega), sub_div, div_self hn0]

/-- The number of bonds per site of a box tends to `3` as all sides tend to infinity. -/
theorem tendsto_card_bonds_box_div :
    Tendsto (fun L : Fin 3 → ℕ ↦
      ((bonds (box L)).card : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 3) := by
  have h : ∀ d i : Fin 3, Tendsto (fun L : Fin 3 → ℕ ↦
      ((L i - if i = d then 1 else 0 : ℕ) : ℝ) / (L i : ℝ)) atTop (𝓝 1) :=
    fun d i ↦ (tendsto_natSub_div_self_real _).comp
      (tendsto_atTop_atTop.2 fun n ↦ ⟨fun _ ↦ n, fun _ hL ↦ hL i⟩)
  have h3 : Tendsto (fun L : Fin 3 → ℕ ↦ ∑ d : Fin 3, ∏ i,
      ((L i - if i = d then 1 else 0 : ℕ) : ℝ) / (L i : ℝ)) atTop
      (𝓝 (∑ _d : Fin 3, ∏ _i : Fin 3, (1 : ℝ))) :=
    tendsto_finsetSum _ fun d _ ↦ tendsto_finsetProd _ fun i _ ↦ h d i
  have e : (∑ _d : Fin 3, ∏ _i : Fin 3, (1 : ℝ)) = 3 := by norm_num
  rw [e] at h3
  refine h3.congr fun L ↦ ?_
  rw [card_bonds_box, ← card_box L, card_box_eq_prod, Nat.cast_sum, Nat.cast_prod,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_div_distrib, Nat.cast_prod]

end Ising3D
