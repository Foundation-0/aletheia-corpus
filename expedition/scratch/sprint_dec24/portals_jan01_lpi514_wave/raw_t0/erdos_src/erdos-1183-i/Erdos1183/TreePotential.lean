import Erdos1183.TreeIncidence

/-! The defect potential for product copies, with two exact reciprocals.
Shifts need not be distinct. The sum on ranks is inclusive at both ends. -/

namespace Erdos1183.Tree

open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {T : Tile} {I : Type*} {s : Finset I} {b : I → ℕ}
    {A B Z : ℕ} {ε : ℝ} {f : ℕ → ℝ}

/-- Cost of one interval, with positions 0 through W relative to a. -/
noncomputable def intervalCost (f : ℕ → ℝ) (W a : ℕ) : ℝ := ∑ z ∈ range (W+1), f (a+z)

/-- Cost over the incoming copies, preserving any duplicate shifts. -/
noncomputable def potential (s : Finset I) (b : I → ℕ) (f : ℕ → ℝ) (W : ℕ) : ℝ :=
  (1 / (s.card : ℝ)) * 𝔼 j ∈ s, intervalCost f W (b j)

theorem potential_sum (s : Finset I) (b : I → ℕ) (f : ℕ → ℝ) (W : ℕ) :
    potential s b f W = (∑ j ∈ s, intervalCost f W (b j)) / (s.card : ℝ)^2 := by
  rw [potential,expect_eq_sum_div_card,pow_two]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

theorem potential_nonneg (s : Finset I) (b : I → ℕ) (hf : ∀ j, 0 ≤ f j) (W : ℕ) :
    0 ≤ potential s b f W := by
  rw [potential_sum]
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _) (sq_nonneg _)

theorem potential_mono (s : Finset I) (b : I → ℕ) (hf : ∀ j, 0 ≤ f j) {W : ℕ} (h : W ≤ Z) :
    potential s b f W ≤ potential s b f Z := by
  rw [potential_sum,potential_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.add_le_add_right h 1)) (fun _ _ _ => hf _)) (sq_nonneg _)

theorem potential_site (b : I → ℕ) (hf : ∀ j, 0 ≤ f j) {i : I} (hi : i ∈ s)
    {W z : ℕ} (hz : z ≤ W) :
    f (b i + z) ≤ (s.card : ℝ)^2 * potential s b f W := by
  have hp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
  rw [potential_sum,mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]
  have hj : z ∈ range (W+1) := mem_range.mpr (Nat.lt_succ_iff.mpr hz)
  have h1 : f (b i + z) ≤ intervalCost f W (b i) :=
    single_le_sum (f := fun z => f (b i + z)) (fun _ _ => hf _) hj
  exact h1.trans (single_le_sum (f := fun j => intervalCost f W (b j))
    (fun _ _ => sum_nonneg fun _ _ => hf _) hi)

theorem intervalCost_shift (f : ℕ → ℝ) (a l w W : ℕ) (h : l+w ≤ W) :
    intervalCost f w (a+l) =
      ∑ z ∈ range (W+1), f (a+z) * (if l ≤ z ∧ z ≤ l+w then 1 else 0) := by
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter,intervalCost]
  apply sum_nbij' (fun z => l+z) (fun z => z-l)
  · intro z hz
    simp only [mem_range,mem_filter] at *
    omega
  · intro z hz
    simp only [mem_range,mem_filter] at *
    omega
  · intro z _
    omega
  · intro z hz
    simp only [mem_range,mem_filter] at *
    omega
  · intro z _
    exact congrArg f (Nat.add_assoc _ _ _)

theorem Tile.Clean.intervalCost (h : T.Clean α) (wt : α → ℕ)
    {X : Finset α} (hx : X ∈ traces (T.fixedPart α)) (f : ℕ → ℝ) (a : ℕ) :
    intervalCost f (weight wt (T.moving α)) (a + weight wt (T.low X)) =
      ∑ z ∈ range (weight wt univ + 1), f (a+z) * covers wt z T X := by
  have hw := weight_mono wt (subset_univ (T.high X))
  rw [h.high_weight hx] at hw
  simp only [covers,h.high_weight hx]
  exact intervalCost_shift _ _ _ _ _ hw



/-- The new copy positions obtained by carrying all persistent traces. -/
noncomputable def newBase (b : I → ℕ) (wt : α → ℕ) (T : Tile) (j : I × Finset α) :=
  b j.1 + weight wt (T.low j.2)

noncomputable def advance (s : Finset I) (b : I → ℕ) (wt : α → ℕ) (f : ℕ → ℝ) (T : Tile) :=
  potential (s ×ˢ traces (T.fixedPart α)) (newBase b wt T) f (weight wt (T.moving α))

noncomputable def sliceCost (a : ℕ) (wt : α → ℕ) (f : ℕ → ℝ) (T : Tile) :=
  mass (T.fixedPart α) * 𝔼 X ∈ traces (T.fixedPart α),
    intervalCost f (weight wt (T.moving α)) (a + weight wt (T.low X))

theorem advance_eq (s : Finset I) (b : I → ℕ) (wt : α → ℕ) (f : ℕ → ℝ) (T : Tile) :
    advance s b wt f T =
      (1 / (s.card : ℝ)) * 𝔼 j ∈ s, sliceCost (b j) wt f T := by
  rw [advance,potential,card_product,Nat.cast_mul,expect_product]
  simp only [sliceCost,newBase,← mul_expect,mass,one_div,mul_inv_rev]
  ring

theorem Tile.Clean.slice_eq (h : T.Clean α) (a : ℕ) (wt : α → ℕ) (f : ℕ → ℝ) :
    sliceCost a wt f T =
      ∑ z ∈ range (weight wt univ + 1), f (a+z) * charge wt z T := by
  have he := expect_congr (s := traces (T.fixedPart α)) rfl
    (fun _ hx => h.intervalCost wt hx f a)
  rw [sliceCost,he,expect_sum_comm,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← mul_expect,charge,raw]
  exact mul_left_comm _ _ _

namespace Grid

variable (g : Grid α)

theorem mean_slice (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < g.n, 2*A+1 ≤ g.D i) (hr : g.Regular A B ε)
    (hf : ∀ j, 0 ≤ f j) (a : ℕ) :
    g.mean (sliceCost a wt f) ≤ (1 + g.rate B ε) * intervalCost f (weight wt univ) a := by
  let K (z : ℕ) (T : Tile) := f (a+z) * charge wt z T
  have he : g.mean (sliceCost a wt f) = g.mean (fun T =>
      ∑ z ∈ range (weight wt univ + 1), K z T) := by
    apply g.mean_congr
    intro o ho T ht
    exact ((g.schedule o ho).clean T ht).slice_eq a wt f
  rw [he,g.mean_sum _ K,intervalCost,mul_sum]
  apply sum_le_sum
  intro z hz
  dsimp [K]
  rw [g.mean_const_mul,mul_comm (1 + _)]
  exact mul_le_mul_of_nonneg_left (g.mean_charge ha hwt hD hr
    (Nat.lt_succ_iff.mp (mem_range.mp hz))) (hf _)

theorem product_potential (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < g.n, 2*A+1 ≤ g.D i) (hr : g.Regular A B ε)
    (hf : ∀ j, 0 ≤ f j) (s : Finset I) (b : I → ℕ) :
    g.mean (advance s b wt f) ≤
      (1 + g.rate B ε) * potential s b f (weight wt univ) := by
  let K (j : I) := sliceCost (b j) wt f
  have he : g.mean (advance s b wt f) =
      g.mean (fun T => (1 / (s.card : ℝ)) * 𝔼 j ∈ s, K j T) :=
    g.mean_congr fun _ _ T _ => advance_eq _ _ _ _ T
  rw [he,g.mean_const_mul,g.mean_expect _ K,potential,mul_left_comm (1 + _),
      mul_expect _ _ (1 + g.rate B ε)]
  exact mul_le_mul_of_nonneg_left (expect_le_expect fun _ _ =>
    g.mean_slice ha hwt hD hr hf _) (one_div_nonneg.mpr (Nat.cast_nonneg _))

end Grid
end Erdos1183.Tree


