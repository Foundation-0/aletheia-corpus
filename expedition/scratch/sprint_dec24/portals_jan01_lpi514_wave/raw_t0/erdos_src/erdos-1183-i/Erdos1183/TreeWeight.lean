import Erdos1183.TreeLoss

/-! Simultaneous upper bounds on expected child length and on
uncovered reference weight plus the lengths of any covered children. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {x : α} {T U : Tile} {e o i k A : ℕ}
    {G H : Finset Tile} {g : Grid α}

def UniqueTiles (G : Finset Tile) : Prop :=
  ∀ T ∈ G, ∀ U ∈ G, T ≠ U → T.Separated U

omit [DecidableEq α] in
theorem Grid.unique (ho : o ∈ g.origins) (k : ℕ) : UniqueTiles (g.chosen o k) := by
  intro T ht U hu
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  obtain ⟨hu,hf⟩ := mem_filter.mp hu
  exact (g.schedule o ho).byIndex T ht U hu (he.trans hf.symm)

theorem UniqueTiles.subset (h : UniqueTiles G) (hs : H ⊆ G) : UniqueTiles H :=
  fun T ht U hu => h T (hs ht) U (hs hu)

def missed (H : Finset Tile) (e : ℕ) : Prop := ∀ T ∈ H, ¬ T.Contains e

noncomputable def paid (x : α) (T : Tile) : ℝ := if x ∈ T.moving α then 1 else 0

theorem item_cost (h : UniqueTiles H) (x : α) (e : ℕ) :
    (if missed H e then (1 : ℝ) else 0) + ∑ T ∈ H, paid x T ≤
      1 + ∑ T ∈ H, lostAt x e T := by
  let P := H.filter fun T => T.Contains e
  have hp : (if missed H e then (1 : ℝ) else 0) + P.card ≤ 1 := by
    by_cases hm : missed H e
    · have he : P = ∅ := by
        apply eq_empty_of_forall_notMem
        intro T ht
        exact hm T (mem_filter.mp ht).1 (mem_filter.mp ht).2
      simp [hm,he]
    · have he : P.card ≤ 1 := by
        apply card_le_one_iff.mpr
        intro T U ht hu
        obtain ⟨ht,he⟩ := mem_filter.mp ht
        obtain ⟨hu,hf⟩ := mem_filter.mp hu
        exact by_contra fun hn => he.meet hf (h T ht U hu hn)
      simpa [hm] using (show (P.card : ℝ) ≤ 1 by exact_mod_cast he)
  have h1 : (∑ T ∈ H, paid x T) ≤ (P.card : ℝ) + ∑ T ∈ H, lostAt x e T := by
    rw [show (P.card : ℝ) = ∑ _T ∈ P, (1 : ℝ) by simp]
    dsimp [P]
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro T _
    by_cases hx : x ∈ T.moving α <;> by_cases ht : T.Contains e <;> simp [paid,lostAt,hx,ht]
  linarith

noncomputable def uncovered (wt : α → ℕ) (entry : α → ℕ) (H : Finset Tile) : ℕ :=
  weight wt (univ.filter fun x => missed H (entry x))

omit [PartialOrder α] [DecidableEq α] in
theorem uncovered_eq (wt : α → ℕ) (entry : α → ℕ) (H : Finset Tile) :
    (uncovered wt entry H : ℝ) =
      ∑ x, (wt x : ℝ) * (if missed H (entry x) then (1 : ℝ) else 0) := by
  simp [uncovered,weight,sum_filter,mul_ite]

theorem paid_eq (wt : α → ℕ) (T : Tile) :
    (weight wt (T.moving α) : ℝ) = ∑ x, (wt x : ℝ) * paid x T := by
  simp only [paid,weight,Nat.cast_sum,mul_ite,mul_one,mul_zero,← sum_filter,
    filter_mem_eq_inter,univ_inter]

theorem weight_spent (wt : α → ℕ) (entry : α → ℕ) (h : UniqueTiles G) (hs : H ⊆ G) :
    (uncovered wt entry H : ℝ) + ∑ T ∈ H, (weight wt (T.moving α) : ℝ) ≤
      (weight wt univ : ℝ) + ∑ x, (wt x : ℝ) * ∑ T ∈ G, lostAt x (entry x) T := by
  simp_rw [uncovered_eq,paid_eq]
  rw [sum_comm (s := H),weight,Nat.cast_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_sum,← mul_add]
  have h1 := item_cost (h.subset hs) x (entry x)
  have h2 := sum_le_sum_of_subset_of_nonneg (f := lostAt x (entry x)) hs
    (fun T _ _ => lostAt_nonneg _ _ _)
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right h2 _))
    (Nat.cast_nonneg (α := ℝ) (wt x))
  rwa [mul_add (wt x : ℝ) 1,mul_one] at h3

noncomputable def childLength (wt : α → ℕ) (T : Tile) := weight wt (T.moving α) + 1

omit [DecidableEq α] [PartialOrder α] [Fintype α] in
theorem weight_card (hwt : ∀ x, 0 < wt x) (X : Finset α) : X.card ≤ weight wt X := by
  calc
    _ = ∑ _x ∈ X, 1 := by simp
    _ ≤ _ := sum_le_sum fun _ _ => hwt _

theorem Tile.Clean.length_le (hc : T.Clean α) (hw : T.Whole α) (ha : Cap α A)
    (hwt : ∀ x, 0 < wt x) {R : ℕ} (hr : 0 < R) (hD : A + R + 1 ≤ T.D) :
    (childLength wt T : ℝ) ≤ (1 + 1 / (R : ℝ)) * weight wt (T.moving α) := by
  have h1 := (hc.sizes hw ha).2.2.2.1
  have h2 := weight_card hwt (T.moving α)
  have h3 : (R : ℝ) ≤ weight wt (T.moving α) :=
    Nat.cast_le.mpr (by omega)
  rw [childLength,Nat.cast_add,Nat.cast_one,add_mul,one_mul,one_div,inv_mul_eq_div]
  exact add_le_add_right ((one_le_div (Nat.cast_pos.mpr hr)).mpr h3) _



namespace Grid

theorem length_point (ho : o ∈ g.origins) (hs : H ⊆ g.chosen o k)
    (entry : α → ℕ) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < g.n, A + g.R + 1 ≤ g.D i) :
    (uncovered wt entry H : ℝ) + ∑ T ∈ H, (childLength wt T : ℝ) ≤
      (1 + 1 / (g.R : ℝ)) * ((weight wt univ : ℝ) +
       ∑ x, (wt x : ℝ) * ∑ T ∈ g.chosen o k, lostAt x (entry x) T) := by
  have h0 := weight_spent wt entry (Grid.unique ho k) hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity))
  rw [mul_add,mul_sum]
  apply add_le_add
  · exact le_mul_of_one_le_left (Nat.cast_nonneg _) (le_add_of_nonneg_right (by positivity))
  · apply sum_le_sum
    intro T ht
    have hm := (mem_filter.mp (hs ht)).1
    have h := g.schedule o ho
    exact (h.clean _ hm).length_le (h.whole _ hm) ha hwt g.positive
      (by rw [h.scale _ hm]; exact hD _ (h.levels _ hm))

noncomputable def expenditure (wt : α → ℕ) (entry : α → ℕ) (H : Finset Tile) : ℝ :=
  (uncovered wt entry H : ℝ) + ∑ T ∈ H, (childLength wt T : ℝ)

noncomputable def overhead (R : ℕ) : ℝ := (1 + 1 / (R : ℝ)) * (1 + 4 / (R : ℝ))

namespace Periodic
variable (h : Periodic g)
include h

theorem total_loss {entry : α → ℕ} (he : ∀ x, Entry x (entry x))
    (hd : ∀ i, i+1 < g.n → 2*g.D (i+1) ≤ g.D i) (wt : α → ℕ) :
    (𝔼 o ∈ g.origins, 𝔼 k ∈ range g.R, ∑ x, (wt x : ℝ) *
       ∑ T ∈ g.chosen o k, lostAt x (entry x) T) ≤ 4 / (g.R : ℝ) * (weight wt univ : ℝ) := by
  simp_rw [expect_sum_comm,← mul_expect]
  rw [weight,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_comm (4 / _)]
  exact mul_le_mul_of_nonneg_left (h.mean_lost (he x) hd) (Nat.cast_nonneg _)

/-- The subset of children counted as covered may depend arbitrarily on
both choices, including nonlocal paid stops and terminal decisions. -/
theorem expenditure_bound {entry : α → ℕ} (he : ∀ x, Entry x (entry x))
    (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hd : ∀ i, i+1 < g.n → 2*g.D (i+1) ≤ g.D i)
    (hD : ∀ i < g.n, A + g.R + 1 ≤ g.D i)
    (H : ℕ → ℕ → Finset Tile) (hs : ∀ o ∈ g.origins, ∀ k ∈ range g.R, H o k ⊆ g.chosen o k) :
    (𝔼 o ∈ g.origins, 𝔼 k ∈ range g.R, expenditure wt entry (H o k)) ≤
      overhead g.R * (weight wt univ : ℝ) := by
  have h1 := expect_le_expect fun o ho => expect_le_expect fun k hk =>
    length_point ho (hs o ho k hk) entry ha hwt hD
  refine h1.trans ?_
  have hr : (range g.R).Nonempty := nonempty_range_iff.mpr g.positive.ne'
  simp_rw [← mul_expect,expect_add_distrib,expect_const hr,expect_const g.nonempty]
  rw [overhead,mul_assoc,add_mul (1 : ℝ) (4 / _),one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (h.total_loss he hd wt) _) (by positivity)

theorem length_bound (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hd : ∀ i, i+1 < g.n → 2*g.D (i+1) ≤ g.D i)
    (hD : ∀ i < g.n, A + g.R + 1 ≤ g.D i) :
    g.mean (fun T => (childLength wt T : ℝ)) ≤ overhead g.R * (weight wt univ : ℝ) := by
  have he : ∀ x : α, Entry x (first x) := fun x => ⟨le_rfl,first_le_succ_last x⟩
  refine le_trans ?_ (h.expenditure_bound he ha hwt hd hD g.chosen
    (fun _ _ _ _ => Subset.rfl))
  exact expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
    le_add_of_nonneg_left (Nat.cast_nonneg _)

end Periodic
end Grid
end Erdos1183.Tree

