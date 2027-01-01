import Erdos1183.TreeSelect

/-! Expected excess weight of short factors. A short item charged away
from its reference time must cover one of the two endpoints of the tile. -/

namespace Erdos1183.Tree

open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {x : α} {T U : Tile} {e o i d : ℕ}

/-- A reference entry time satisfies these bounds in every saturated chain. -/
def Entry (x : α) (e : ℕ) : Prop := first x ≤ e ∧ e ≤ last x+1

noncomputable def lostAt (x : α) (e : ℕ) (T : Tile) : ℝ :=
  if x ∈ T.moving α ∧ ¬T.Contains e then 1 else 0

theorem lostAt_nonneg (x : α) (e : ℕ) (T : Tile) : 0 ≤ lostAt x e T := by
  unfold lostAt
  split <;> simp

theorem lost_left (he : Entry x e) (hx : x ∈ T.moving α) (hl : e < T.b) :
    first x ≤ T.b ∧ T.b < first x + span x := by
  obtain ⟨_,hb,_⟩ := Tile.mem_moving.mp hx
  unfold Entry at he
  unfold span
  omega

theorem lost_right (he : Entry x e) (hx : x ∈ T.moving α) (hr : T.c < e) :
    first x ≤ T.c ∧ T.c < first x + span x := by
  obtain ⟨hc,_,_⟩ := Tile.mem_moving.mp hx
  unfold Entry at he
  unfold span
  omega

omit [Fintype α] [PartialOrder α] [DecidableEq α] in
theorem boundary_inj {H : Finset Tile} {b w D : ℕ} (y : Tile → ℕ)
    (hb : ∀ T ∈ H, b ≤ y T ∧ y T < b + w ∧ D ∣ y T + o)
    (hi : Set.InjOn y H) :
    (H.card : ℝ) ≤ ∑ j ∈ range w, boundary D (b+j) o := by
  unfold boundary
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun T => y T - b)
  · intro T ht
    obtain ⟨h1,h2,h3⟩ := hb T ht
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), by rw [Nat.add_sub_of_le h1]; exact h3⟩
  · intro T ht U hu he
    have h1 := (hb T ht).1
    have h2 := (hb U hu).1
    exact hi ht hu (by dsimp at he; omega)

theorem same_width (h : T.D = U.D) (hb : T.b = U.b) : T = U := by
  cases T
  cases U
  congr

theorem lost_band {H : Finset Tile} {D : ℕ} (he : Entry x e)
    (hw : ∀ T ∈ H, T.D = D) (ha : ∀ T ∈ H, T.Aligned o) :
    (∑ T ∈ H, lostAt x e T) ≤ if span x < D then
      (∑ j ∈ range (span x), boundary D (first x+j) o) +
      (∑ j ∈ range (span x), boundary D (first x+1+j) o) else 0 := by
  split
  · let L := H.filter fun T => x ∈ T.moving α ∧ e < T.b
    let R := H.filter fun T => x ∈ T.moving α ∧ T.c < e
    have hs : (∑ T ∈ H, lostAt x e T) = (L.card : ℝ) + (R.card : ℝ) := by
      have hL : (L.card : ℝ) = ∑ _T ∈ L, (1 : ℝ) := by simp
      have hR : (R.card : ℝ) = ∑ _T ∈ R, (1 : ℝ) := by simp
      rw [hL,hR]
      dsimp [L,R]
      rw [sum_filter,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro T _
      have := T.ordered
      by_cases hx : x ∈ T.moving α
      · simp only [lostAt,hx,true_and,Tile.Contains]
        split_ifs <;> first | omega | norm_num
      · simp [lostAt,hx]
    rw [hs]
    apply add_le_add
    · apply boundary_inj Tile.b
      · intro T ht
        obtain ⟨ht,hx,hl⟩ := mem_filter.mp ht
        have h1 := lost_left he hx hl
        exact ⟨h1.1,h1.2,by rw [← hw T ht]; exact ha T ht⟩
      · intro T ht U hu hb
        exact same_width ((hw T (mem_filter.mp ht).1).trans (hw U (mem_filter.mp hu).1).symm) hb
    · apply boundary_inj (fun T => T.c+1)
      · intro T ht
        obtain ⟨ht,hx,hr⟩ := mem_filter.mp ht
        have h1 := lost_right he hx hr
        exact ⟨by omega,by omega,by rw [← hw T ht]; exact (ha T ht).next⟩
      · intro T ht U hu hc
        have hd := (hw T (mem_filter.mp ht).1).trans (hw U (mem_filter.mp hu).1).symm
        have ht' := T.width
        have hu' := U.width
        exact same_width hd (by dsimp at hc; omega)
  · rename_i hn
    apply le_of_eq
    apply sum_eq_zero
    intro T ht
    have hx : x ∉ T.moving α := by
      intro hx
      exact hn (((Tile.mem_moving.mp hx).2.2).trans_eq (hw T ht))
    simp [lostAt,hx]



noncomputable def bandRatio (w d : ℕ) : ℝ := if w < d then (w : ℝ)/d else 0

theorem bandRatio_nn (w d : ℕ) : 0 ≤ bandRatio w d := by
  unfold bandRatio
  split <;> positivity

theorem bandRatio_one (w d : ℕ) : bandRatio w d ≤ 1 := by
  unfold bandRatio
  split
  · rename_i h
    exact div_le_one_of_le₀ (Nat.cast_le.mpr h.le) (Nat.cast_nonneg _)
  · exact zero_le_one

theorem bandRatio_double {w d e : ℕ} (he : w < e) (hd : 2*e ≤ d) :
    2 * bandRatio w d ≤ bandRatio w e := by
  have hw : w < d := by omega
  have hp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq : 0 < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
  rw [bandRatio,bandRatio,ite_eq_left hw,ite_eq_left he,
      ← mul_div_assoc,div_le_div_iff₀ hp hq,mul_comm (2 : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)

theorem band_sum_aux (w : ℕ) (D : ℕ → ℕ) (n : ℕ)
    (hd : ∀ i, i+1 < n → 2*D (i+1) ≤ D i) :
    (∑ i ∈ range n, bandRatio w (D i)) ≤
      if w < D (n-1) then 2 * bandRatio w (D (n-1)) else 2 := by
  induction n with
  | zero =>
    rw [range_zero,sum_empty]
    split
    · exact mul_nonneg (by norm_num) (bandRatio_nn _ _)
    · norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.succ_sub_one]
    specialize ih (fun i hi => hd i (by omega))
    by_cases he : w < D n
    · rw [ite_eq_left he]
      have hle : ∑ i ∈ range n, bandRatio w (D i) ≤ bandRatio w (D n) := by
        by_cases hn : n = 0
        · rw [hn,range_zero,sum_empty]
          exact bandRatio_nn _ _
        have h1 := hd (n-1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
        rw [ite_eq_left (show w < D (n-1) by omega)] at ih
        exact ih.trans (bandRatio_double he h1)
      linarith
    · rw [ite_eq_right he,show bandRatio w (D n) = 0 from ite_eq_right he,add_zero]
      refine ih.trans ?_
      split
      · linarith [bandRatio_one w (D (n-1))]
      · exact le_rfl

theorem band_sum (w : ℕ) (D : ℕ → ℕ) (n : ℕ)
    (hd : ∀ i, i+1 < n → 2*D (i+1) ≤ D i) :
    (∑ i ∈ range n, bandRatio w (D i)) ≤ 2 := by
  refine (band_sum_aux w D n hd).trans ?_
  split
  · linarith [bandRatio_one w (D (n-1))]
  · exact le_rfl


namespace Grid.Periodic

variable {g : Grid α} (h : Periodic g)
include h

theorem mean_band (he : Entry x e) (hi : i < g.n) :
    (𝔼 o ∈ g.origins, ∑ T ∈ selected (g.tiles o) (g.level o) i, lostAt x e T) ≤
      2 * bandRatio (span x) (g.D i) := by
  have hb := expect_le_expect (fun o ho => lost_band he
    (H := selected (g.tiles o) (g.level o) i)
    (D := g.D i) (o := o)
    (fun T ht => ((g.schedule o ho).scale T (mem_filter.mp ht).1).trans
      (congrArg g.D (mem_filter.mp ht).2))
    (fun T ht => h.aligned o ho T (mem_filter.mp ht).1))
  refine hb.trans ?_
  by_cases hw : span x < g.D i
  · simp only [hw,↓reduceIte,bandRatio]
    rw [expect_add_distrib,two_mul,h.range_eq]
    exact add_le_add (boundary_window (h.period _ hi) _ _) (boundary_window (h.period _ hi) _ _)
  · simp [hw,bandRatio]

theorem mean_lost (he : Entry x e) (hd : ∀ i, i+1 < g.n → 2*g.D (i+1) ≤ g.D i) :
    g.mean (lostAt x e) ≤ 4 / (g.R : ℝ) := by
  rw [g.mean_index,← expect_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg g.R)
  let K (o i : ℕ) := ∑ T ∈ selected (g.tiles o) (g.level o) i, lostAt x e T
  have hb : (𝔼 o ∈ g.origins, ∑ T ∈ g.tiles o, lostAt x e T) =
      𝔼 o ∈ g.origins, ∑ i ∈ range g.n, K o i := by
    apply expect_congr rfl
    intro o ho
    exact (sum_fiberwise_of_maps_to
      (fun T ht => mem_range.mpr ((g.schedule o ho).levels T ht)) _).symm
  rw [hb,expect_sum_comm]
  calc
    _ ≤ ∑ i ∈ range g.n, 2 * bandRatio (span x) (g.D i) :=
      sum_le_sum fun _ hi => h.mean_band he (mem_range.mp hi)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [band_sum (span x) g.D g.n hd]

end Grid.Periodic
end Erdos1183.Tree

