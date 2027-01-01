import Erdos1183.WorldTrial

/-! For a local step, the crowd condition implies a cap without a
probability charge. Above twice the logarithm the quota is zero. -/
namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal.Run
open scoped Classical
noncomputable section

variable {H B τ C D L N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
variable {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}

open Terminal
variable {i a d e g l r j s V K : ℕ} {Y : Finset ℕ}

theorem step_ceiling (P : World) (n : ℕ) : n^2 < P.book.D (idx n+2) := by
  have h : lg n+1 ≤ 2^(idx n+1) := lg_hi _
  refine lt_of_lt_of_le ?_ (P.kit.place (Nat.zero_lt_succ (idx n+1))).1
  refine (Nat.pow_lt_pow_left (lg_hi n) (show 2 ≠ 0 by decide)).trans_le ?_
  rw [← pow_mul,Nat.succ_eq_add_one (idx n+1),pow_succ 2 (idx n+1)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

theorem crowd_bound (hn : 4 ≤ n) (hb : 4 ≤ B)
    (hc : ∀ i, l ≤ i → i ≤ idx n+3 → Crowds P l i n Y)
    (hl : l ≤ idx n) (hd : P.book.D l ≤ d) (hu : d ≤ n^2) :
    RowBound Y d (B*lg n) := by
  intro a k ha
  by_contra! hk
  let g := (lg n+1)*2
  have hm : g ≤ B*lg n := by
    have h₁ : 2 ≤ lg n := lg_mono hn
    exact le_trans (by unfold g;omega) (Nat.mul_le_mul_right _ hb)
  have hg : g ≤ n^2 := by
    have h₂ : lg n ≤ n := Nat.log_le_self 2 n
    rw [sq]
    exact le_trans (by unfold g;omega) (Nat.mul_le_mul_right n hn)
  let v : RunRow := ⟨a,d,g⟩
  have hs : v.sites 0 ⊆ Y := (row_sub (hm.trans hk.le)).trans ha
  obtain ⟨i,hi,hi',hd'⟩ := Remote.locate (v := v) (U := P.book) (m := idx n+3)
    (by omega) hd (hu.trans_lt (step_ceiling P n))
  let G := Anchor.fair P l
  have ht : 0 ∈ Anchor.classAt G v d Y 0 (Anchor.label G v 0 0) :=
    Anchor.mem_class.mpr ⟨Nat.zero_le _,hs,rfl⟩
  have he := hc i hi (by omega) v (show 0 < g by unfold g;omega) hg hu hd' 0 (Nat.zero_le _) (Anchor.label G v 0 0)
  have hp : 0 < Anchor.quota i v := (card_pos.mpr ⟨0,ht⟩).trans_le he
  have hlt : n^2 < 2^g := by
    unfold g
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (lg_hi n) (by decide)
  have hz : Anchor.quota i v = 0 := Nat.div_eq_of_lt
    ((hu.trans_lt hlt).trans_le ((Nat.pow_le_pow_right (by decide) (Nat.le_succ g)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))))
  omega

end
end Erdos1183.World
