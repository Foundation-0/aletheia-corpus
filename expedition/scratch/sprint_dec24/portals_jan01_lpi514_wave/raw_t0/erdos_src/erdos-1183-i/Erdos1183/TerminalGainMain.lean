import Erdos1183.TerminalGainCount

/-! Triple gain relative to the actual middle row, with no density
conditions on the two outer rows. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N k : ℕ} {M : ℤ} {key : ℤ → γ}
variable {a x d i : ℕ}

theorem join_gain {A B U : Finset γ} {b e : ℕ} (ha : A ⊆ U) (hb : B ⊆ U)
    (hs : b ≤ 2*A.card) (he : (A ∩ B).card ≤ e) :
    2*B.card+b ≤ 2*U.card+81*e := by
  have := card_le_card (union_subset ha hb)
  have := card_union_add_card_inter A B
  omega

theorem gain (H : Broad s N M) (U : Frame ι M key) (hk : 0 < k) (hs : 2 ≤ s)
    (hx : 0 < x) (hd : 2*x < d) :
    2*(symbols key a x d s 1).card+(s+1) ≤
      2*((range 3).biUnion (symbols key a x d s)).card + 81*(4*budgetArc s k) := by
  have hd' : 0 < d := by omega
  let S := symbols key a x d s
  let W := (range 3).biUnion S
  have hw (i : ℕ) (hi : i ≤ 2) : S i ⊆ W :=
    fun _ hz => mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hz⟩
  have hl (i : ℕ) : s+1 ≤ 2*(S i).card := row_count H U hd' le_rfl
  rcases le_or_gt (S 0 ∩ S 1).card (4*budgetArc s k) with h₁|h₁
  · exact join_gain (hw 0 (by decide)) (hw 1 (by decide)) (hl 0) h₁
  rcases le_or_gt (S 1 ∩ S 2).card (4*budgetArc s k) with h₂|h₂
  · exact join_gain (hw 2 (by decide)) (hw 1 (by decide)) (hl 2)
      (by rwa [inter_comm] at h₂)
  have hp : (S 1).card ≤ s+1 := symbol_cap hd'
  change 2*(S 1).card+(s+1) ≤ 2*W.card + 81*(4*budgetArc s k)
  by_cases hh : ∀ i ≤ 2, s+1 ≤ (S i).card
  · have hv : 3*(s+1) ≤ 2*W.card + 81*(4*budgetArc s k) :=
      volume H U hk hs le_rfl (fun _ _ hij hj => short_disjoint hx hd hij hj) hh
    omega
  push Not at hh
  obtain ⟨i,hi,hdef⟩ := hh
  obtain ⟨Q,hq,hc,h₁',h₂'⟩ := window H U hk hs hd' hi hdef h₁ h₂
  have ht : 3*(s+1) ≤ 2*W.card := hq.two hs hx hd hc h₁' h₂'
  omega

theorem gain_fifth (H : Broad s N M) (U : Frame ι M key) (hs : 2^64 ≤ s)
    (hx : 0 < x) (hd : 2*x < d) :
    5*(symbols key a x d s 1).card+2*(s+1) ≤
      5*((range 3).biUnion (symbols key a x d s)).card := by
  have h := gain (a := a) H U (k := 2^18) (by decide) (by omega) hx hd
  norm_num [budgetArc] at h
  omega

end Erdos1183.Terminal.Conic
