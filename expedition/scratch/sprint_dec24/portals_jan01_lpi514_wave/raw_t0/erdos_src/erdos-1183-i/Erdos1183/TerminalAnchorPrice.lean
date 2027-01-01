import Erdos1183.TerminalAnchorSample
import Erdos1183.TerminalMenuCost
import Erdos1183.Uniform
import Mathlib.Data.Fintype.Pi

/-! The single common-anchor test. The number of candidate rows
at a given anchor letter is bounded before the random signs are
chosen. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule Law
open Word.Layout.Rows
open scoped Classical
noncomputable section

variable {P : World} {i n d t q b K : ℕ} {J S A : Finset ℕ}
variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {B E : Set Ω} {X : Ω → Finset ℕ}

def winner (J : Finset ℕ) (n d : ℕ) (X : Finset ℕ) :=
  J.filter fun y => ∀ r < n, y+r*d ∈ X

namespace FixedAt
variable (h : FixedAt P i d t J)
include h

theorem bits_card (hc : P.book.RemoteSize (back i) (i+1) b) :
    Bits J.card (Layout.aliasCost b (i+1)) := by
  rcases J.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact Nat.zero_le _
  apply (hc.cell (s := 0) (Nat.zero_le _) 0 (n := 1) (by decide)).sub
  let g := fun y => P.atPos (y+t*d)
  refine card_le_card_of_injOn (fun y => g y-g x) ?_ ?_
  · intro y hy
    have hh : P.book.Agree P.top (back i) i 0 (g y) (g x) :=
      Layout.key_eq.mp (h.common _ hy _ hx)
    have hd : (g y-g x).natAbs ≤ P.book.D (i+1) := by
      have := h.band.high
      have := h.span _ hx _ hy
      have := h.span _ hy _ hx
      change ((P.shift+((y+t*d:ℕ):ℤ))-(P.shift+((x+t*d:ℕ):ℤ))).natAbs ≤ _
      omega
    exact Layout.Agree.remote (d := 0) (b := i) (e := 0)
      ((P.ready _ h.active).back.trans (Nat.le_succ _)) h.top
      (le_refl 0) (le_refl 0) hd (by simpa using hh)
  intro a _ b _ he
  have hh : P.shift+((a+t*d:ℕ):ℤ) = P.shift+((b+t*d:ℕ):ℤ) := sub_left_inj.mp he
  omega

theorem price (hc : P.book.RemoteSize (back i) (i+1) b)
    (f : Fees P i) (hQ : AnchorQuote μ B X P S A i q K)
    (hl : n ≤ length P i d) (hq : q ≤ 2^(4*i)) (ht : t < n)
    (hf : ∀ y ∈ J, (World.Ray.mk i y d n).Fits P S)
    (ha : ∀ y ∈ J, ∀ r < n, y+r*d ∈ A)
    (he : ∀ ω ∈ E, ω ∈ B ∧ ¬ Cheap i d n (winner J n d (X ω)).card) :
    μ.P E ≤ 2^(Layout.aliasCost b (i+1)*q)*anchorPrice i q K := by
  let T := (Fintype.piFinset fun _ : Fin q => J).filter (Anchored P S A i n d t)
  let hit (x : Fin q → ℕ) := {ω | ω ∈ B ∧ ∀ j, ∀ r < n, x j+r*d ∈ X ω}
  refine (μ.union_bound T hit ?_).trans ?_
  · intro ω hω
    obtain ⟨hB,hw⟩ := he ω hω
    have hs : winner J n d (X ω) ⊆ J := filter_subset _ _
    obtain ⟨x,hx,hg⟩ := (h.sub hs).sample f hl hq ht
      (fun _ hy => hf _ (hs hy)) (fun _ hy => ha _ (hs hy)) hw
    exact ⟨x,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => hs (hx j)),hg⟩,
      hB,fun j => (mem_filter.mp (hx j)).2⟩
  have hh (x) (hx : x ∈ T) : μ.P (hit x) ≤ anchorPrice i q K :=
    hQ _ _ _ _ (mem_filter.mp hx).2
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold anchorPrice; positivity)
  have hcard : T.card ≤ J.card^q := (card_filter_le _ _).trans (by simp [Fintype.card_piFinset])
  exact_mod_cast hcard.trans ((h.bits_card hc).pow q).le

end FixedAt
end
end Erdos1183.Terminal.Run.Anchor
