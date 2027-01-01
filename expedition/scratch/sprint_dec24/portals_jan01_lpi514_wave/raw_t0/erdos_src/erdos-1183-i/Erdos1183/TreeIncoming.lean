import Erdos1183.TreePending
import Erdos1183.TerminalGroup

/-! For incoming factors the bound on the number of distinct rank sums
already gives a rectangle cutoff and a cube cutoff, at no extra cost in
the word. Apply a more stringent time slice only at heavy stops. -/

namespace Erdos1183.Tree.Incoming
open Finset Erdos1183.Tree.Dyadic Terminal
open scoped Classical BigOperators

variable {S : Finset ℕ} {g m i j B M T L A c r t : ℕ}
    {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ}

theorem few_rectangle (hs : S.card ≤ 2^g) : RectangleFree S (2^g) := by
  intro a U V hu hv hf
  obtain ⟨u,hu'⟩ := card_pos.mp (show 0 < U.card by omega)
  have : V.card ≤ S.card := card_le_card_of_injOn (fun v => a+u+v)
    (fun v h => hf u hu' v h) (fun _ _ _ _ h => Nat.add_left_cancel h)
  omega

theorem few_cube (hs : S.card ≤ 2^g) : CubeFree S (g+1) := by
  intro w a hh hd
  have hp : ((univ : Finset (Fin (g+1))).powerset).card ≤ S.card :=
    card_le_card_of_injOn (fun I => a+weight w I)
      (fun I _ => hh I)
      (fun I hi J hj he => hd I (mem_powerset.mp hi) J (mem_powerset.mp hj)
        (Nat.add_left_cancel he))
  rw [card_powerset,card_univ,Fintype.card_fin,pow_succ] at hp
  have := Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := g)
  omega

def lossBits (i g : ℕ) := (g+1+(i+3))*(g+1)

theorem few_product (hi : L < 2^i) :
    ProductBound (splitGap (2*g)+1) (2*L+1) (g+1) (lossBits i g) := by
  refine ProductBound.of_bits (k := g+1) (j := i+3) ?_ ?_ le_rfl
  · rw [splitGap,Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ)),pow_succ]
    have := Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := g)
    omega
  · rw [pow_add]
    omega

structure Shape (S : Finset ℕ) (m B c : ℕ) where
  g : ℕ
  M : ℕ
  T : ℕ
  L : ℕ
  A : ℕ
  i : ℕ
  pos : 0 < B
  ranks : S.card ≤ 2^g
  grid : GridScale M T L A i
  bound : L ≤ B*m
  tests : GridTests S M T L
  loss : gridLoss i (lossBits i g) T ≤ L
  slow : (g+1)^2*(gridLoss i (lossBits i g) T+1)*sliceBase B c ≤ m
  depth : sliceStart B c ≤ g

namespace Shape
variable (s : Shape S m B c)

def window : Local S m where
  B := B
  K := 2^s.g
  q := s.g+1
  M := s.M
  T := s.T
  L := s.L
  B' := s.A
  i := s.i
  D := lossBits s.i s.g
  j := s.g
  pos := s.pos
  grid := s.grid
  bound := s.bound
  loss := s.loss
  chains := (two_mono (by omega : s.g ≤ 2*s.g)).trans (Nat.le_mul_of_pos_left _ (by decide))
  prod := few_product s.grid.budget
  tests := ⟨few_cube s.ranks,s.tests⟩
  free := few_rectangle s.ranks

theorem ready (hc : 0 < c) : s.window.Ready c (units m c) :=
  ⟨hc,(Nat.le_succ _).trans (units_low hc m),s.slow,s.depth⟩

include s

theorem positive (hc : 0 < c) : 0 < Dyadic.threshold B c m :=
  s.window.threshold_pos (s.ready hc)

theorem time (hc : 0 < c) (hw : ∀ x, 0 < wt x)
    (hs : ∀ I, IsIdeal I → weight wt I ∈ S) (t : ℕ) :
    (lowTime (HighFamily wt (Dyadic.threshold B c m)) t).card ≤ 2^units m c :=
  s.window.same_time (x := 0) (s.ready hc) hw
    (fun I hi => by simpa only [Nat.zero_add] using hs I hi) t

theorem all_low (hc : 0 < c) (hw : ∀ x, 0 < wt x)
    (hs : ∀ I, IsIdeal I → weight wt I ∈ S) :
    ((ideals α).filter fun I => ¬ HighFamily wt (Dyadic.threshold B c m) I).card ≤
      2^(s.g + units m c) := by
  let high := HighFamily wt (Dyadic.threshold B c m)
  have hu : ((ideals α).filter fun I => ¬ high I) ⊆
      (range (Fintype.card α+1)).biUnion (lowTime high) := by
    intro I hi
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨I.card,mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),
      mem_filter.mpr ⟨hi,rfl,hl⟩⟩
  refine ((card_le_card hu).trans (Tree.union_cost _ _ (fun t _ => s.time hc hw hs t))).trans ?_
  rw [card_range,pow_add]
  exact Nat.mul_le_mul_right _ ((rank_count hw hs).trans s.ranks)

end Shape
end Erdos1183.Tree.Incoming

