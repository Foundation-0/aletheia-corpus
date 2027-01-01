import Erdos1183.WordAbove
import Erdos1183.WordCoarse

/-! Per-band interpolation alternatives below or at the step.
A single extra coarse reading suffices for the middle estimate. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

variable {α ι : Type*} [Fintype ι] {s : Finset α} {M : ℕ} {t : ι → ℤ} {X Y : α → ℤ}

namespace Layout
variable {U : Layout} {H a e i j g : ℕ}


namespace Rows
variable (r : U.Rows H a e i g M s t X Y)


def pairCost (U : Layout) (e j n M : ℕ) := againCost n M *
  (active U j (carryCost n M * repeatCost n M (U.slot j).m (U.slot j).factor) *
    exactCost U e j n M)

def jointCost (U : Layout) (e j n M : ℕ) := againCost n M *
  (active U j (carryCost n M * tripleCost n M (U.slot j).m) * exactCost U e j n M)

def secondCost (U : Layout) (e j n M : ℕ) := againCost n M *
  (active U j (carryCost n M * coarseCost n M (U.slot j).m (U.P j) (U.slot j).B) *
    exactCost U e j n M)

variable {u v : ι}
include r

theorem pair_packet (ha : a ≤ j) (hj : j < g) (huv : t u ≠ t v)
    (he : ∀ x ∈ s, stream (U.V H a i) t X Y x u = stream (U.V H a i) t X Y x v) :
    Few s (stream (U.packet e j) t X Y) (pairCost U e j (Fintype.card ι) M) := by
  unfold pairCost
  have hh := hj.trans_le r.top
  refine pack ?_ (slot_cases ?_) (r.exact_few j)
  · exact digit_again (X := X) (Y := Y) (Nat.mul_pos (U.pos j) (U.ppos j)) (U.raw_pos j)
      r.pos r.times (r.raw_anchor hj) huv (fun x hx => (key_eq.mp (he x hx)).raw j ha hh)
  · intro hp
    have hv := r.regular j ha hj hp
    have hr : ((U.slot j).C:ℤ) = ((U.slot j).factor:ℤ)*(U.slot j).B := by
      exact_mod_cast (U.slot j).ratio
    exact Tame.pair_floor (Regular.toTame hv) hr (D := U.D j) (X := X) (Y := Y)
      (by exact_mod_cast U.pos j) r.times (r.fine_anchor hj) huv
      (fun x hx => (key_eq.mp (he x hx)).rough j ha hh)

theorem second_packet (ha : a ≤ j) (hj : j < g) (hu : t u ≠ 0)
    (he : Fixed s (fun x => stream (U.V H a i) t X Y x u)) :
    Few s (stream (U.packet e j) t X Y) (secondCost U e j (Fintype.card ι) M) := by
  unfold secondCost
  have hh := hj.trans_le r.top
  refine pack ?_ (slot_cases ?_) (r.exact_few j)
  · exact digit_next (X := X) (Y := Y) (Nat.mul_pos (U.pos j) (U.ppos j)) (U.raw_pos j)
      r.pos r.times (r.raw_anchor hj) hu
      (fun x hx y hy => (key_eq.mp (he x hx y hy)).raw j ha hh)
  · intro hp
    have hv := r.regular j ha hj hp
    exact Tame.coarse_floor (Regular.toTame hv) (D := U.D j) (X := X) (Y := Y)
      (by exact_mod_cast U.pos j) r.times (r.fine_anchor hj) hu
      (fun x hx y hy => (key_eq.mp (he x hx y hy)).rough j ha hh)

theorem joint_packet (ha : a ≤ j) (hj : j < g) (hu : t u ≠ 0) (hv : t v ≠ 0) (huv : t u ≠ t v)
    (he : Fixed s (fun x => stream (U.W H 0) t X Y x u))
    (hf : Fixed s (fun x => stream (U.W H 0) t X Y x v)) :
    Few s (stream (U.packet e j) t X Y) (jointCost U e j (Fintype.card ι) M) := by
  unfold jointCost
  have hh := hj.trans_le r.top
  refine pack ?_ (slot_cases ?_) (r.exact_few j)
  · exact digit_next (X := X) (Y := Y) (Nat.mul_pos (U.pos j) (U.ppos j)) (U.raw_pos j)
      r.pos r.times (r.raw_anchor hj) hu
      (fun x hx y hy => (w_eq.mp (he x hx y hy)).raw j (Nat.zero_le _) hh)
  · intro hp
    have ht := r.regular j ha hj hp
    exact Tame.triple_floor (Regular.toTame ht) (D := U.D j) (X := X) (Y := Y)
      (by exact_mod_cast U.pos j) r.times (r.fine_anchor hj) hu hv huv
      (fun x hx y hy => (w_eq.mp (he x hx y hy)).fine j (Nat.zero_le _) hh (Nat.zero_le _))
      (fun x hx y hy => (w_eq.mp (hf x hx y hy)).fine j (Nat.zero_le _) hh (Nat.zero_le _))

end Rows
end Layout
end
end Erdos1183.Word


/-! Partial traversal of the slot in the step band. Choose the
smaller of the quotient range and the full rotated-bin count. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

variable {α ι : Type*} [Fintype ι] {s : Finset α} {M : ℕ} {t : ι → ℤ} {X Y : α → ℤ}

namespace Layout
variable {U : Layout} {H a e i j g v : ℕ}


namespace Rows
variable (r : U.Rows H a e i g M s t X Y)


def bins (U : Layout) (j : ℕ) :=
  ∏ l, ((U.slot j).p l/(U.slot j).L+1)

def basic (U : Layout) (j n M : ℕ) := active U j (carryCost n M *
  slopeFixedCost n M (U.slot j).m (U.P j) (U.slot j).B)

def tail (U : Layout) (i v : ℕ) :=
  min (U.R i) (v/U.P i+1) * min v (bins U i)

def factor (U : Layout) (i v : ℕ) :=
  (∏ j ∈ range i, U.R j * bins U j) * tail U i v

def overhead (U : Layout) (e j n M : ℕ) :=
  digitCost n M * (basic U j n M * exactCost U e j n M)

theorem bins_pos (U : Layout) (j : ℕ) : 0 < bins U j :=
  prod_pos fun _ _ => Nat.succ_pos _

theorem restrict_slope (hv : ∀ x ∈ s, 0 ≤ Y x ∧ Y x < (v:ℤ)*U.D i) :
    Few s (fun x => U.Q i (Y x)) v := by
  by_cases hn : v = 0
  · have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
      have h := hv x hx; rw [hn,Nat.cast_zero,zero_mul] at h; omega)
    exact ⟨∅,by simp,by simp [hs]⟩
  have hd : (0:ℤ) < U.D i := by exact_mod_cast U.pos i
  refine Few.mono (few_int (k := v-1) ?_) (by omega)
  intro x hx y hy
  have h1 : U.Q i (Y x) < v := (Int.ediv_lt_iff_lt_mul hd).mpr (hv x hx).2
  have h2 : 0 ≤ U.Q i (Y y) := Int.ediv_nonneg (hv y hy).1 hd.le
  omega

theorem raw_slope (hv : ∀ x ∈ s, 0 ≤ Y x ∧ Y x < (v:ℤ)*U.D i) :
    Few s (fun x => U.raw i (Y x)) (min (U.R i) (v/U.P i+1)) := by
  rcases le_total (U.R i) (v/U.P i+1) with hl|hl
  · rw [min_eq_left hl]
    exact digit_any _ (U.raw_pos i) _ Y
  rw [min_eq_right hl]
  have hd : (0:ℤ) < U.D i := by exact_mod_cast U.pos i
  have hp : (0:ℤ) < U.P i := by exact_mod_cast U.ppos i
  have hh : Few s (fun x => U.Q i (Y x)/(U.P i:ℤ)) (v/U.P i+1) := by
    apply few_int
    intro x hx y hy
    have h1 : U.Q i (Y x) < v := (Int.ediv_lt_iff_lt_mul hd).mpr (hv x hx).2
    have h2 : 0 ≤ U.Q i (Y y) := Int.ediv_nonneg (hv y hy).1 hd.le
    rw [Int.natCast_ediv]
    exact (sub_le_self _ (Int.ediv_nonneg h2 hp.le)).trans (Int.ediv_le_ediv hp h1.le)
  refine hh.of_fibers ?_
  intro x _ y _ he
  rw [U.raw_eq,U.raw_eq,he]

include r

theorem slot_cost (ha : a ≤ j) (hj : j < g) :
    Few s (stream (U.fine j) t X Y) (bins U j * basic U j (Fintype.card ι) M) := by
  unfold basic active
  split
  next hp =>
    have h0 : Few s (stream (U.fine j) t X Y) (active U j 0) :=
      slot_cases fun hn => (hn hp).elim
    rw [active,ite_eq_left hp] at h0
    exact h0.mono (by rw [mul_one]; exact bins_pos _ _)
  next hp =>
    have hv := r.regular j ha hj hp
    have hh := Tame.anchor_floor (Regular.toTame hv) (D := U.D j) (X := X)
      (by exact_mod_cast U.pos j) r.times (r.fine_anchor hj) Y
    unfold anchorCost at hh
    unfold slopeFixedCost bins Layout.P Pane.P
    simp only [Int.toNat_natCast,mul_assoc] at hh ⊢
    rw [mul_left_comm]
    exact hh

theorem slot_limit (hv : ∀ x ∈ s, 0 ≤ Y x ∧ Y x < (v:ℤ)*U.D i) :
    Few s (stream (U.fine i) t X Y) (min v (bins U i) * basic U i (Fintype.card ι) M) := by
  rcases le_total (bins U i) v with h|h
  · rw [min_eq_right h]
    exact r.slot_cost r.low r.room
  rw [min_eq_left h]
  refine (restrict_slope hv).after ?_
  intro z hz hfix
  unfold basic
  refine slot_cases ?_
  intro hp
  have hs := r.regular i r.low r.room hp
  exact Tame.fixed_floor (Regular.toTame hs) (X := X) (Y := Y) (D := U.D i)
    (by exact_mod_cast U.pos i) r.times ((r.fine_anchor r.room).restrict hz) hfix

theorem step_packet (hv : ∀ x ∈ s, 0 ≤ Y x ∧ Y x < (v:ℤ)*U.D i) :
    Few s (stream (U.packet e i) t X Y)
      (tail U i v * overhead U e i (Fintype.card ι) M) := by
  have h := pack (r.raw_cost r.room (raw_slope hv)) (r.slot_limit hv) (r.exact_few i)
  unfold tail overhead
  convert h using 1
  ring

theorem full_packet (ha : a ≤ j) (hj : j < g) :
    Few s (stream (U.packet e j) t X Y)
      ((U.R j * bins U j) * overhead U e j (Fintype.card ι) M) := by
  have h := pack (r.raw_any hj) (r.slot_cost ha hj) (r.exact_few j)
  unfold overhead
  convert h using 1
  ring

end Rows
end Layout
end
end Erdos1183.Word
