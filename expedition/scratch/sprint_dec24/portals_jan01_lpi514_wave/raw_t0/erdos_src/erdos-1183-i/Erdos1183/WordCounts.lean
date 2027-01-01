import Erdos1183.WordLocal

/-! Counts of whole admissible rows through a fixed anchor. All costs
here are integers. In particular the step classes need no rounding
of rational products. -/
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


def rate (U : Layout) (a e i n M : ℕ) (c : ℕ → ℕ) (j : ℕ) :=
  if j < a then lowCost U j n M else if i < j then aboveCost U e j n M else c j

def budget (U : Layout) (a e i g n M : ℕ) (c : ℕ → ℕ) :=
  ∏ j ∈ range g, rate U a e i n M c j

def stepFactor (U : Layout) (i v j : ℕ) :=
  if j < i then U.R j*bins U j else if j = i then tail U i v else 1

theorem total_factor (hi : i < g) (U : Layout) (v : ℕ) :
    ∏ j ∈ range g, stepFactor U i v j = factor U i v := by
  rw [← prod_subset (f := stepFactor U i v) (s₁ := range (i+1)) (range_mono hi)
    (fun j _ hj => by
      have : i < j := by simp at hj; omega
      simp [stepFactor,not_lt.mpr this.le,this.ne'])]
  rw [prod_range_succ]
  unfold factor
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [stepFactor,mem_range.mp hj]
  · simp [stepFactor]

variable {u v : ι}
include r

theorem interpolate (c : ℕ → ℕ)
    (hc : ∀ j, a ≤ j → j ≤ i → Few s (stream (U.packet e j) t X Y) (c j)) :
    Few s (stream (U.W H e) t X Y) (budget U a e i g (Fintype.card ι) M c) := by
  unfold budget
  apply r.collect
  intro j hj
  unfold rate
  split
  · exact r.low_packet hj
  split
  · exact r.above_packet ‹_› hj
  · exact hc j (by omega) (by omega)

theorem repeated (huv : t u ≠ t v)
    (he : ∀ x ∈ s, stream (U.V H a i) t X Y x u = stream (U.V H a i) t X Y x v) :
    Few s (stream (U.W H e) t X Y)
      (budget U a e i g (Fintype.card ι) M (fun j => pairCost U e j (Fintype.card ι) M)) :=
  r.interpolate _ fun j ha hj => r.pair_packet ha (hj.trans_lt r.room) huv he

theorem extra_main (hu : t u ≠ 0) (he : Fixed s (fun x => stream (U.V H a i) t X Y x u)) :
    Few s (stream (U.W H e) t X Y)
      (budget U a e i g (Fintype.card ι) M (fun j => secondCost U e j (Fintype.card ι) M)) :=
  r.interpolate _ fun j ha hj => r.second_packet ha (hj.trans_lt r.room) hu he

theorem two_other (hu : t u ≠ 0) (hv : t v ≠ 0) (huv : t u ≠ t v)
    (he : Fixed s (fun x => stream (U.W H 0) t X Y x u))
    (hf : Fixed s (fun x => stream (U.W H 0) t X Y x v)) :
    Few s (stream (U.W H e) t X Y)
      (budget U a e i g (Fintype.card ι) M (fun j => jointCost U e j (Fintype.card ι) M)) :=
  r.interpolate _ fun j ha hj => r.joint_packet ha (hj.trans_lt r.room) hu hv huv he hf

theorem anchored {w : ℕ} (hd : ∀ x ∈ s, Y x < (w:ℤ)*U.D i) :
    Few s (stream (U.W H e) t X Y) (factor U i w *
      budget U a e i g (Fintype.card ι) M (fun j => overhead U e j (Fintype.card ι) M)) := by
  rw [← total_factor r.room,budget,← prod_mul_distrib]
  apply r.collect
  intro j hj
  unfold rate
  split
  next hlo =>
    have hl : j < i := hlo.trans_le r.low
    have hp : 0 < stepFactor U i w j := by
      rw [stepFactor,ite_eq_left hl]
      exact Nat.mul_pos (U.raw_pos j) (bins_pos U j)
    exact (r.low_packet hj).mono (Nat.le_mul_of_pos_left _ hp)
  split
  next hu =>
    rw [stepFactor,ite_eq_right (not_lt.mpr hu.le),ite_eq_right hu.ne',one_mul]
    exact r.above_packet hu hj
  next hi =>
    rcases (le_of_not_gt hi).eq_or_lt with h|h
    · subst j
      rw [stepFactor,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
      exact r.step_packet (fun x hx => ⟨(r.small x hx).1,hd x hx⟩)
    · rw [stepFactor,ite_eq_left h]
      exact r.full_packet (by omega) hj

end Rows
end Layout
end
end Erdos1183.Word
