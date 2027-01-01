import Erdos1183.WordCenter

/-! Common-midpoint repetitions have few different main labels,
regardless of the unobserved large radices. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits


namespace Layout
variable {U : Layout} {a i j H M : ℕ} {X d : ℤ} {s r t : Finset ℕ} {u : ℕ → ℕ}


def variation (U : Layout) (a i : ℕ) := ∑ j ∈ Icc a i, (8*(U.slot j).m+20)

structure Smooth (U : Layout) (a i M : ℕ) : Prop where
  valid : ∀ j ∈ Icc a i, U.P j ≠ 1 → (U.slot j).Valid M
  large : ∀ j ∈ Icc a i, 2*M < U.R j

namespace Endpoints

variable (h : U.Endpoints H a i M X d s u) (hs : U.Smooth a i M)
include h hs

theorem one (hj : j ∈ Icc a i) (hr : FlatOn s r (distance u)) (ht : FlatOn r t (distance u)) :
    Track t (fun z => (U.raw j (posAt X d z), U.rough j (posAt X d z))) (8*(U.slot j).m+20) := by
  obtain ⟨ha,hi⟩ := mem_Icc.mp hj
  have hl : j < H := hi.trans_lt (Nat.lt_of_succ_lt h.move.room)
  have hh (z : ℕ) (hz : z ∈ s) := key_eq.mp (h.paired z hz).2
  have hu : Track t (fun z => U.raw j (posAt X d z)) 0 :=
    (raw_track (h.carrier (Nat.mul_pos (U.pos j) (U.ppos j))) hr (U.raw_pos j)
      (by exact_mod_cast hs.large _ hj) (fun z hz => (hh z hz).raw j ha hl)).restrict ht.1
  have hv : Track t (fun z => U.rough j (posAt X d z)) (8*(U.slot j).m+20) := by
    by_cases hp : U.P j = 1
    · refine (track_const ?_).mono (Nat.zero_le _)
      intro x _ y _
      apply (U.slot j).refine_main
      apply (U.slot j).periodic
      change U.val j (posAt X d x) = U.val j (posAt X d y)
      simp [val,Digits.read,hp]
    exact Tame.paired (Regular.toTame (hs.valid _ hj hp)) h.lengths
      (h.carrier (U.pos j)) hr ht (fun z hz => (hh z hz).rough j ha hl)
  have hf := hu.pair hv
  rw [zero_add] at hf
  exact hf

theorem count :
    (s.image fun z => U.V H a i (posAt X d z)).card ≤ 4*(U.variation a i+1) := by
  apply paired_count (h := distance u) (fun j hj => (h.lengths.pos j hj).ne')
  intro r t hr ht
  have hh := track_pi (fun j : ↥(Icc a i) => fun z => (U.raw j (posAt X d z),
    U.rough j (posAt X d z))) (fun j => 8*(U.slot j).m+20)
    (fun j => h.one hs j.property hr ht)
  have heq : (∑ j : ↥(Icc a i), (8 * (U.slot j).m + 20)) = U.variation a i :=
    sum_coe_sort (Icc a i) (fun j => 8*(U.slot j).m + 20)
  rw [heq] at hh
  refine hh.of_fibers ?_
  intro x hx y hy he
  have hu := Agree.of_quot (b := i+1) (e := 0)
    (h.upper (hr.1 (ht.1 hx)) (hr.1 (ht.1 hy))) h.move.room.le
  refine key_eq.mpr ⟨hu.top,?_,?_,?_,?_⟩
  · intro j hj hl
    by_cases hv : j ≤ i
    · exact (Prod.mk.inj (congrFun he ⟨j,mem_Icc.mpr ⟨hj,hv⟩⟩)).1
    exact hu.raw j (by omega) hl
  · intro j hj hl
    by_cases hv : j ≤ i
    · exact (Prod.mk.inj (congrFun he ⟨j,mem_Icc.mpr ⟨hj,hv⟩⟩)).2
    exact hu.rough j (by omega) hl
  · exact fun j _ hj hv => hu.fine j hv hj hv
  · intro j _ _ hj; omega

end Endpoints
end Layout
end
end Erdos1183.Word
