import Erdos1183.TreeWordRisk

/-! A sign label discards the lowest a slots. Retaining their
ordinary digits separately costs a factor depending only on a. -/
namespace Erdos1183.Word.Layout
open Finset Row Erdos1183.Tree.Many
open scoped Classical
noncomputable section

variable {U : Layout} {a i j r H M d : ℕ} {x y : ℤ} {s : Finset ℕ}

def signLoad (U : Layout) (a r : ℕ) :=
  (2 * ∏ j ∈ range r, U.P j) * ∏ j ∈ range a, U.R j

theorem sign_few {X : ℕ → ℤ} (hh : r ≤ H)
    (hd : ∀ x ∈ s, ∀ y ∈ s, |X x-X y| < (U.D r:ℤ))
    (he : Fixed s (fun x => U.plus H a i (X x))) :
    Few s X (signLoad U a r) := by
  have hq : Few s (fun x => U.Q r (X x)) 2 := by
    apply few_int (k := 1)
    intro x hx y hy
    exact (abs_le.mp (Q_close (hd x hx y hy))).2
  have hv := few_pi (fun j : ↥(range r) => fun x => U.val j (X x))
    (fun j => U.P j) (s := s)
    (fun j => few_residue (fun x => U.Q j (X x)) (U.ppos j))
  have hr := few_pi (fun j : ↥(range a) => fun x => U.raw j (X x))
    (fun j => U.R j) (s := s)
    (fun j => few_residue (fun x => X x / ((U.D j * U.P j:ℕ):ℤ)) (U.raw_pos j))
  rw [prod_coe_sort] at hv hr
  refine ((hq.pair hv).pair hr).of_fibers ?_
  intro x hx y hy hw
  obtain ⟨hz,hc⟩ := Prod.mk.inj hw
  obtain ⟨ht,hv⟩ := Prod.mk.inj hz
  have hs : ∀ j < r, U.raw j (X x) = U.raw j (X y) := by
    intro j hj
    by_cases h : j < a
    · exact congrFun hc ⟨j,mem_range.mpr h⟩
    exact (key_eq.mp (he x hx y hy)).raw j (by omega) (hj.trans_le hh)
  have hf := telescope hs
  rw [ht,sub_self,mul_zero,add_zero,sum_eq_zero] at hf
  · exact sub_eq_zero.mp hf
  · intro j hj
    have h : U.val j (X x) = U.val j (X y) := congrFun hv ⟨j,hj⟩
    rw [diff,h,sub_self,mul_zero]

theorem sign_load (hh : r ≤ H)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x < y + U.D r) (a i : ℕ) (τ : ℤ) :
    Loads (fun x : ℕ => U.plus H a i (τ+x)) s (signLoad U a r) := by
  intro v
  let c := s.filter fun x : ℕ => U.plus H a i (τ+x) = v
  let X := fun x : ℕ => τ+x
  have hd (x : ℕ) (hx : x ∈ c) (y : ℕ) (hy : y ∈ c) :
      |X x-X y| < (U.D r:ℤ) := by
    have ha := (mem_filter.mp hx).1
    have hb := (mem_filter.mp hy).1
    have := hs x ha y hb
    have := hs y hb x ha
    rw [abs_lt]; unfold X; omega
  have he : Fixed c (fun x => U.plus H a i (X x)) :=
    fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have h := (sign_few hh hd he).card
  have hin : Function.Injective X := fun x y hxy => by unfold X at hxy; omega
  rwa [card_image_of_injective _ hin] at h

end
end Erdos1183.Word.Layout
