import Erdos1183.PlaneAvoid

/-! Integrate a single first-conditioned record. The entries in a
record may be dependent. Their lower avoidance rate is applied
only to entries whose other required records all succeeded. -/
namespace Erdos1183.Near.Remote
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n A : ℕ}
    [Fintype W] [DecidableEq W] {μ : Law (W → Bool)}

variable {Z : Type*} [DecidableEq Z] {z : Z} {T : Finset Z}
  {N : W → Finset Z} {q : W → ℝ} {R : ℝ} {I : Finset W}

namespace StackCost

def live (N : W → Finset Z) (T : Finset Z) (w : W) :=
  {y : Z → W → Bool | ∀ j ∈ T, j ∈ N w → y j w = true}

def next (N : W → Finset Z) (q : W → ℝ) (R : ℝ) (z : Z) (w : W) :=
  if z ∈ N w then q w * R else q w

def bill (N : W → Finset Z) (I : Finset W) (T : Finset Z) (q : W → ℝ)
    (y : Z → W → Bool) := ∏ w ∈ I, (1 - q w * ind (live N T w) y)

omit [Fintype W] [DecidableEq W] in
theorem next_bound (hr : R ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ w ∈ I, q w ∈ Set.Icc (0:ℝ) 1) :
    ∀ w ∈ I, next N q R z w ∈ Set.Icc (0:ℝ) 1 := by
  intro w hw
  have hh := hq w hw
  unfold next
  split
  · exact ⟨mul_nonneg hh.1 hr.1,(mul_le_of_le_one_right hh.1 hr.2).trans hh.2⟩
  exact hh

omit [Fintype W] [DecidableEq W] in
theorem separate (hz : z ∉ T) (y : Z → W → Bool) (f : W → Bool) (w : W) :
    Function.update y z f ∈ live N (insert z T) w ↔
      y ∈ live N T w ∧ (z ∈ N w → f w = true) := by
  constructor
  · intro h
    refine ⟨fun j hj hn => ?_,fun hh => ?_⟩
    · simpa only [Function.update_of_ne (show j ≠ z from fun e => hz (e ▸ hj))] using
        h j (mem_insert_of_mem hj) hn
    simpa only [Function.update_self] using h z (mem_insert_self _ _) hh
  rintro ⟨h,h'⟩ j hj hn
  rcases mem_insert.mp hj with rfl|ht
  · simpa only [Function.update_self] using h' hn
  rw [Function.update_of_ne (show j ≠ z from fun e => hz (e ▸ ht))]
  exact h _ ht hn

theorem peel (hz : z ∉ T) (hq : ∀ w ∈ I, q w ∈ Set.Icc (0:ℝ) 1)
    (ha : ∀ U, μ.P (allNo U) ≤ (1-R)^U.card) (y : Z → W → Bool) :
    μ.E (fun f => bill N I (insert z T) q (Function.update y z f)) ≤
      bill N I T (next N q R z) y := by
  let b := fun w => q w * ind (live N T w) y
  have hb (w) (hw : w ∈ I) : b w ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hq _ hw).1 (ind_nn _ _),
      (mul_le_of_le_one_right (hq _ hw).1 (ind_le _ _)).trans (hq _ hw).2⟩
  let u := fun w => if z ∈ N w then b w else 0
  let a := fun w => if z ∈ N w then 1 else 1 - b w
  have hu : ∀ w ∈ I, u w ∈ Set.Icc (0:ℝ) 1 := by
    intro w hw
    unfold u
    split
    · exact hb _ hw
    exact ⟨le_rfl,zero_le_one⟩
  have hp : 0 ≤ ∏ w ∈ I, a w := by
    apply prod_nonneg
    intro w hw
    unfold a
    split
    · exact zero_le_one
    exact sub_nonneg.mpr (hb w hw).2
  have hl : (fun f => bill N I (insert z T) q (Function.update y z f)) =
      fun f => (∏ w ∈ I, a w) * ∏ w ∈ I, (1 - u w * ind (ask w true) f) := by
    funext f
    rw [← prod_mul_distrib]
    unfold bill
    refine prod_congr rfl ?_
    intro w _
    have he := separate (N := N) hz y f w
    by_cases hx : z ∈ N w <;> by_cases hy : y ∈ live N T w <;> cases hf : f w <;>
      simp [a,u,b,ind,cut,ask,he,hx,hy,hf]
  rw [hl,Law.E_mul]
  refine (mul_le_mul_of_nonneg_left (relax ha I u hu) hp).trans_eq ?_
  rw [← prod_mul_distrib]
  unfold bill
  apply prod_congr rfl
  intro w _
  by_cases hx : z ∈ N w <;> simp [a,u,b,next,hx,mul_assoc,mul_comm,mul_left_comm]

end StackCost
end
end Erdos1183.Near.Remote
