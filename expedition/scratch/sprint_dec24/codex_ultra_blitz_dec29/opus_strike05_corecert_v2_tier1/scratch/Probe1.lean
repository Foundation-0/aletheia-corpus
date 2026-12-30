import Init
set_option autoImplicit false
open Std Lean.Grind

theorem traceConst {R : Type} [CommRing R] (σ : R → R) (hadd : ∀ a b, σ (a + b) = σ a + σ b)
    (h1 : σ 1 = 1) (norm : ∀ x, x ≠ 0 → x * σ x = 1) (x : R) (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    x + σ x + 1 = 0 := by
  have a := norm x hx
  have b := norm (x+1) hx1
  rw [hadd, h1] at b
  grind

theorem traceAdd {R : Type} [CommRing R] (σ : R → R) (hadd : ∀ a b, σ (a + b) = σ a + σ b)
    (x y : R) (hx : x + σ x + 1 = 0) (hy : y + σ y + 1 = 0) (hxy : (x+y) + σ (x+y) + 1 = 0) :
    (1 : R) = 0 := by
  rw [hadd] at hxy
  grind

theorem existsOutside {α : Type} [DecidableEq α] :
    ∀ (l f : List α), l.Nodup → f.length < l.length → ∃ x ∈ l, x ∉ f
  | [], f, _, h => by simp at h
  | a :: t, f, nd, h => by
    by_cases ha : a ∈ f
    · have nd' := List.nodup_cons.mp nd
      have hl : (f.erase a).length < t.length := by
        have hp := List.length_pos_of_mem ha
        rw [List.length_erase_of_mem ha]; simp only [List.length_cons] at h; omega
      obtain ⟨x, hx, hxf⟩ := existsOutside t (f.erase a) nd'.2 hl
      have hne : x ≠ a := fun e => nd'.1 (e ▸ hx)
      exact ⟨x, List.mem_cons_of_mem _ hx, fun m => hxf ((List.mem_erase_of_ne hne).mpr m)⟩
    · exact ⟨a, by simp, ha⟩

section Ord
variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

example (x : R) (h : 0 ≤ (x - 1)*(3/2 - x)) : 0 ≤ -2*x^2 + 5*x - 3 := by grind

example (x : R) (h1 : 1 ≤ x) (h2 : x ≤ 2) (h : 0 ≤ (x - 1)*(2 - x)) :
    0 ≤ (1 - 3448812211044/100000000000)*x^2 + 2*(3448812211044/100000000000)*x + (0 - 3448812211044/100000000000) := by
  grind

example : (12345678901234567890123 : R) / 1000000000000 < 12345678901235 := by grind
end Ord

inductive F4 | o | l | w | v deriving DecidableEq, Repr
namespace F4
def add : F4 → F4 → F4
  | o, a => a | a, o => a
  | l, l => o | l, w => v | l, v => w
  | w, l => v | w, w => o | w, v => l
  | v, l => w | v, w => l | v, v => o
def mul : F4 → F4 → F4
  | o, _ => o | _, o => o
  | l, a => a | a, l => a
  | w, w => v | w, v => l
  | v, w => l | v, v => w
def all : List F4 := [o, l, w, v]
theorem mul_comm : ∀ a b : F4, mul a b = mul b a := by intro a b; cases a <;> cases b <;> rfl
theorem distrib : ∀ a b c : F4, mul a (add b c) = add (mul a b) (mul a c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
end F4
