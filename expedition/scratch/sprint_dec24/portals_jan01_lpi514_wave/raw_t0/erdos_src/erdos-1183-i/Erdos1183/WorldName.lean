import Erdos1183.WorldRay

/-! Finite sign alphabets on the legal positions of one slab.
The single default name is unused on legal positions. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}

abbrev baseName (P : World) (x : ℕ) := P.book.W P.top 0 (P.atPos x)
abbrev refined (P : World) (i x : ℕ) :=
  P.book.plus P.top (back i) i (P.atPos x)
abbrev coarse (P : World) (i x : ℕ) :=
  P.book.V P.top (back i) i (P.atPos x)

abbrev Keys {α : Type*} [DecidableEq α] (S : Finset ℕ) (k : ℕ → α) :=
  Option ↥(S.image k)

def entry {α : Type*} [DecidableEq α] (S : Finset ℕ) (k : ℕ → α) (x : ℕ) : Keys S k :=
  if h : x ∈ S then some ⟨k x,mem_image_of_mem _ h⟩ else none

theorem entry_eq {α : Type*} [DecidableEq α] {x y : ℕ} {k : ℕ → α} (hx : x ∈ S)
    (hy : y ∈ S) : entry S k x = entry S k y ↔ k x = k y := by
  simp only [entry,dite_eq_left hx,dite_eq_left hy,Option.some.injEq,Subtype.mk.injEq]

abbrev Base (P : World) (S : Finset ℕ) := Keys S P.baseName
abbrev Signs (P : World) (S : Finset ℕ) (i : ℕ) := Keys S (P.refined i)

def fair (α : Type*) : Near.Bank α := fun _ => ⟨1/2,by constructor <;> norm_num⟩

namespace Ray
variable {r q : Ray}

def letter (P : World) (S : Finset ℕ) (i : ℕ) (r : Ray) (j : ℕ) : P.Signs S i :=
  entry S (P.refined i) (r.point (min j (pad i)))

theorem letter_eq (hr : r.Fits P S) (hq : q.Fits P S) (hi : r.i = i) (he : q.i = i)
    (j k : ℕ) :
    letter P S i r j = letter P S i q k ↔
    Layout.line (P.book.plus P.top (back i) i) (pad i) (P.atPos r.x) r.d j =
    Layout.line (P.book.plus P.top (back i) i) (pad i) (P.atPos q.x) q.d k := by
  have hx := hr.legal (min j (pad i)) (by rw [hi];exact min_le_right ..)
  have hy := hq.legal (min k (pad i)) (by rw [he];exact min_le_right ..)
  rw [letter,letter,entry_eq hx hy,Layout.line,Layout.line,← at_eq,← at_eq]
  rfl

def main (P : World) (i : ℕ) (r : Ray) :=
  Layout.line (P.book.V P.top (back i) i) (pad i) (P.atPos r.x) r.d

theorem main_at {r : Ray} (hj : j ≤ pad i) :
    main P i r j = P.coarse i (r.point j) := by
  rw [main,Layout.line,min_eq_left hj,← at_eq]
  rfl

end Ray
end World
end
end Erdos1183
