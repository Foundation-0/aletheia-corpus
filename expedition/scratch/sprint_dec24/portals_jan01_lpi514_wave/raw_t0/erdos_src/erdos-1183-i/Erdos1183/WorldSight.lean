import Erdos1183.World

/-! Equal slow histories and one fast symbol suffice for every
earlier reading. The fast phase can be shifted independently. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
variable {x y : ℕ}

def Sight (P : World) (e l x y : ℕ) :=
  P.book.W P.top e (P.atPos x) = P.book.W P.top e (P.atPos y) ∧
  (channels l).symbol (P.fast+x) = (channels l).symbol (P.fast+y)

namespace Sight
variable {e f : ℕ}

theorem mono (h : P.Sight e l x y) (hf : f ≤ e) (hk : k ≤ l) : P.Sight f k x y :=
  ⟨Layout.w_eq.mpr ((Layout.w_eq.mp h.1).mono le_rfl le_rfl hf),symbols hk h.2⟩

theorem zero (h : P.Sight e l x y) : P.book.W P.top 0 (P.atPos x) =
    P.book.W P.top 0 (P.atPos y) := (h.mono (Nat.zero_le _) le_rfl).1

theorem sign_eq (h : P.Sight e l x y) (i : ℕ) :
    P.book.plus P.top (back i) i (P.atPos x) = P.book.plus P.top (back i) i (P.atPos y) :=
  Layout.w_plus h.1 _ _

theorem ordinary (h : P.Sight e l x y) (ht : exacted (epoch P.B t) ≤ e)
    (hk : k ≤ l) : P.phase.name t k x = P.phase.name t k y := by
  have hv := h.mono ht hk
  by_cases h₀ : k = 0
  · subst k; exact P.phase.zero.mpr hv.1
  exact (P.phase.positive (Nat.pos_of_ne_zero h₀)).mpr hv

theorem earlier (h : P.Sight (exacted i) (group (back i)) x y)
    (hi : P.B < i) (ht : P.B < t) (hj : t < sign P.B i) (hk : k ≤ group t) :
    P.phase.name t k x = P.phase.name t k y := by
  have hp := P.ready i hi
  have h₁ := old_cut P.large hp.pos ht hj
  exact h.ordinary (exact_mono ((epoch_le ht).trans (h₁.le.trans hp.back)))
    (hk.trans (group_mono (Nat.zero_lt_of_lt ht) h₁.le))

theorem of_residues (hw : P.book.W P.top e (P.atPos x) = P.book.W P.top e (P.atPos y))
    (hz : P.atPos x ≡ P.atPos y [ZMOD ((channels l).period:ℤ)]) :
    P.Sight e l x y := by
  have ht : x ≡ y [MOD (channels l).period] :=
    Int.natCast_modEq_iff.mp (Int.ModEq.add_left_cancel' P.shift hz)
  exact ⟨hw,(valid l).cyclic (ht.add_left _)⟩

end Sight

def ReadsSight (P : World) (S : Finset ℕ) (e l : ℕ) (w : ℕ → Bool) :=
  ∀ x ∈ S, ∀ y ∈ S, P.Sight e l x y → w x = w y

theorem ReadsSight.raise {e f : ℕ} {w : ℕ → Bool} (h : P.ReadsSight S e l w)
    (hs : T ⊆ S) (he : e ≤ f) (hl : l ≤ k) : P.ReadsSight T f k w :=
  fun x hx y hy hh => h x (hs hx) y (hs hy) (hh.mono he hl)

theorem ReadsSight.xor {e : ℕ} {w z : ℕ → Bool} (h : P.ReadsSight S e l w)
    (g : P.ReadsSight S e l z) : P.ReadsSight S e l (fun x => w x ^^ z x) := by
  intro x hx y hy he
  exact congrArg₂ Bool.xor (h x hx y hy he) (g x hx y hy he)
end World
end
end Erdos1183
