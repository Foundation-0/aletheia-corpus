import Erdos1183.CleanCredit
import Erdos1183.CleanProxy

/-!
Concrete masks and the actual edited word in one epoch. Table alphabets
may vary at every height and level. The compared word is an arbitrary
initial row, with previously scheduled edits included automatically.
-/
namespace Erdos1183.Near.Schedule
open Finset
open scoped Classical
noncomputable section

structure Epoch (s : ℕ) (κ : ℕ → ℕ → Type*) where
  word : Word s
  Z : Sites s
  key : ∀ t h, Fin s → κ t h
  table : ∀ t h, κ t h → Bool

namespace Epoch
variable {J s i k t n h : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*} (p : Epoch s κ)

def masks (t : ℕ) : Masks s where
  base := p.Z ∩ draw (p.key t 0) (p.table t 0)
  trial h := draw (p.key t h) (p.table t h)

def edit (t : ℕ) := (p.masks t).through (group t)

def step (i : ℕ) (R : ℝ) (t : ℕ) : Step s where
  last := group t
  live := decide (t ≤ i + live i)
  threshold := trigger R i
  masks := p.masks t

def span (p : Epoch s κ) (i : ℕ) (R : ℝ) (t : ℕ) : ℕ → List (Step s)
  | 0 => []
  | n+1 => p.step i R t :: p.span i R (t+1) n

def applyEdits (p : Epoch s κ) (t : ℕ) (w : Word s) : ℕ → Word s
  | 0 => w
  | n+1 => p.applyEdits (t+1) (flip w (p.edit t)) n

def output (J : ℕ) (n : ℕ) : Word s := p.applyEdits J p.word n

theorem edit_in (t : ℕ) : p.edit t ⊆ p.Z :=
  Subset.trans ((p.masks t).nested (Nat.zero_le _)) inter_subset_left

theorem outside {u : Fin s} (hu : u ∉ p.Z) (t : ℕ) (w : Word s) (n : ℕ) :
    p.applyEdits t w n u = w u := by
  induction n generalizing t w with
  | zero => rfl
  | succ n ih =>
    rw [applyEdits,ih]
    exact flip_off (fun hh => hu (p.edit_in t hh))

theorem acted_eq (i : ℕ) (R : ℝ) (t : ℕ) (w : Word s) (n : ℕ) :
    acted w (p.span i R t n) = p.applyEdits t w n := by
  induction n generalizing t w with
  | zero => rfl
  | succ n ih =>
    rw [span,acted,ih,applyEdits]
    rfl

theorem apply_add (t : ℕ) (w : Word s) (m n : ℕ) :
    p.applyEdits t w (m+n) = p.applyEdits (t+m) (p.applyEdits t w m) n := by
  induction m generalizing t w with
  | zero => simp [applyEdits]
  | succ m ih =>
    rw [Nat.succ_add,applyEdits,applyEdits,ih]
    rw [show t+1+m = t+(m+1) by omega]

theorem span_order (hi : 0 < t) (hk : k ≤ group t) :
    ordered k (p.span i R t n) := by
  induction n generalizing t k with
  | zero => trivial
  | succ n ih =>
    exact ⟨hk,ih (Nat.succ_pos _) (group_mono hi (Nat.le_succ _))⟩

theorem span_live (i t n : ℕ) (R : ℝ) : shortLive (group i) (p.span i R t n) := by
  induction n generalizing t with
  | zero => simp [span,shortLive]
  | succ n ih =>
    intro g hg hl
    rw [span,List.mem_cons] at hg
    rcases hg with rfl|hg
    · exact live_width (of_decide_eq_true hl)
    · exact ih (t+1) g hg hl

theorem span_size (i t n : ℕ) (R : ℝ) : (p.span i R t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [span,List.length_cons,ih]

def origin (J i : ℕ) (R : ℝ) : Origin s where
  last := group i
  positive := group_pos i
  Z := p.Z
  masks := p.masks i
  entered := inter_subset_left
  early := p.word
  word := p.output J (i-J)
  changes _ hu := (p.outside hu J p.word _).symm
  quota := quota J i s R
  large := excess R i

theorem initial_word (J i : ℕ) (R : ℝ) :
    (p.origin J i R).initial.word = flip (p.output J (i-J)) (p.edit i) := rfl

theorem mask_gate (J i h : ℕ) (R : ℝ) :
    (p.origin J i R).mask (h+1) = (p.origin J i R).input (h+1) ∩
      draw (p.key i h) (p.table i h) := by
  cases h <;> rfl

theorem actual (hj : J ≤ i) (n : ℕ) :
    (run (p.origin J i R).initial (p.span i R (i+1) n)).word =
      p.output J (i-J+1+n) := by
  rw [run_word,p.acted_eq,p.initial_word]
  unfold output
  rw [show i-J+1+n = i-J+(n+1) by omega,p.apply_add J p.word (i-J) (n+1)]
  rw [show J+(i-J) = i by omega,applyEdits]

end Epoch
end
end Erdos1183.Near.Schedule
