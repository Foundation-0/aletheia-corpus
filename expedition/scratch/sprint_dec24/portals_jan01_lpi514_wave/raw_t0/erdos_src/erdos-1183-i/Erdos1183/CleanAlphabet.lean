import Erdos1183.CleanChecks
import Erdos1183.WordTwice
import Erdos1183.TimePrefix

/-!
Concrete keys at a physical phase. Ordinary trials use exacted W
and the fast prefix at positive levels. The table contains only
legal names on the finite footprint. Auxiliary signs are marked by
a coarser main name so that even an uncharged alias becomes stale.
-/
namespace Erdos1183.Near.Schedule
open Finset Erdos1183.Word Erdos1183.Growth
open scoped Classical
noncomputable section

structure Phase where
  book : Layout
  top : ℕ
  shift : ℤ
  fast : ℕ
  start : ℕ → ℕ
  mono : Monotone start

namespace Phase
variable (p : Phase) {u v l m i x y : ℕ}

def place (x : ℕ) := p.shift + x

def exacted (u : ℕ) := Time.exacted (p.start u)

theorem monotone : Monotone p.exacted := fun _ _ h =>
  Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (lg_mono (p.mono h))))

def slow (u x : ℕ) := p.book.W p.top (p.exacted u) (p.place x)
def extra (l x : ℕ) :=
  if l = 0 then none else some ((channels l).symbol (p.fast + x))

def name (u l x : ℕ) := (p.slow u x,p.extra l x)

abbrev Alphabet (S : Finset ℕ) (u l : ℕ) := ↥(S.image (p.name u l))

def key (S : Finset ℕ) (u l : ℕ) (x : S) : p.Alphabet S u l :=
  ⟨p.name u l x.val,mem_image_of_mem _ x.property⟩

def main (i x : ℕ) : Set ℕ :=
  {y | p.book.V p.top (Time.back i) i (p.place x) =
    p.book.V p.top (Time.back i) i (p.place y)}

def fastName (l x : ℕ) : Set ℕ :=
  {y | p.book.W p.top 0 (p.place x) = p.book.W p.top 0 (p.place y) ∧
    (channels l).symbol (p.fast + x) = (channels l).symbol (p.fast + y)}

theorem main_eq : p.main i x = p.main i y ↔
    p.book.V p.top (Time.back i) i (p.place x) =
      p.book.V p.top (Time.back i) i (p.place y) := by
  refine ⟨fun h => (show y ∈ p.main i x from h.symm ▸ (show y ∈ p.main i y from rfl)),?_⟩
  intro h; unfold main; rw [h]

theorem fast_eq : p.fastName l x = p.fastName l y ↔
    p.book.W p.top 0 (p.place x) = p.book.W p.top 0 (p.place y) ∧
      (channels l).symbol (p.fast + x) = (channels l).symbol (p.fast + y) := by
  refine ⟨fun h => (show y ∈ p.fastName l x from
    h.symm ▸ (show y ∈ p.fastName l y from ⟨rfl,rfl⟩)),?_⟩
  rintro ⟨h,k⟩; unfold fastName; rw [h,k]

theorem zero : p.name u 0 x = p.name u 0 y ↔ p.slow u x = p.slow u y := by
  simp [name,extra]

theorem positive (hl : 0 < l) : p.name u l x = p.name u l y ↔
    p.slow u x = p.slow u y ∧
      (channels l).symbol (p.fast + x) = (channels l).symbol (p.fast + y) := by
  simp [name,extra,hl.ne']

theorem lower (hu : u ≤ v) (hl : l ≤ m) (he : p.name v m x = p.name v m y) :
    p.name u l x = p.name u l y := by
  have hw := Layout.w_eq.mp (Prod.mk.inj he).1
  have hs : p.slow u x = p.slow u y :=
    Layout.w_eq.mpr (hw.mono le_rfl le_rfl (p.monotone hu))
  by_cases hz : l = 0
  · subst l; exact p.zero.mpr hs
  have hp := Nat.pos_of_ne_zero hz
  exact (p.positive hp).mpr ⟨hs,symbols hl ((p.positive (hp.trans_le hl)).mp he).2⟩

theorem plus (i : ℕ) (he : p.name u l x = p.name u l y) :
    p.book.plus p.top (Time.back i) i (p.place x) =
      p.book.plus p.top (Time.back i) i (p.place y) :=
  Layout.w_plus (Prod.mk.inj he).1 _ _

theorem to_main (i : ℕ) (he : p.name u l x = p.name u l y) :
    p.main i x = p.main i y := p.main_eq.mpr (Layout.plus_V (p.plus i he))

theorem to_fast (hl : 0 < l) (he : p.name u l x = p.name u l y) :
    p.fastName l x = p.fastName l y := by
  obtain ⟨hw,hf⟩ := (p.positive hl).mp he
  exact p.fast_eq.mpr ⟨Layout.w_eq.mpr
    ((Layout.w_eq.mp hw).mono le_rfl le_rfl (Nat.zero_le _)),hf⟩

end Phase
end
end Erdos1183.Near.Schedule
