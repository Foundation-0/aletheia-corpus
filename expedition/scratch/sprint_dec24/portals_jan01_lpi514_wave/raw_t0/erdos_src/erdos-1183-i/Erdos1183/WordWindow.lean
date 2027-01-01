import Erdos1183.WordTwice
import Erdos1183.WordLoad
import Erdos1183.TreePack

/-! Connect both word multiplicity estimates directly to the
many-start packing theorem. Every phase is allowed. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


open Erdos1183.Tree.Many Erdos1183.Terminal

variable {M d b₀ : ℕ} {W₀ : Finset ℕ} {τ : ℤ}

def shifted (U : Layout) (H e : ℕ) (τ : ℤ) (x : ℕ) := U.W H e (τ+x)

theorem window_load (hh : i ≤ H)
    (hs : ∀ x ∈ W₀, ∀ y ∈ W₀, x < y + U.D i) (e : ℕ) (τ : ℤ) :
    Loads (U.shifted H e τ) W₀ (2 * ∏ j ∈ range i, U.P j) := by
  intro v
  let s := W₀.filter fun x => U.shifted H e τ x = v
  let X := fun x : ℕ => τ+x
  have hd (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s) :
      |X x-X y| < (U.D i:ℤ) := by
    have ha := (mem_filter.mp hx).1
    have hb := (mem_filter.mp hy).1
    have := hs x ha y hb
    have := hs y hb x ha
    rw [abs_lt]; unfold X; omega
  have he : Fixed s (fun x => U.W H e (X x)) :=
    fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have h := (load hh hd he).card
  have hin : Function.Injective X := fun x y hxy => by unfold X at hxy; omega
  rwa [card_image_of_injective _ hin] at h

theorem Moving.row_load (h : U.Moving H i M) (hd : U.Band i d)
    (e : ℕ) (τ : ℤ) (a : ℕ) : Loads (U.shifted H e τ) (row a d M) 2 := by
  intro v
  have hh := h.twice (f := U.W H e) (le_refl i) hd
    (fun _ _ he => w_plus he i i) (τ+a) v
  apply le_trans _ hh
  refine le_trans ?_ (card_image_le (f := fun j : ℕ => a+j*d))
  apply card_le_card
  intro x hx
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_row.mp hs
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by simpa [shifted,add_assoc] using he⟩,rfl⟩

end Layout
end
end Erdos1183.Word
