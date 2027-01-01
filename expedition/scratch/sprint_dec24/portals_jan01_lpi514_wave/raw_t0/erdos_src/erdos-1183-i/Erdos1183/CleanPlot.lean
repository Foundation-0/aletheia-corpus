import Erdos1183.CleanPhysical
import Erdos1183.CleanRegion

/-!
Physical position inventories. Every listed site is marked even if
it occurs only as a collateral reading. A tuple may mix different
activation bands in the same assignment slab.
-/
namespace Erdos1183.Near.Schedule.Phase
open Finset Law Erdos1183.Word Erdos1183.Growth
open scoped Classical
noncomputable section

variable {α τ : Type*} [Fintype α] {p : Phase} {S : Finset ℕ}
  {r : Round α τ (p.Alphabet S)} {ν : Law α}

structure Plot (p : Phase) (S : Finset ℕ) (r : Round α τ (p.Alphabet S)) (ν : Law α) where
  path : ∀ j, p.Path S (r.row j).height (r.row j).length
  fixed : ∀ j a, 0 < ν.mass a → (r.row j).key a = (path j).key
  sites : τ → Finset ℕ
  contains : ∀ j d, (path j).token d ∈ sites j
  bound : ∀ j, (sites j).card ≤ 2^(((r.row j).height+1)^2)

namespace Plot
variable (f : p.Plot S r ν)

def palette : Palette τ (Set ℕ) (Set ℕ) where
  signs k i := (f.sites k).image (p.main i)
  labels k _ l := (f.sites k).image (p.fastName l)

def atlas : Round.Atlas r ν (Set ℕ) (Set ℕ) ℕ where
  key j := (f.path j).key
  fixed := f.fixed
  letters j := (f.path j).letters
  palette := f.palette
  token j := (f.path j).token
  unique j := (f.path j).unique
  collision j k x y he :=
    mem_image_of_mem _ (show (f.path j).token x ∈ f.sites k from he ▸ f.contains k y)

theorem room (hf : r.fit) (j k : τ) : (f.sites k).card ≤ rowRoom (r.row j).height := by
  have hi := (hf j).near
  have hk := (hf k).reaches
  have he : (r.row k).height+1 ≤ ((r.row j).height+1)^2 := by
    nlinarith only [hi,hk,Nat.zero_le (r.row j).height]
  refine (f.bound _).trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [show 4 = 2*2 from rfl,pow_mul]
  exact Nat.pow_le_pow_left he _

theorem signs (hf : r.fit) (j k : τ) :
    (f.palette.signs k (r.row j).height).card ≤ rowRoom (r.row j).height :=
  card_image_le.trans (f.room hf j k)

theorem labels (hf : r.fit) (j k : τ) (l : ℕ) :
    (f.palette.labels k (r.row j).height l).card ≤ rowRoom (r.row j).height :=
  card_image_le.trans (f.room hf j k)

theorem member_main {k : τ} {x y i : ℕ} (hy : y ∈ f.sites k)
    (he : p.main i x = p.main i y) : p.main i x ∈ f.palette.signs k i :=
  mem_image.mpr ⟨y,hy,he.symm⟩

theorem member_label {k : τ} {x y i l : ℕ} (hy : y ∈ f.sites k)
    (he : p.fastName l x = p.fastName l y) : p.fastName l x ∈ f.palette.labels k i l :=
  mem_image.mpr ⟨y,hy,he.symm⟩

end Plot
end
end Erdos1183.Near.Schedule.Phase
