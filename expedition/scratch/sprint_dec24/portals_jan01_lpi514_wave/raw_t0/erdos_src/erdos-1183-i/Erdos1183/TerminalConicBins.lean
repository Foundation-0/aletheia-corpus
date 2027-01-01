import Erdos1183.TerminalConicArc
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

/-! Coarse bins for monotone lattice branches. In each bin retain
one reference point. Every other point has a distinct displacement
of size at most the bin width. -/

namespace Erdos1183.Terminal.Conic
open Finset
open scoped Classical

variable {s k : ℕ} {a b c d : ℤ} {x y : Point}

def Bounded (s : ℕ) (x : Point) := |x.1| ≤ (s:ℤ) ∧ |x.2| ≤ (s:ℤ)

def total (s : ℕ) (x : Point) := (x.1+x.2+2*s).toNat
def bin (s k : ℕ) (x : Point) := total s x / k
def budgetArc (s k : ℕ) := 4*s/k+1+(2*k+1)^2

theorem bin_le (hx : Bounded s x) : bin s k x ≤ 4*s/k := by
  apply Nat.div_le_div_right
  have := abs_le.mp hx.1
  have := abs_le.mp hx.2
  unfold total
  omega

theorem close_bin (hk : 0 < k) (hx : Bounded s x) (hy : Bounded s y)
    (h : bin s k x = bin s k y) :
    |(x.1+x.2)-(y.1+y.2)| ≤ (k:ℤ) := by
  have h1 := Nat.mod_add_div (total s x) k
  have h2 := Nat.mod_add_div (total s y) k
  have h3 := Nat.mod_lt (total s x) hk
  have h4 := Nat.mod_lt (total s y) hk
  unfold bin at h
  rw [h] at h1
  have he : (total s x:ℤ) = x.1+x.2+2*s := by
    have := abs_le.mp hx.1
    have := abs_le.mp hx.2
    unfold total
    omega
  have he' : (total s y:ℤ) = y.1+y.2+2*s := by
    have := abs_le.mp hy.1
    have := abs_le.mp hy.2
    unfold total
    omega
  rw [abs_le]
  omega

theorem Arc.close (hx : Arc a b c d x) (hy : Arc a b c d y)
    (hl : Bounded s x) (hr : Bounded s y) (hk : 0 < k)
    (h : bin s k x = bin s k y) :
    |x.1-y.1| ≤ (k:ℤ) ∧ |x.2-y.2| ≤ (k:ℤ) := by
  have := abs_le.mp (close_bin hk hl hr h)
  rw [abs_le,abs_le]
  rcases le_total x.2 y.2 with ht | ht
  · have := hy.orientation hx ht
    omega
  · have := hx.orientation hy ht
    omega

def offset (k : ℕ) (x y : Point) :=
  ((x.1-y.1+k).toNat,(x.2-y.2+k).toNat)

theorem arc_bound {S : Finset Point} (hk : 0 < k)
    (hb : ∀ x ∈ S, Bounded s x) (ha : ∀ x ∈ S, Arc a b c d x) :
    S.card ≤ budgetArc s k := by
  have hex : ∀ r ∈ S.image (bin s k), ∃ x ∈ S, bin s k x = r :=
    fun _ hr => mem_image.mp hr
  choose! rep hr he using hex
  let pick := fun x => rep (bin s k x)
  have hmem (x) (hx : x ∈ S) : pick x ∈ S := hr _ (mem_image_of_mem _ hx)
  have hbin (x) (hx : x ∈ S) : bin s k x = bin s k (pick x) :=
    (he _ (mem_image_of_mem _ hx)).symm
  have hclose (x) (hx : x ∈ S) :
      |x.1-(pick x).1| ≤ (k:ℤ) ∧ |x.2-(pick x).2| ≤ (k:ℤ) :=
    (ha _ hx).close (ha _ (hmem x hx)) (hb _ hx) (hb _ (hmem x hx)) hk (hbin _ hx)
  let T := S.filter (fun x => x = pick x)
  have ht : T.card ≤ 4*s/k+1 := by
    rw [← card_range (4*s/k+1)]
    apply card_le_card_of_injOn (bin s k)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (bin_le (hb _ (mem_filter.mp hx).1)))
    · intro x hx y hy hxy
      exact (mem_filter.mp hx).2.trans ((congrArg rep hxy).trans (mem_filter.mp hy).2.symm)
  have hu : (S \ T).card ≤ (2*k+1)^2 := by
    rw [sq,← card_range (2*k+1),← card_product]
    apply card_le_card_of_injOn (fun x => offset k x (pick x))
    · intro x hx
      obtain ⟨h₁,h₂⟩ := hclose _ (mem_sdiff.mp hx).1
      rw [abs_le] at h₁ h₂
      simp only [mem_coe,offset,mem_product,mem_range]
      omega
    · intro x hx y hy hxy
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      have hy := (mem_sdiff.mp hy).1
      have hn : x ≠ pick x := fun he => hx' (mem_filter.mpr ⟨hx,he⟩)
      obtain ⟨h₁,h₂⟩ := hclose _ hx
      obtain ⟨h₃,h₄⟩ := hclose _ hy
      rw [abs_le] at h₁ h₂ h₃ h₄
      simp only [offset,Prod.mk.injEq] at hxy
      exact (ha _ hx).sidon (ha _ (hmem _ hx)) (ha _ hy) (ha _ (hmem _ hy)) hn
        (by omega) (by omega)
  rw [← card_sdiff_add_card_eq_card (show T ⊆ S from filter_subset _ _),add_comm]
  exact Nat.add_le_add ht hu

end Erdos1183.Terminal.Conic
