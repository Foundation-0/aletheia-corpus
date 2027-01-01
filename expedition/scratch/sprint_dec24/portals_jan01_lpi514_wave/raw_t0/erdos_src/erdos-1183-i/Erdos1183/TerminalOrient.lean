import Erdos1183.TerminalMonotone
import Erdos1183.TerminalVisible
import Erdos1183.TerminalPeaksLift
import Erdos1183.TerminalPrefix

/-! Sort by cardinality, and retain monotonicity of incidence on a
constant-width distinguished subset. The other items need no
subsequence extraction. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {I J V : Finset α} {E G : Finset (Finset α)} {w : ℕ}

structure IdealKey (α : Type*) where
  idx : Finset α → ℕ
  injective : Function.Injective idx
  order : ∀ {I J}, idx I ≤ idx J → I.card ≤ J.card

omit [PartialOrder α] in
theorem ideal_key (α : Type*) [DecidableEq α] [Fintype α] : Nonempty (IdealKey α) := by
  let N := Fintype.card (Finset α)
  let f := Fintype.equivFin (Finset α)
  let idx := fun I => I.card*N+(f I).val
  have horder : ∀ {I J : Finset α}, idx I ≤ idx J → I.card ≤ J.card := by
    intro I J h
    by_contra! hl
    have hle := Nat.mul_le_mul_right N hl
    rw [Nat.succ_mul] at hle
    have hn : (f J).val < N := (f J).isLt
    unfold idx at h
    omega
  refine ⟨idx,?_,horder⟩
  intro I J h
  have hc := le_antisymm (horder h.le) (horder h.ge)
  unfold idx at h
  rw [hc] at h
  exact f.injective (Fin.ext (Nat.add_left_cancel h))

def Rising (K : IdealKey α) (E : Finset (Finset α)) (x : α) : Prop :=
  ∀ I ∈ E, ∀ J ∈ E, K.idx I ≤ K.idx J → x ∈ I → x ∈ J

def Falling (K : IdealKey α) (E : Finset (Finset α)) (x : α) : Prop :=
  ∀ I ∈ E, ∀ J ∈ E, K.idx I ≤ K.idx J → x ∈ J → x ∈ I

def Oriented (K : IdealKey α) (E : Finset (Finset α)) (V : Finset α) : Prop :=
  ∀ x ∈ V, Rising K E x ∨ Falling K E x

variable {K : IdealKey α}

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem Oriented.sub (ho : Oriented K E V) (hg : G ⊆ E) : Oriented K G V :=
  fun x hx => (ho x hx).imp (fun h _ hi _ hj => h _ (hg hi) _ (hg hj))
    (fun h _ hi _ hj => h _ (hg hi) _ (hg hj))

omit [Fintype α] in
theorem oriented_extract (K : IdealKey α) (V : Finset α)
    (hw : WidthLE ↥V w) (hi : ∀ I ∈ E, IsIdeal I) :
    ∃ G ⊆ E, Oriented K G V ∧ E.card ≤ G.card^(2^w) := by
  obtain ⟨c,hc⟩ := hw.chain_cover
  let vals := fun j I => plen c (Tree.restrict V I) j
  obtain ⟨G,hg,ho,hcard⟩ := ordered_extract K.idx vals (univ : Finset (Fin w)) E
  rw [card_univ,Fintype.card_fin] at hcard
  have hres : ∀ I ∈ G, IsIdeal (Tree.restrict V I) := by
    intro I hm x y hxy hy
    exact Tree.mem_restrict.mpr (hi I (hg hm) hxy (Tree.mem_restrict.mp hy))
  refine ⟨G,hg,?_,hcard⟩
  intro x hx
  let y : ↥V := ⟨x,hx⟩
  let j := c y
  have hmem : ∀ I ∈ G, ∀ J ∈ G, vals j I ≤ vals j J → x ∈ I → x ∈ J := by
    intro I hi J hj hle hm
    have hys : y ∈ prefixOn c (Tree.restrict V I) j :=
      prefix_mem.mpr ⟨Tree.mem_restrict.mpr hm,rfl⟩
    exact Tree.mem_restrict.mp (prefix_mem.mp
      (hc.prefix_sub (hres _ hi) (hres _ hj) hle hys)).1
  rcases ho j (mem_univ _) with h | h
  · left
    intro I hi J hj hle hm
    rcases hle.eq_or_lt with he | hlt
    · exact K.injective he ▸ hm
    · exact hmem _ hi _ hj (h _ hi _ hj hlt) hm
  · right
    intro I hi J hj hle hm
    rcases hle.eq_or_lt with he | hlt
    · exact (K.injective he).symm ▸ hm
    · exact hmem _ hj _ hi (h _ hi _ hj hlt) hm

namespace Neighbourhood

variable {D : Neighbourhood} {S : Finset ℕ} {wt : α → ℕ} {a k : ℕ}

theorem Guard.visible_width (h : D.Guard S k) (hk : 0 < k)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) :
    WidthLE ↥(D.visible wt (k*k*k)) (2*(k*k*k)) := by
  intro X hx
  rw [← extend_card]
  exact h.visible_bound hk hs hx.extend (Tree.extend_sub _)

end Neighbourhood
end Erdos1183.Terminal
