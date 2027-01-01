import Erdos1183.TreeDistant
import Erdos1183.TreeHorizontal

/-! Attach the row alternatives to the physical supports seen by
the word estimates. Each site comes from an actual incoming ideal. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ}
    {S : Finset ℕ} {Q h b u k e a t x y j d c l n r g : ℕ}
    {v w : RunRow}

def physical (z a e t : ℕ) : RunRow := ⟨z+a,e,t⟩

theorem physical_mem {z : ℕ} : x ∈ (physical z a e t).sites j ↔
    ∃ y ∈ row a e t, z+y+j=x := by
  rw [RunRow.mem_sites]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨_,mem_row.mpr ⟨i,hi,rfl⟩,?_⟩
    dsimp [physical];omega
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_row.mp hy
    refine ⟨i,hi,?_⟩
    dsimp [physical];omega

theorem physical_pair {z : ℕ} :
    ((physical z a e t).sites j ∩ (physical z c d l).sites j).card ≤
      (row a e t ∩ row c d l).card := by
  have hh : ((physical z a e t).sites j ∩ (physical z c d l).sites j) ⊆
      (row a e t ∩ row c d l).image fun y => z+y+j := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := physical_mem.mp h₁
    obtain ⟨x,hx,he⟩ := physical_mem.mp h₂
    have he : x=y := by omega
    exact mem_image.mpr ⟨_,mem_inter.mpr ⟨hy,he ▸ hx⟩,rfl⟩
  exact (card_le_card hh).trans card_image_le

def Named (P : Node α) (wt : α → ℕ) (Q h b u k : ℕ) (v : RunRow) :=
  u ≤ v.gaps ∧ v.gaps ≤ k ∧
    ∃ a, v.base = P.base+a ∧ Line (P.carrywt wt) Q h b u (P.length wt) v.step a v.gaps

theorem named (hh : Line (P.carrywt wt) Q h b u (P.length wt) e a t)
    (hl : u ≤ t) (hu : t ≤ k) :
    Named P wt Q h b u k (physical P.base a e t) := ⟨hl,hu,a,rfl,hh⟩

theorem Named.step (hh : Named P wt Q h b u k v) : P.length wt < v.step := by
  obtain ⟨_,_,_,_,hl⟩ := hh
  exact hl.1

theorem Named.size (hh : Named P wt Q h b u k v) (j : ℕ) :
    (v.sites j).card = v.gaps+1 := row_card ((Nat.zero_le _).trans_lt hh.step)

theorem Named.access (hh : Named P wt Q h b u k v)
    (hx : x ∈ v.sites j) :
    ∃ y, Access (P.carrywt wt) Q h b u v.step y ∧ P.base+y+j=x := by
  obtain ⟨_,_,a,he,hl⟩ := hh
  have ht : v = physical P.base a v.step v.gaps := by
    cases v
    simpa only [physical,RunRow.mk.injEq,and_true] using he
  rw [ht] at hx
  obtain ⟨y,hy,hx⟩ := physical_mem.mp hx
  exact ⟨_,hl.2 _ hy,hx⟩

section
variable [Fintype α]

theorem Access.shift (hh : Access (P.carrywt wt) Q h b u e y) :
    y ∈ P.shifts wt := by
  obtain ⟨d,_,Z,_,hy⟩ := hh
  obtain ⟨I,hi,rfl⟩ := mem_image.mp (points_sub _ _ _ _ hy)
  exact Node.carry_mem I (mem_ideals.mp hi)

theorem Named.support (hh : Named P wt Q h b u k v)
    (hj : j ∈ P.levels wt) : v.sites j ⊆ P.places wt := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hh.access hx
  exact Node.place hy.shift hj

theorem Named.allStarts (hh : Named P wt Q h b u k v) (hs : P.places wt ⊆ S) :
    AllStarts S wt P.active v :=
  fun _ hi => (hh.support (mem_image_of_mem _ hi)).trans hs

theorem Named.success (hh : Named P wt Q h b u k v) (hs : P.places wt ⊆ S) :
    P.levels wt ⊆ Terminal.success S (weight wt P.active) [v] := by
  intro j hj
  refine mem_success.mpr ⟨Nat.lt_succ_iff.mp (Node.level_lt hj),?_⟩
  intro w hw
  have he : w=v := by simpa using hw
  exact he.symm ▸ (hh.support hj).trans hs


end

structure Coupled (P : Node α) (wt : α → ℕ) (Q h b u k : ℕ) (v w : RunRow) : Prop where
  first : Named P wt Q h b u k v
  second : Named P wt Q h b u k w
  small : ∀ j, 2*(v.sites j ∩ w.sites j).card ≤ k+2
  linked : ∃ a c, v.base = P.base+a ∧ w.base = P.base+c ∧
    Full (P.carrywt wt) Q h b u (P.length wt) k v.step a v.gaps ∧
    Full (P.carrywt wt) Q h b u (P.length wt) k w.step c w.gaps

theorem Report.actual
    (hh : Report (P.carrywt wt) Q h b (P.length wt) k r g) :
    (∃ v, Named P wt Q h b (k-cubeLoss r g) k v ∧ k ≤ v.gaps+3) ∨
    ∃ v w, Coupled P wt Q h b (k-cubeLoss r g) k v w := by
  rcases hh.final with ⟨e,a,hl⟩ | ⟨e,a,t,d,c,l,h₁,h₂,hm⟩
  · have hh : 3 ≤ cubeLoss r g := by unfold cubeLoss slack;omega
    exact .inl ⟨_,named hl (by omega) (by omega),by dsimp [physical];omega⟩
  · refine .inr ⟨_,_,named h₁.line h₁.size h₁.cap,named h₂.line h₂.size h₂.cap,
      ?_,a,c,rfl,rfl,h₁,h₂⟩
    exact fun _ => (Nat.mul_le_mul_left _ physical_pair).trans hm

end Erdos1183.Tree.Incoming


