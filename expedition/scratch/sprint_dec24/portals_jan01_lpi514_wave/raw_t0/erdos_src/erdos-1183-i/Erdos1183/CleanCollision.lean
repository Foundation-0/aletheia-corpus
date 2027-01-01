import Erdos1183.CleanPalette
import Erdos1183.CleanJustify

/-!
Check every pair of occurrences by deterministic key refinement.
The earlier row contributes a finite inventory of names for each
later band. All selected-site freeness follows from this inventory.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι τ M F : Type*} {κ : ℕ → ℕ → Type*}
  {a : Board s ι κ} {P : Palette τ M F} {r : Symbols s M F}
  {T : List τ → τ → Finset ι} {h : List τ}

structure Reflects (a : Board s ι κ) (r : Symbols s M F) (P : Palette τ M F)
    (k : τ) (X : Finset ι) : Prop where
  copy : a.CurrentFree X
  sign : ∀ j, a.sign j ∈ X → r.main j ∈ P.signs k a.i
  trial : ∀ u l, a.i ≤ u → a.listed u l →
    ∀ j, a.tag u l j ∈ X → r.main j ∈ P.signs k a.i
  opening : ∀ u, a.i ≤ u → u ≤ a.t → ∀ j m,
    m ∈ a.zbits u j → m ∈ X → r.main j ∈ P.signs k a.i
  label : ∀ u l, a.i ≤ u → a.listed u l → group a.i ≤ l → l ≤ a.h →
    ∀ j, a.tag u l j ∈ X → r.fast l j ∈ P.labels k a.i l

variable [DecidableEq M] [DecidableEq F] [DecidableEq ι]

theorem Palette.compatible (one : ∀ j k, a.sign j = a.sign k → r.main j = r.main k)
    (pair : ∀ l k, Occurs h l k → Reflects a r P k (T l k)) :
    a.Compatible (priorScope T h) (P.hits a.i h r) := by
  have main (j : Fin s) (hj : j ∉ (P.hits a.i h r).main)
      (k : τ) (hk : k ∈ h) (he : r.main j ∈ P.signs k a.i) : False :=
    hj (mem_filter.mpr ⟨mem_univ _,named (S := fun z => P.signs z a.i) ⟨k,hk,he⟩⟩)
  constructor
  · intro k hk
    obtain ⟨l,j,hj,hi⟩ := prior_occurs hk
    exact (pair l j hj).copy _ hi
  · intro hf
    have inj : Function.Injective r.main := not_not.mp hf.1
    refine ⟨fun j k he => inj (one j k he),hf.2,?_,?_,?_⟩
    · intro j hj he
      obtain ⟨l,k,hk,hi⟩ := prior_occurs he
      exact main _ hj _ hk.member ((pair l k hk).sign _ hi)
    · intro b u hu hl j hj he
      obtain ⟨l,k,hk,hi⟩ := prior_occurs he
      exact main _ hj _ hk.member ((pair l k hk).trial _ _ hu hl _ hi)
    · intro u hu ht j hj
      apply disjoint_left.mpr
      intro m hm hi
      obtain ⟨l,k,hk,he⟩ := prior_occurs hm
      exact main _ hj _ hk.member ((pair l k hk).opening _ hu ht _ m hi he)
  · intro b hb hc u hu hl j hj he
    obtain ⟨l,k,hk,hi⟩ := prior_occurs he
    have hh := (pair l k hk).label _ _ hu hl hb hc _ hi
    exact hj (mem_filter.mpr ⟨mem_univ _,
      named (S := fun z => P.labels z a.i b) ⟨k,hk.member,hh⟩⟩)

end
end Erdos1183.Near.Schedule
