import Erdos1183.CleanPinsFull

/-! Lifting sets of physical addresses to occurrence-specific columns. -/
namespace Erdos1183.Near.Schedule.Full
open Finset Law
open scoped Classical
noncomputable section

variable {ι α τ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {g d e : Slot} {n : ℕ} {f : ∀ u l, κ u l → ι}
  {a b : Fin n} {k : κ d.1 d.2} {k' : κ e.1 e.2}

theorem origin_of_eq (he : entry f U g a d k = entry f U g b e k') :
    (d ∈ U ∧ e ∈ U ∧ d = e) ∨
    (d ∉ U ∧ e ∉ U ∧ f d.1 d.2 k = f e.1 e.2 k') := by
  by_cases hd : d ∈ U
  · by_cases he' : e ∈ U
    · left; refine ⟨hd,he',?_⟩
      by_cases h₁ : d = g
      · by_contra h₂
        have hn : e ≠ g := h₁ ▸ Ne.symm h₂
        subst d
        simp [entry,hd,he',hn] at he
      by_cases h₂ : e = g
      · subst e
        simp [entry,hd,he',h₁] at he
      simp [entry,hd,he',h₁,h₂] at he
      exact he.1
    rw [outside he'] at he
    exact False.elim (newer hd _ he)
  rw [outside hd] at he
  by_cases he' : e ∈ U
  · exact False.elim (newer he' _ he.symm)
  rw [outside he'] at he
  exact Or.inr ⟨hd,he',Sum.inl.inj he⟩

theorem copy_distinct {i : κ g.1 g.2} (hg : g ∈ U) (hab : a ≠ b) :
    entry f U g a g i ≠ entry f U g b e k' := by
  intro he
  rcases origin_of_eq he with ⟨_,_,rfl⟩|⟨h,_⟩
  · simp [entry,hg,hab] at he
  exact h hg

variable [DecidableEq ι] [∀ u l, Fintype (κ u l)]

def seedSet (U : Finset Slot) (g : Slot) (n : ℕ) (s : Finset ι) :
    Finset (Full ι κ U g n) := s.image Sum.inl

theorem seed_mem {s : Finset ι} {i : ι} :
    Sum.inl i ∈ seedSet (κ := κ) U g n s ↔ i ∈ s :=
  by simp [seedSet]

theorem seed_pass (s : Finset ι) (x : Full ι κ U g n → Bool) :
    x ∈ passes (seedSet U g n s) ↔ seed x ∈ passes s := by
  constructor
  · exact fun h i hi => h _ (seed_mem.mpr hi)
  intro h i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact h _ hv

theorem newer_set (hd : d ∈ U) (s : Finset ι) :
    entry f U g a d k ∉ seedSet U g n s := by
  intro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  exact newer hd _ he.symm

end
end Erdos1183.Near.Schedule.Full
