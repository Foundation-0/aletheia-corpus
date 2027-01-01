import Erdos1183.CleanAtlas

/-!
Canonical ordinary addresses. The same decoder covers imported
history before this round, completed ordinary slots, and an
individual replica at the currently tested slot.
-/
namespace Erdos1183.Near.Schedule.Full
open Finset Law
open scoped Classical
noncomputable section

variable {ι α τ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {g d e : Slot} {n : ℕ} {f : ∀ u l, κ u l → ι}
  {a : Fin n} {k : κ d.1 d.2} {k' : κ e.1 e.2}

def entry (f : ∀ u l, κ u l → ι) (U : Finset Slot) (g : Slot) (a : Fin n)
    (d : Slot) (k : κ d.1 d.2) : Full ι κ U g n :=
  if hd : d ∈ U then
    if he : d = g then .inr (.inr ⟨a,he ▸ k⟩) else .inr (.inl ⟨⟨d,hd⟩,k⟩)
  else .inl (f d.1 d.2 k)

theorem outside (hd : d ∉ U) :
    entry f U g a d k = .inl (f d.1 d.2 k) := dite_eq_right hd

theorem newer (hd : d ∈ U) (i : ι) : entry f U g a d k ≠ .inl i := by
  unfold entry
  rw [dite_eq_left hd]
  split <;> simp

theorem one (hd : d ∈ U) : Function.Injective (entry f U g a d) := by
  intro k k' h
  by_cases he : d = g
  · subst d
    simpa [entry,hd] using h
  simpa [entry,hd,he] using h

theorem same (hd : d ∈ U) (he : e ∈ U) (h : entry f U g a d k = entry f U g a e k') :
    d = e := by
  by_cases h₁ : d = g
  · subst d
    by_cases h₂ : e = g
    · exact h₂.symm
    simp [entry,hd,he,h₂] at h
  by_cases h₂ : e = g
  · subst e
    simp [entry,hd,he,h₁] at h
  simp [entry,hd,he,h₁,h₂] at h
  exact h.1

theorem sampled (hd : d ∈ U) (x : Full ι κ U g n → Bool) (c : α) :
    x (entry f U g a d k) =
      unwrap (record g (c,stored x) (copies x a)).2 d.1 d.2 k := by
  by_cases he : d = g
  · subst d
    rw [recorded hd]
    simp [entry,hd]
    rfl
  rw [preserved (Ne.symm he)]
  simp [entry,hd,he,unwrap]
  rfl

theorem rate (hd : d ∈ U) (m : Machine α τ κ U) (p : Bank ι) :
    m.whole p g n (entry f U g a d k) = m.rate d := by
  rw [entry,dite_eq_left hd]
  split
  · next he => subst d; rfl
  rfl

end
end Erdos1183.Near.Schedule.Full
