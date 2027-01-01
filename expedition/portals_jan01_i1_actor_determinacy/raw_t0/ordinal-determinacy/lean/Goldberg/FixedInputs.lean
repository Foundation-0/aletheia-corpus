import Goldberg.GlossTruth

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}

theorem Passage.real_back (ps : Passage M N f) (w : omegaZ ∈ M)
    (a : x ∈ M) (h : f x ⊆ omegaZ) : x ⊆ omegaZ ∧ f x = x := by
  have t : x ⊆ omegaZ := by
    have v : Expressible (fun _ (u : Fin 2 → Z) => u 0 ⊆ u 1) := by firstOrder
    have l : f x ⊆ f omegaZ := by rw [ps.omega w]; exact h
    exact (ps.transfer (d' := ![x,omegaZ]) v
      (by intro i; fin_cases i; exact a; exact w)).mpr l
  exact ⟨t,ps.real w a t⟩

theorem Passage.hit_omega (ps : Passage M N f) (a : x ∈ M) (h : f x = omegaZ) :
    omegaZ ∈ M := by
  have e : Seed.Omega x := (ps.transfer (d' := fun _ : Fin 1 => x)
    (Seed.omega_code 0) (fun _ => a)).mpr (Seed.omega_iff.mpr h)
  exact Seed.omega_iff.mp e ▸ a

theorem Passage.reflect_real (ps : Passage M N f) (w : omegaZ ∈ M) (t : x ⊆ omegaZ)
    (h : ∃ y ∈ M, f y = x) : x ∈ M ∧ f x = x := by
  obtain ⟨_,a,rfl⟩ := h
  have k := (ps.real_back w a t).2
  rw [k]
  exact ⟨a,k⟩

theorem Passage.reflect_name [Fintype α] (ps : Passage M N f)
    {ψ : Form (Option α)} (v : InModel M d') (i : x ∈ M)
    (h : NamesOne N ψ (f ∘ d') (f x)) : NamesOne M ψ d' x := by
  refine ⟨v,i,?_⟩
  intro y j
  rw [ps.truth ψ (Limit.in_bind j v),←bind_apply,h.2.2 _ (ps.elem.maps j)]
  exact ⟨ps.inject j i,congrArg f⟩

structure Includes (dd : Dictionary) (z I H B : Z) : Prop where
  seed : dd.base ∈ I
  high : dd.top ∈ I
  domain : dd.extent ∈ I
  history : dd.list ∈ I
  input : z ∈ H
  numbers : omegaZ ∈ H
  params : ∀ x ∈ I, dd.parameter x ∈ H
  reach : ∀ r ∈ H, r ∈ B → ∃ x ∈ I, dd.parameter x = r

end
end VerificationMaster.Goldberg
