import Goldberg.CommonBound

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

theorem common_bound_relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) :
    ∃ K, Theta D K ∧ ∃ L ∈ K, L.IsOrdinal ∧
      (∀ x, x ∈ L ↔ ∃ (φ : Form (Fin 2)), ∃ z ∈ Cantor D, ∃ T ∈ D, T.IsOrdinal ∧
        Earliest φ (Cantor D) z T ∧ (x ∈ T ∨ x = T)) ∧
      ∀ (φ : Form (Fin 2)), ∀ z ∈ Cantor D, Succeeds D φ (Cantor D) z ↔
        ∃ T ∈ L, Earliest φ (Cantor D) z T := by
  have m := lr.1.1
  have dc := Sample.dependent w lr
  obtain ⟨K,t,_⟩ := theta_exists m
  obtain ⟨L,j,o,q⟩ := common_bound m dc ad t
  refine ⟨_,t,_,j,o,q,?_⟩
  intro ψ z b
  constructor
  · intro h
    obtain ⟨T,i,e⟩ := (reflects_first m dc ad t b).mp h
    exact ⟨_,(q T).mpr ⟨ψ,_,b,_,m.trans _ t.1 i,t.2.1.mem i,e,.inr rfl⟩,e⟩
  rintro ⟨T,i,e⟩
  exact ⟨_,m.trans _ (m.trans _ t.1 j) i,o.mem i,e.1⟩
end
end VerificationMaster.Goldberg
