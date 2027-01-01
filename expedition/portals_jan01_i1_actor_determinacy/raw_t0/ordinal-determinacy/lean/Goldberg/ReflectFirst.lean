import Goldberg.ChronicleOld

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

def Succeeds (D : Z) (φ : Form (Fin 2)) (X z : Z) :=
  ∃ T ∈ D, T.IsOrdinal ∧ entryAt φ X z (strata X T)

theorem Succeeds.start (u : Succeeds D φ X z) (m : ModelsZF D)
    (a : X ∈ D) (b : z ∈ X) :
    ∃ T ∈ D, ∃ M ∈ D, ∃ H, Origin φ M X z T (insert T T) H := by
  obtain ⟨T,t,o,e⟩ := u
  induction T using ZFSet.mem_wf.induction with
  | h T ih =>
    by_cases p : ∃ i ∈ T, entryAt φ X z (strata X i)
    · obtain ⟨i,g,y⟩ := p
      exact ih _ g (m.trans _ t g) (o.mem g) y
    exact ⟨_,t,origin_old m a b t o e (fun _ l r => p ⟨_,l,r⟩)⟩

theorem reflects_first (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K)
    (b : z ∈ Cantor D) :
    Succeeds D φ (Cantor D) z ↔ ∃ T ∈ K, entryAt φ (Cantor D) z (strata (Cantor D) T) ∧
      ∀ i ∈ T, ¬entryAt φ (Cantor D) z (strata (Cantor D) i) := by
  constructor
  · intro u
    obtain ⟨T,_,M,a,H,o⟩ := u.start m (m.power _ m.omega_mem) b
    exact ⟨_,o.below m dc ad a t,o.first⟩
  rintro ⟨T,i,j,_⟩
  exact ⟨_,m.trans _ t.1 i,t.2.1.mem i,j⟩
end
end VerificationMaster.Goldberg
