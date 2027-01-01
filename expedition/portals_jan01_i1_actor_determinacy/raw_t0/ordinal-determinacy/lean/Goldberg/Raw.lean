import Goldberg.Segment

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {M N O : Z}

def Raw (C B T : Z) :=
  (∀ z ∈ T, z ∈ prod C (prod C B)) ∧
  ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ B,
    (∀ n ∈ omegaZ, ∃ a ∈ C, ∃ b ∈ C, ∃ u ∈ B,
      SuslinSelect.At T a b u ∧ (∀ i ∈ n, i ∈ x ↔ i ∈ a) ∧ Agree n y t b u) →
      SuslinSelect.At T x y t

def Dual (C B I P S T : Z) :=
  IsFunc C I P ∧ (∀ i ∈ I, ∃ x ∈ C, ev P x = i) ∧
  Raw C B S ∧ Raw C B T ∧ ∀ x ∈ C, ∀ y ∈ C,
    (ev P x ∈ ev P y ↔ ∃ t ∈ B, SuslinSelect.At S x y t) ∧
    (ev P x ∉ ev P y ↔ ∃ t ∈ B, SuslinSelect.At T x y t)

def SupportAt (D I K : Z) :=
  K.IsOrdinal ∧ ∃ B ∈ D, (∀ t ∈ D, t ∈ B ↔ IsFunc omegaZ K t) ∧
  ∃ P ∈ D, ∃ S ∈ D, ∃ T ∈ D, Dual (Cantor D) B I P S T

theorem dual_pred (m : ModelsZF D) (b : B ∈ D) (f : F ∈ D) :
    Pred₂ D fun i z => Dual (Cantor D) B (ev F i) (left z) (left (right z)) (right (right z)) := by
  have o := m.omega_mem
  have a := cantor_mem m
  have j := m.product a (m.product a b)
  have t := m.empty
  unfold Dual Raw SuslinSelect.At Agree left right
  uniform

theorem support_pred (m : ModelsZF D) (f : F ∈ D) :
    Pred₂ D fun i K => SupportAt D (ev F i) K := by
  have o := m.omega_mem
  have a := cantor_mem m
  unfold SupportAt Dual Raw SuslinSelect.At Agree
  zf

end
end VerificationMaster.Goldberg
