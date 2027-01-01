import Goldberg.RealBook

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

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

theorem stitch_digits (D x y : Z) : stitch D x y =
    omegaZ.sep (fun k => ∃ i ∈ omegaZ, ∃ j ∈ omegaZ, num D i j = k ∧
      j ∈ (if i = natZ 0 then natZ 0 else if i = natZ 1 then x else y)) := by
  rw [stitch,link,left_pair,right_pair,CodesAD.triple,joinReal]
  ext k
  rw [mem_sep,mem_sep]
  apply and_congr_right
  intro _
  apply exists_congr
  intro i
  apply and_congr_right
  intro j
  rw [ev_graph j]

theorem ht_stitch [Fintype α] (m : ModelsZF D) (dc : DC D)
    {f g : (α → Z) → Z} (a : Tm (hereditary D) f) (b : Tm (hereditary D) g) :
    Tm (hereditary D) (fun v => stitch D (f v) (g v)) := by
  have t : (hereditary D).IsTransitive := objects_trans m m.omega_mem
  have w := omega_object m
  have e := hc_table m dc
  have z := ht_index m 0
  have y := ht_index m 1
  have a' := ((a.lift some).lift some).lift some
  have b' := ((b.lift some).lift some).lift some
  simp_rw [stitch_digits]
  unfold num
  repeat' first | apply Tm.const e | apply ht_sep m dc | apply ht_ex t | apply ht_ev m dc | apply ht_pair m dc | modelStep

theorem ht_closed [Fintype α] (m : ModelsZF D) (dc : DC D) (i : α) :
    Boundary.Rel (hereditary D) (fun v => NameClosed D (v i)) := by
  have t : (hereditary D).IsTransitive := objects_trans m m.omega_mem
  have w := omega_object m
  change Boundary.Rel _ (fun v => (∀ x ∈ omegaZ, x ∈ v i) ∧
    ∀ x ∈ v i, ∀ y ∈ v i, stitch D x y ∈ v i)
  repeat' first | apply ht_stitch m dc | apply ht_all t | modelStep
end
end VerificationMaster.Goldberg
