/- Reading edition
Defines the set of number fields with given degree and discriminant, shows it lies inside
the unramified-outside set, and covers bounded-discriminant fields by finitely many such
fibers.
-/

import P.ExplicitBounds.D.DiscriminantStatementDefinitions
import Mathlib.Data.Set.Card.Arithmetic

section

noncomputable section
namespace ArithBounds.FieldCounting.DiscriminantTools.DiscriminantFibers
open CountingFields2 NumberField Module

def fieldsOfDegreeDisc (d D : ℕ) : Set EmbeddedNumberField := {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D}

def fieldsOfDegreeUnramifiedOutside (d m : ℕ) : Set EmbeddedNumberField :=
  {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}

theorem disc_fiber_subset_unramified_outside (d D : ℕ) : fieldsOfDegreeDisc d D ⊆ fieldsOfDegreeUnramifiedOutside d D := by
  rintro K ⟨hd, hD⟩
  exact ⟨hd, fun p _ hp => hD ▸ Int.natCast_dvd.1 hp⟩

theorem bounded_discr_subfields_subset_iunion (d : ℕ) (X : ℝ) :
    {K : EmbeddedNumberField | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} ⊆ ⋃ D ∈ Finset.Icc 1 ⌊X⌋₊,
        fieldsOfDegreeDisc d D := by
  rintro K ⟨hd, hX⟩
  have h0 : (discr K.1).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero K.1)
  have hcast : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [Set.mem_iUnion, Finset.mem_Icc]
  exact ⟨_, ⟨Nat.one_le_iff_ne_zero.2 h0, Nat.le_floor (hcast ▸ hX)⟩, hd, rfl⟩

end ArithBounds.FieldCounting.DiscriminantTools.DiscriminantFibers
