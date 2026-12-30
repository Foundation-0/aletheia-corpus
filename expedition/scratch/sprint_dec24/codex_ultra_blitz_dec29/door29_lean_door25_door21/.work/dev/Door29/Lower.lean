import Door29.Polarization
import Door29.ZornRank
import Door29.FieldBounds

/-!
# Door 25 field bounds

The extension K supplies square roots. It may be the same field as the
base R for the split argument. The compact bounds additionally use the
order on R to rule out nonzero isotropic base-field directions.
-/

namespace Door25.Lower
open Lean.Grind
open Door25.Pencil (Embedding HasScheme)

variable {R K : Type} [Field R] [Field K] [IsCharP R 0] [IsCharP K 0]

theorem zorn_bounds (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    HasScheme R zorn 8 21 ∧ ∀ r, HasScheme R zorn 8 r → 17 ≤ r := by
  refine ⟨Pencil.zorn_upper, ?_⟩
  rintro r ⟨_, _, _, h⟩
  exact zorn_base e sq h

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

theorem door25_bounds (e : Embedding R K) (sq : ∀ a : K, ∃ b, b*b = a) :
    (HasScheme R zorn 8 21 ∧ ∀ r, HasScheme R zorn 8 r → 17 ≤ r) ∧
    (HasScheme R fano 7 20 ∧ ∀ r, HasScheme R fano 7 r → 15 ≤ r) ∧
    (HasScheme R compact 8 24 ∧ ∀ r, HasScheme R compact 8 r → 18 ≤ r) :=
  ⟨zorn_bounds e sq, Pencil.fano_bounds e sq, Pencil.compact_bounds e sq⟩

end Door25.Lower
