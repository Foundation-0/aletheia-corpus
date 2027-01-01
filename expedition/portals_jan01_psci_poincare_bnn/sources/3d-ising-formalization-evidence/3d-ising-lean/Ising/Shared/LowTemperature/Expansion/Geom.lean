import Ising.Shared.LowTemperature.Expansion.Quad
import Ising.Shared.LowTemperature.Expansion.GeomSlice

/-!
# The low-temperature obstruction: boundary geometry (`LT-PLANAR-GEOMETRY`, `LT-ALL-SET-GEOMETRY`)

* Directional boundaries have even cardinality, so `A(S)` and `B(S)` are exact halves.
* Planar isoperimetry: for nonempty finite `T ⊆ ℤ²`, `b(T) ≥ 2` and `|T| ≤ d(b(T))`, with equality
  exactly for filled balanced rectangles.
* All sets: for nonempty finite `S ⊆ ℤ³` (no connectedness assumed), `A(S) ≤ |S| ≤ d(B(S))`, and
  `A(S) = d(B(S))` exactly for a filled balanced rectangle in one plane `x = x₀`.

The proofs are in `LowTGeomCore` (exit sets, the cut identity `|∂_e T| = 2 |X_e(T)|`, planar
isoperimetry via projections) and `LowTGeomSlice` (slices at fixed `x`).
-/

namespace Ising3D

/-- Each directional boundary has even cardinality. -/
theorem lowT_bdry_card_even (i : Fin 3) (S : Finset Site) : Even (lowT_bdry i S).card := by
  rw [lowTG_bdry_card]
  exact even_two_mul _

/-- `A(∅) = B(∅) = 0`, and `A(S) ≥ 1`, `B(S) ≥ 2` for nonempty `S`. -/
theorem lowT_A_B_bounds (S : Finset Site) :
    (S = ∅ → lowT_A S = 0 ∧ lowT_B S = 0) ∧ (S.Nonempty → 1 ≤ lowT_A S ∧ 2 ≤ lowT_B S) :=
  lowTG_A_B_bounds S

/-- **Planar isoperimetry.** For nonempty finite `T ⊆ ℤ²`: `b(T) ≥ 2` and `|T| ≤ d(b(T))`. -/
theorem lowT_planar_iso (T : Finset (ℤ × ℤ)) (hT : T.Nonempty) :
    2 ≤ lowT_pB T ∧ T.card ≤ lowT_d (lowT_pB T) :=
  lowTG_planar_iso T hT

/-- **Planar equality.** For nonempty `T`, `|T| = d(b(T))` iff `T` is a filled rectangle whose side
lengths are `⌊b(T)/2⌋` and `⌈b(T)/2⌉` in either order. -/
theorem lowT_planar_eq_iff (T : Finset (ℤ × ℤ)) (hT : T.Nonempty) :
    T.card = lowT_d (lowT_pB T) ↔
      ∃ (y₀ z₀ : ℤ) (a b : ℕ), lowT_Balanced (lowT_pB T) a b ∧ T = lowT_rect y₀ z₀ a b :=
  lowTG_planar_eq_iff T hT

/-- **All-set bounds.** For every nonempty finite `S ⊆ ℤ³`: `A(S) ≤ |S| ≤ d(B(S))`. -/
theorem lowT_allSet_bounds (S : Finset Site) (hS : S.Nonempty) :
    lowT_A S ≤ S.card ∧ S.card ≤ lowT_d (lowT_B S) := by
  -- nonemptiness is not needed: the bounds also hold for `S = ∅`
  have _ := hS
  exact lowTG_allSet_bounds S

/-- **All-set equality.** For nonempty `S`, `A(S) = d(B(S))` iff `S` is a filled rectangle in one
plane `x = x₀` with side lengths `⌊B(S)/2⌋` and `⌈B(S)/2⌉` (along `y, z`, in either order). -/
theorem lowT_allSet_eq_iff (S : Finset Site) (hS : S.Nonempty) :
    lowT_A S = lowT_d (lowT_B S) ↔
      ∃ (x₀ y₀ z₀ : ℤ) (a b : ℕ), lowT_Balanced (lowT_B S) a b ∧ S = lowT_prect x₀ y₀ z₀ a b :=
  lowTG_allSet_eq_iff S hS

end Ising3D
