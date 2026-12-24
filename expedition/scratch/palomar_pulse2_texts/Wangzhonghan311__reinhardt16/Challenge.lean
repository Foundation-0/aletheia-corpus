module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

public section

/-!
# Maximum perimeter of an equilateral convex 16-gon of diameter at most one

The complex plane has its ordinary Euclidean metric. A polygon is a cyclic list
of sixteen distinct vertices. All directed edges support the list on the same
weak side, so either orientation is allowed and consecutive edges can be
collinear. The diameter is that of the filled convex hull.

The polynomial selects the angle of Bingane and Audet's candidate. The explicit
list B attains the bound. Every maximizer is the same list up to translation,
rotation, cyclic shift and optional reversal. The second theorem encloses the
maximum by exact rational inequalities.
-/

namespace A16
open Real Finset
open scoped Fin.CommRing ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

set_option warn.sorry false

/-- The root is unique in the stated open interval. The candidate is strictly
convex with diameter one and perimeter 16s. Among the competitors just described,
equality holds precisely for the displayed copies of the candidate. -/
theorem reinhardt_explicit :
    let root := fun c : ℝ => c ∈ Set.Ioo (0.9808:ℝ) 0.9809 ∧
      4096*c^12 - 2048*c^11 - 12288*c^10 + 6656*c^9 + 12800*c^8 - 7680*c^7
      - 4992*c^6 + 3680*c^5 + 192*c^4 - 592*c^3 + 192*c^2 - 14*c - 1 = 0
    (∃! c, root c) ∧ ∀ c, root c →
    let t := arccos c
    let s := √(2-2*c)
    let V := fun j : ℕ => (sin (j*t):ℂ)+(cos (j*t):ℂ)*Complex.I
    let J := fun z : ℂ => -conj z
    let w := V 1 - V 3 + V 4 - V 5
    let B : Fin 16 → ℂ :=
      ![0, J (V 1-V 2), J (V 1-V 3), J w, w+V 7, w+V 6, w+V 5, V 1,
        V 0, J (V 1), J (w+V 5), J (w+V 6), J (w+V 7), w, V 1-V 3, V 1-V 2]
    let D := fun P : Fin 16 → ℂ => Metric.diam (convexHull ℝ (Set.range P))
    let L := fun P : Fin 16 → ℂ => ∑ i, ‖P (i+1)-P i‖
    let area := fun (P : Fin 16 → ℂ) (i j : Fin 16) =>
      (P (i+1)-P i).re * (P j-P i).im - (P (i+1)-P i).im * (P j-P i).re
    Function.Injective B ∧ (∀ i, ‖B (i+1)-B i‖ = s) ∧
    (∀ i j, j ≠ i → j ≠ i+1 → 0 < area B i j) ∧
    D B = 1 ∧ L B = 16*s ∧
    ∀ P : Fin 16 → ℂ, Function.Injective P →
      (∃ d : ℝ, ∀ i, ‖P (i+1)-P i‖ = d) →
      ((∀ i j, 0 ≤ area P i j) ∨ (∀ i j, area P i j ≤ 0)) →
      D P ≤ 1 →
      L P ≤ 16*s ∧ (L P = 16*s ↔
        ∃ (k : Fin 16) (v : ℝ) (z : ℂ),
          (∀ i, P (k+i) = z+Complex.exp ((v:ℂ)*Complex.I)*B i) ∨
          (∀ i, P (k-i) = z+Complex.exp ((v:ℂ)*Complex.I)*B i)) := by
  sorry

/-- The exact perimeter lies between consecutive rationals with denominator 10^90. -/
theorem reinhardt_perimeter_bounds :
    let root := fun c : ℝ => c ∈ Set.Ioo (0.9808:ℝ) 0.9809 ∧
      4096*c^12 - 2048*c^11 - 12288*c^10 + 6656*c^9 + 12800*c^8 - 7680*c^7
      - 4992*c^6 + 3680*c^5 + 192*c^4 - 592*c^3 + 192*c^2 - 14*c - 1 = 0
    ∀ c, root c →
    let s := √(2-2*c)
    3.135287888088616366393736828122257700373794430424413848424528355330621292721269389513997858 < 16 * s ∧
    16 * s < 3.135287888088616366393736828122257700373794430424413848424528355330621292721269389513997859 := by
  sorry

end
end A16
