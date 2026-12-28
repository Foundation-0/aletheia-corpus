import Init
open Lean.Grind

-- One coordinate attains the largest magnitude. No ordering of the
-- other three is needed. The proof applies over any ordered field.
theorem support {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R]
    (m x y z : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ux : x ≤ m) (uy : y ≤ m) (uz : z ≤ m) :
    11858 * (m*m + x*x + y*y + z*z) ≤ (109*m + 45*(x+y+z))^2 := by
  have a := OrderedRing.sq_nonneg (a := m-x-y-z)
  have b := OrderedRing.mul_nonneg hx (OrderedAdd.sub_nonneg_iff.mpr ux)
  have c := OrderedRing.mul_nonneg hy (OrderedAdd.sub_nonneg_iff.mpr uy)
  have d := OrderedRing.mul_nonneg hz (OrderedAdd.sub_nonneg_iff.mpr uz)
  have e := OrderedRing.mul_nonneg hx hy
  have f := OrderedRing.mul_nonneg hx hz
  have g := OrderedRing.mul_nonneg hy hz
  have eq : (109*m + 45*(x+y+z))^2 - 11858 * (m*m+x*x+y*y+z*z) =
      23*(m-x-y-z)^2 + 9856*(x*(m-x)+y*(m-y)+z*(m-z)) +
      4004*(x*y+x*z+y*z) := by grind
  apply OrderedAdd.sub_nonneg_iff.mp
  rw [eq]
  grind
#print axioms support
