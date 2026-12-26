/- Reading edition
Relates upper triangular coordinate vectors to symmetric matrices, proving symmetrization
yields symmetric matrices, inverts extraction, and is compatible with addition and scalar
multiples.
-/

import Mathlib
import P.MixedShimura.A.AnalyticUniformizationFramework
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem sym_is_symm {G : ℕ} (v : Point3 G) : (sym v).IsSymm := IsSymm.ext fun i j => by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
  · rfl
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
theorem sym_upper_triangular_coords {G : ℕ} {τ : CoordinateFamily G} (h : τ.IsSymm) : sym (upperTriangularCoords τ) = τ := by
  ext i j
  by_cases e : i ≤ j
  · simp only [sym, of_apply, dif_pos e, upperTriangularCoords]
  · simp only [sym, of_apply, dif_neg e, upperTriangularCoords, h.apply]
theorem upper_triangular_coords_sym {G : ℕ} (v : Point3 G) : upperTriangularCoords (sym v) = v := funext fun p => by simp only [upperTriangularCoords, sym, of_apply, dif_pos p.2]
theorem sym_add_smul3 {G : ℕ} (v z : Point3 G) (t : ℂ) : sym (v + t • z) = sym v + t • sym z := by
  ext i j
  by_cases e : i ≤ j <;> simp [sym, e]

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
