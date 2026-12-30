module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationMetric
public import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGeometry.Cone

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Fil
variable {L : Type*} [RkLat L]
theorem hadamard : Hadamard (Fil L) := FilGeometry.hadamard
instance : Hadamard (Fil L) := hadamard
theorem scale_one (x : Fil L) : scale 1 x = x := by ext a; simp [scale_step]
theorem scale_mul (s t : ℝ≥0) (x : Fil L) : scale (s * t) x = scale s (scale t x) := FilGeometry.scale_mul s t x
theorem scale_zero (x : Fil L) : scale 0 x = const 0 := by ext a; simp [scale_step]
theorem dist_scale (t : ℝ≥0) (x y : Fil L) : dist (scale t x) (scale t y) = t * dist x y := FilGeometry.dist_scale t x y
theorem dist_scale_scale (s t : ℝ≥0) (x : Fil L) :
    dist (scale s x) (scale t x) = |(s:ℝ) - t| * dist x (const 0) := FilGeometry.dist_scale_scale s t x
instance : HCone (Fil L) where
  zero := const 0
  smul := scale
  one_smul := scale_one
  mul_smul := scale_mul
  zero_smul' := scale_zero
  dist_smul' := dist_scale
  dist_ray := dist_scale_scale
theorem zero_def : (0 : Fil L) = const 0 := rfl
theorem smul_def (t : ℝ≥0) (x : Fil L) : t • x = scale t x := rfl
theorem zero_step (a : ℝ) : (0 : Fil L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl
theorem smul_step {t : ℝ≥0} (ht : t ≠ 0) (x : Fil L) (a : ℝ) : (t • x).step a = x.step (a / t) := ite_eq_right ht
open HCone
def Opp (x x' : Fil L) : Prop := x ⊞₂ x' = 0
def KeepsSub (x x' : Fil L) (S : L) : Prop := ip (ind S) x + ip (ind S) x' = 0
def Keeps (x x' z : Fil L) : Prop := ∀ a, KeepsSub x x' (z.step a)
structure Comm {J : Type} (x x' : J → Fil L) : Prop where
  opp : ∀ j, Opp (x j) (x' j)
  keeps : ∀ i j, Keeps (x i) (x' i) (x j) ∧ Keeps (x i) (x' i) (x' j)
end Fil

end AbcFoundations
