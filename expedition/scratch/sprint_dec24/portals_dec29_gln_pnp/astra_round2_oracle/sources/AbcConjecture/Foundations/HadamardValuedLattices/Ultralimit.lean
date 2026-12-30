module

public import AbcConjecture.Foundations.HadamardValuedLattices.RealUltralimit
public import AbcConjecture.Foundations.HadamardValuedLattices.Geodesic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

structure PreULim {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace PreULim
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
def ultralimitDist (x y : PreULim 𝒰 X o s) : ℝ := ulim 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem tendsto_ultralimitDist (x y : PreULim 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (ultralimitDist x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendsto_ultralimit_of_bounded 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
theorem ultralimitDist_self (x : PreULim 𝒰 X o s) : ultralimitDist x x = 0 := by simp [ultralimitDist]
theorem ultralimitDist_comm (x y : PreULim 𝒰 X o s) : ultralimitDist x y = ultralimitDist y x := by simp only [ultralimitDist, dist_comm]
theorem ultralimitDist_triangle (x y z : PreULim 𝒰 X o s) : ultralimitDist x z ≤ ultralimitDist x y + ultralimitDist y z := by
  refine le_of_tendsto_of_tendsto' (tendsto_ultralimitDist x z) ((tendsto_ultralimitDist x y).add (tendsto_ultralimitDist y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end PreULim
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (PreULim 𝒰 X o s) where
  dist x y := ulim 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := PreULim.ultralimitDist_self
  dist_comm := PreULim.ultralimitDist_comm
  dist_triangle := PreULim.ultralimitDist_triangle
abbrev MetricUltralimit₂ {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (PreULim 𝒰 X o s)
namespace MetricUltralimit₂
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : PreULim 𝒰 X o s) : MetricUltralimit₂ 𝒰 X o s := SeparationQuotient.mk x
theorem dist_mk (x y : PreULim 𝒰 X o s) :
    dist (mk x) (mk y) = ulim 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end MetricUltralimit₂

end AbcFoundations
