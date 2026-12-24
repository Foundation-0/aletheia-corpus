/- Reading edition
Bounds the squared distance between the ray of a filtration sum and successive ray
applications by twice the corresponding pairing defect.
-/

module

public import P.Zeta.B.BusemannSystemStructure

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

namespace BusemannSystem

variable (S : BusemannSystem 𝔏 X)

theorem dist_sq_ray_box_le_two_mul_defect {n : X} (hn : n ∈ S.baseSubmodule) {y z : Filtration2 𝔏} (hy : HasZeroFirstMoment y) (hz : HasZeroFirstMoment z)
    (hzb : IsBoundedStep2 z) :
    dist (S.R n (y ⊞₂ z)) (S.R (S.R n z) y) ^ 2 ≤ 2 * S.sectionMassDefect n y z := by
  set s := y ⊞₂ z with hsDef2
  have hSProp : HasZeroFirstMoment s := by
    have h1 := MetricCone.inner_box_left_of_compatible (Filtration2.const (1 : ℝ) : Filtration2 𝔏) y z
    have h2 := MetricCone.inner_box_left_of_compatible (Filtration2.const (-1 : ℝ) : Filtration2 𝔏) y z
    simp only [Filtration2.inner_const_left] at h1 h2
    unfold HasZeroFirstMoment at hy hz ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hzb
  have hnz : S.R n z ∈ S.baseSubmodule := S.hRMemIndex n hn z hz a ha
  have hm : S.R n s ∈ S.Z := S.hRMemZ n hn s hSProp
  have hcmp := S.cmp (S.R n z) hnz (S.R n s) hm y hy
  have hSSpec := S.hNonexpansiveRight n hn s z hSProp hz
  have hDistSZ : dist s z = norm2 y := by
    rw [hsDef2, MetricCone.box_comm, dist_comm]
    exact MetricCone.dist_self_box z y
  have hDistYS : dist y s = norm2 z := by
    rw [hsDef2]
    exact MetricCone.dist_self_box y z
  have hRStep := S.hGramAddLe n hn y s hy hSProp
  have hsq := MetricCone.dist_sq_eq_norm_sq_sub_inner y s
  have hnb : norm2 s ^ 2 = norm2 y ^ 2 + norm2 z ^ 2 + 2 * pairing2 y z := MetricCone.normOf_box_sq y z
  have hRDistLe : dist (S.R n s) (S.R n z) ^ 2 ≤ norm2 y ^ 2 := by
    rw [← hDistSZ]
    gcongr
  rw [hDistYS] at hsq
  unfold sectionMassDefect busemannDifference
  linarith

end BusemannSystem

end ZetaTheory.ScalarExtensionEquiv
