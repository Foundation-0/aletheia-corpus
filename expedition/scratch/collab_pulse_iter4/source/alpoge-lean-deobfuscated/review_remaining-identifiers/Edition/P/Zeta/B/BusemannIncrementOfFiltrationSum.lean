/- Reading edition
Bounds the Busemann increment of a filtration sum from below by the individual increments
minus a scaled squared distance and a pairing defect.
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

theorem increment_box_ge_sub_defect {n : X} (hn : n ∈ S.baseSubmodule) {y z : Filtration2 𝔏} (hy : HasZeroFirstMoment y) (hz : HasZeroFirstMoment z)
    (hzb : IsBoundedStep2 z) {m : X} (hm : m ∈ S.Z) {t : ℝ≥0} (ht : 0 < t) :
    S.busemannDifference n y m + S.busemannDifference n z m - dist n m ^ 2 / (2 * t) - S.sectionMassDefect n y (t • z) ≤
      S.busemannDifference n (y ⊞₂ z) m := by
  have hTRealPos : (0 : ℝ) < t := by exact_mod_cast ht
  have hs : HasZeroFirstMoment (y ⊞₂ z) := by
    unfold HasZeroFirstMoment at *
    rw [Filtration2.degree_box, hy, hz, add_zero]
  have hScaledZCond : HasZeroFirstMoment (t • z) := isCentered_smul hz t
  have hNMemZ : n ∈ S.Z := S.hIndexSubset hn
  have hScaledRMemZ : S.R n (t • z) ∈ S.Z := S.hRMemZ n hn _ hScaledZCond
  have h2 := S.hGramAddLe n hn (y ⊞₂ z) (t • z) hs hScaledZCond
  rw [MetricCone.inner_smul_right2] at h2
  have h3 := S.cmp n hn m hm (t • z) hScaledZCond
  rw [S.busemann_smul_shift m hm t z hz, S.busemann_smul_shift n hNMemZ t z hz, MetricCone.normOf_smul, dist_comm m n] at h3
  have h4 := S.mixed_difference_bound m hm (S.R n (t • z)) hScaledRMemZ y (y ⊞₂ z) hy hs
  rw [MetricCone.dist_self_box] at h4
  have hUpperOfAbs := le_trans (le_abs_self _) h4
  have hGramSumEq : pairing2 (y ⊞₂ z) z = norm2 z ^ 2 + pairing2 y z := by
    have e1 := MetricCone.dist_sq_eq_norm_sq_sub_inner z (y ⊞₂ z)
    have e2 : dist z (y ⊞₂ z) = norm2 y := by
      rw [MetricCone.box_comm]
      exact MetricCone.dist_self_box z y
    have hConeIdentity := MetricCone.normOf_box_sq y z
    rw [e2] at e1
    rw [MetricCone.inner_comm (y ⊞₂ z) z]
    linarith
  set D := dist m (S.R n (t • z)) with hD
  have hNormMulDLe : norm2 z * D ≤ D ^ 2 / (2 * t) + t * norm2 z ^ 2 / 2 := by
    have e : D ^ 2 / (2 * t) + t * norm2 z ^ 2 / 2 - norm2 z * D = (D - t * norm2 z) ^ 2 / (2 * t) := by
      field_simp
      ring
    have : 0 ≤ (D - t * norm2 z) ^ 2 / (2 * t) := by positivity
    linarith
  have hA : S.b z m - S.b z n ≤ dist n m ^ 2 / (2 * t) + t * norm2 z ^ 2 / 2 - D ^ 2 / (2 * t) := by
    have key : 2 * t * (S.b z m - S.b z n) ≤ dist n m ^ 2 + t ^ 2 * norm2 z ^ 2 - D ^ 2 := by
      nlinarith [h3]
    have e : dist n m ^ 2 / (2 * t) + t * norm2 z ^ 2 / 2 - D ^ 2 / (2 * t) =
        (dist n m ^ 2 + t ^ 2 * norm2 z ^ 2 - D ^ 2) / (2 * t) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hScaledGramSumEq : (t : ℝ) * pairing2 (y ⊞₂ z) z = t * norm2 z ^ 2 + t * pairing2 y z := by
    rw [hGramSumEq]
    ring
  unfold busemannDifference sectionMassDefect busemannDifference
  rw [MetricCone.inner_smul_right2]
  linarith

end BusemannSystem

end ZetaTheory.ScalarExtensionEquiv
