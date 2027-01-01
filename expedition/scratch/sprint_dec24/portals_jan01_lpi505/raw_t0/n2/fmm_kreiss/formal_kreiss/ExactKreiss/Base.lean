import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Base Definitions, Kreiss Bound, Resolvent Algebra, and Exponent Constants

Genuine Mathlib definitions for:
- `HasKreissBound T K` on a complex Hilbert space `H`
- `FiniteK`, `kreissConst`, `Annihilated`, `finite_annihilated`, `Annihilated.minimal`
- Hilbert space adjoint transfer `HasKreissBound.adjoint` and unitary rotation transfer
- Exact exponent constants `dVal K`, `DVal K`, `bVal K`, their algebraic identities,
  strict monotonicity, and endpoint asymptotics as `K → 1⁺` and `K → ∞`.
-/

noncomputable section

namespace ExactKreiss

open Filter Topology Polynomial Real
open scoped ENNReal Ring InnerProductSpace

section KreissDef

/-- Genuine Mathlib Hilbert-space Kreiss bound: for every `z : ℂ` with `1 < ‖z‖`,
`z • 1 - T` is invertible in `H →L[ℂ] H` and `(‖z‖ - 1) * ‖(z • 1 - T)⁻¹‖ ≤ K`. -/
def HasKreissBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (K : ℝ) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ →
    IsUnit (z • (1 : H →L[ℂ] H) - T) ∧
      (‖z‖ - 1) * ‖Ring.inverse (z • (1 : H →L[ℂ] H) - T)‖ ≤ K

abbrev Exterior := {z : ℂ // 1 < ‖z‖}

instance : Nonempty Exterior := ⟨⟨2, by norm_num⟩⟩

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- Weighted resolvent `(‖z‖ - 1) * ‖(z - A)⁻¹‖` on the exterior of the closed unit disk. -/
def weighted (A : B) (z : Exterior) : ℝ := (‖z.val‖ - 1) * ‖resolvent A z.val‖

/-- The Kreiss constant `K(A) = sup_{|z| > 1} (|z| - 1) ‖(z - A)⁻¹‖`. -/
def kreissConst (A : B) : ℝ := ⨆ z : Exterior, weighted A z

/-- Finiteness of the Kreiss constant together with regularity on `{z : ℂ | 1 < ‖z‖}`. -/
structure FiniteK (A : B) : Prop where
  regular : ∀ z : Exterior, z.val ∈ resolventSet ℂ A
  bounded : BddAbove (Set.range (weighted A))

theorem FiniteK.le {A : B} (h : FiniteK A) (z : Exterior) : weighted A z ≤ kreissConst A :=
  le_ciSup h.bounded z

theorem kreissConst_nonneg {A : B} (h : FiniteK A) : 0 ≤ kreissConst A :=
  let z := Classical.arbitrary Exterior
  le_trans (mul_nonneg (sub_nonneg.mpr z.property.le) (norm_nonneg _)) (h.le z)

theorem FiniteK.radius_le {A : B} (h : FiniteK A) : spectralRadius ℂ A ≤ 1 := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  have hle : ‖z‖ ≤ 1 := le_of_not_gt fun hgt => spectrum.notMem_iff.mpr (h.regular ⟨z, hgt⟩) hz
  simpa using ENNReal.ofReal_le_ofReal hle

/-- Taking `z = r → ∞` along the positive real axis shows `‖(1 : B)‖ ≤ kreissConst A`. -/
theorem FiniteK.norm_one_le {A : B} (h : FiniteK A) : ‖(1 : B)‖ ≤ kreissConst A := by
  have hq (r : ℝ) (hr : 1 < r) :
      ‖(1 : B)‖ ≤ (r / (r - 1)) * kreissConst A + (‖A‖ / (r - 1)) * kreissConst A := by
    have hrm : 0 < r - 1 := by linarith
    have hr0 : 0 < r := by linarith
    have hnr : 1 < ‖(r : ℂ)‖ := by rwa [Complex.norm_of_nonneg hr0.le]
    let z : Exterior := ⟨(r : ℂ), hnr⟩
    have hu : (r : ℂ) ∈ resolventSet ℂ A := h.regular z
    have hi : resolvent A (r : ℂ) * (algebraMap ℂ B r - A) = 1 :=
      Ring.inverse_mul_cancel _ hu
    have he : (1 : B) = (r : ℂ) • resolvent A (r : ℂ) - resolvent A (r : ℂ) * A := by
      conv_lhs => rw [← hi]
      rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    have hres : ‖resolvent A (r : ℂ)‖ ≤ kreissConst A / (r - 1) := by
      rw [le_div_iff₀' hrm]
      have hz := h.le z
      simp only [weighted, z, Complex.norm_of_nonneg hr0.le] at hz
      exact hz
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans ?_))
    · rw [norm_smul, Complex.norm_of_nonneg hr0.le]
      calc
        r * ‖resolvent A (r : ℂ)‖ ≤ r * (kreissConst A / (r - 1)) :=
          mul_le_mul_of_nonneg_left hres hr0.le
        _ = (r / (r - 1)) * kreissConst A := by ring
    · calc
        ‖resolvent A (r : ℂ)‖ * ‖A‖ ≤ (kreissConst A / (r - 1)) * ‖A‖ :=
          mul_le_mul_of_nonneg_right hres (norm_nonneg _)
        _ = (‖A‖ / (r - 1)) * kreissConst A := by ring
  have h1 : Tendsto (fun r : ℝ => r / (r - 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun r : ℝ => (1 : ℝ) + 1 / (r - 1)) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)).const_add 1
    rw [add_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with r hr
    have hne : r - 1 ≠ 0 := by linarith
    field_simp
    ring
  have h2 : Tendsto (fun r : ℝ => ‖A‖ / (r - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun r : ℝ => (r / (r - 1)) * kreissConst A + (‖A‖ / (r - 1)) * kreissConst A)
      atTop (𝓝 (1 * kreissConst A + 0 * kreissConst A)) :=
    (h1.mul_const (kreissConst A)).add (h2.mul_const (kreissConst A))
  rw [one_mul, zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 1).mono hq)

theorem FiniteK.one_le_kreissConst [NormOneClass B] {A : B} (h : FiniteK A) :
    1 ≤ kreissConst A := by
  simpa using h.norm_one_le

/-- First resolvent identity: `(z' - z) • (R(z) * R(z')) = R(z) - R(z')`. -/
theorem resolvent_mul_resolvent {A : B} {z z' : ℂ}
    (hz : z ∈ resolventSet ℂ A) (hz' : z' ∈ resolventSet ℂ A) :
    (z' - z) • (resolvent A z * resolvent A z') = resolvent A z - resolvent A z' := by
  have h1 : resolvent A z * (algebraMap ℂ B z - A) = 1 := Ring.inverse_mul_cancel _ hz
  have h2 : (algebraMap ℂ B z' - A) * resolvent A z' = 1 := Ring.mul_inverse_cancel _ hz'
  have hdiff : algebraMap ℂ B z' - algebraMap ℂ B z = (z' - z) • (1 : B) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_smul]
  calc
    (z' - z) • (resolvent A z * resolvent A z')
        = resolvent A z * (((z' - z) • (1 : B)) * resolvent A z') := by
          rw [smul_mul_assoc, mul_smul_comm, one_mul]
    _ = resolvent A z * (((algebraMap ℂ B z' - A) - (algebraMap ℂ B z - A)) * resolvent A z') := by
          rw [← hdiff]; congr 2; abel
    _ = resolvent A z * ((algebraMap ℂ B z' - A) * resolvent A z')
        - (resolvent A z * (algebraMap ℂ B z - A)) * resolvent A z' := by
          rw [sub_mul, mul_sub, mul_assoc]
    _ = resolvent A z - resolvent A z' := by rw [h1, h2, mul_one, one_mul]

/-- Commutativity of two resolvents of the same operator. -/
theorem resolvent_comm {A : B} {z z' : ℂ}
    (hz : z ∈ resolventSet ℂ A) (hz' : z' ∈ resolventSet ℂ A) :
    resolvent A z * resolvent A z' = resolvent A z' * resolvent A z := by
  by_cases h : z' = z
  · subst h; rfl
  have hne : z' - z ≠ 0 := sub_ne_zero.mpr h
  have h1 := resolvent_mul_resolvent hz hz'
  have h2 := resolvent_mul_resolvent hz' hz
  have h3 : (z' - z) • (resolvent A z' * resolvent A z) = resolvent A z - resolvent A z' := by
    have : z' - z = -(z - z') := by ring
    rw [this, neg_smul, h2, neg_sub]
  have heq : (z' - z) • (resolvent A z * resolvent A z') =
      (z' - z) • (resolvent A z' * resolvent A z) := h1.trans h3.symm
  have := congrArg (fun x => (z' - z)⁻¹ • x) heq
  simpa [smul_smul, inv_mul_cancel₀ hne] using this

end KreissDef

section HilbertKreiss

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem hasKreissBound_iff_finiteK {T : H →L[ℂ] H} {K : ℝ} :
    HasKreissBound T K ↔ FiniteK T ∧ kreissConst T ≤ K := by
  constructor
  · intro h
    have hreg : ∀ z : Exterior, z.val ∈ resolventSet ℂ T := fun z => by
      change IsUnit (algebraMap ℂ (H →L[ℂ] H) z.val - T)
      rw [Algebra.algebraMap_eq_smul_one]
      exact (h z.val z.property).1
    have hle : ∀ z : Exterior, weighted T z ≤ K := fun z => by
      change (‖z.val‖ - 1) * ‖Ring.inverse (algebraMap ℂ (H →L[ℂ] H) z.val - T)‖ ≤ K
      rw [Algebra.algebraMap_eq_smul_one]
      exact (h z.val z.property).2
    exact ⟨⟨hreg, ⟨K, Set.forall_mem_range.mpr hle⟩⟩, ciSup_le hle⟩
  · rintro ⟨hfin, hK⟩ z hz
    have hreg : IsUnit (z • (1 : H →L[ℂ] H) - T) := by
      have := hfin.regular ⟨z, hz⟩
      change IsUnit (algebraMap ℂ (H →L[ℂ] H) z - T) at this
      rwa [Algebra.algebraMap_eq_smul_one] at this
    have hle : (‖z‖ - 1) * ‖Ring.inverse (z • (1 : H →L[ℂ] H) - T)‖ ≤ K := by
      have := (hfin.le ⟨z, hz⟩).trans hK
      change (‖z‖ - 1) * ‖Ring.inverse (algebraMap ℂ (H →L[ℂ] H) z - T)‖ ≤ K at this
      rwa [Algebra.algebraMap_eq_smul_one] at this
    exact ⟨hreg, hle⟩

theorem HasKreissBound.finiteK {T : H →L[ℂ] H} {K : ℝ} (h : HasKreissBound T K) : FiniteK T :=
  (hasKreissBound_iff_finiteK.mp h).1

theorem HasKreissBound.kreissConst_le {T : H →L[ℂ] H} {K : ℝ} (h : HasKreissBound T K) :
    kreissConst T ≤ K :=
  (hasKreissBound_iff_finiteK.mp h).2

theorem HasKreissBound.mem_resolventSet {T : H →L[ℂ] H} {K : ℝ} (h : HasKreissBound T K)
    {z : ℂ} (hz : 1 < ‖z‖) : z ∈ resolventSet ℂ T :=
  h.finiteK.regular ⟨z, hz⟩

theorem HasKreissBound.norm_resolvent_le {T : H →L[ℂ] H} {K : ℝ} (h : HasKreissBound T K)
    {z : ℂ} (hz : 1 < ‖z‖) : (‖z‖ - 1) * ‖resolvent T z‖ ≤ K := by
  have := (h z hz).2
  rwa [← Algebra.algebraMap_eq_smul_one] at this

theorem HasKreissBound.mono {T : H →L[ℂ] H} {K₁ K₂ : ℝ} (h : HasKreissBound T K₁) (hle : K₁ ≤ K₂) :
    HasKreissBound T K₂ :=
  fun z hz => ⟨(h z hz).1, (h z hz).2.trans hle⟩

theorem HasKreissBound.nonneg {T : H →L[ℂ] H} {K : ℝ} (h : HasKreissBound T K) : 0 ≤ K :=
  (kreissConst_nonneg h.finiteK).trans h.kreissConst_le

theorem HasKreissBound.one_le [Nontrivial H] {T : H →L[ℂ] H} {K : ℝ} (h : HasKreissBound T K) :
    1 ≤ K :=
  h.finiteK.one_le_kreissConst.trans h.kreissConst_le

/-- Zero operator satisfies `HasKreissBound 0 K` for any `K ≥ 1`. -/
theorem hasKreissBound_zero {K : ℝ} (hK : 1 ≤ K) : HasKreissBound (0 : H →L[ℂ] H) K := by
  intro z hz
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hsub : z • (1 : H →L[ℂ] H) - 0 = z • 1 := sub_zero _
  rw [hsub]
  have hu : IsUnit (z • (1 : H →L[ℂ] H)) :=
    isUnit_iff_exists.mpr ⟨z⁻¹ • 1,
      by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hz0, one_smul],
      by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hz0, one_smul]⟩
  refine ⟨hu, ?_⟩
  have hinv : Ring.inverse (z • (1 : H →L[ℂ] H)) = z⁻¹ • 1 := by
    have hmul : (z • (1 : H →L[ℂ] H)) * (z⁻¹ • 1) = 1 := by
      rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hz0, one_smul]
    calc
      Ring.inverse (z • (1 : H →L[ℂ] H))
          = Ring.inverse (z • (1 : H →L[ℂ] H)) * ((z • (1 : H →L[ℂ] H)) * (z⁻¹ • 1)) := by
            rw [hmul, mul_one]
      _ = (Ring.inverse (z • (1 : H →L[ℂ] H)) * (z • (1 : H →L[ℂ] H))) * (z⁻¹ • 1) := by
            rw [mul_assoc]
      _ = z⁻¹ • 1 := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
  rw [hinv, norm_smul, norm_inv]
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : (‖z‖ - 1) * (‖z‖⁻¹ * ‖(1 : H →L[ℂ] H)‖) ≤ 1 := by
    have hle : (‖z‖ - 1) * (‖z‖⁻¹ * ‖(1 : H →L[ℂ] H)‖) ≤ (‖z‖ - 1) * ‖z‖⁻¹ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h1) (by linarith)
    refine hle.trans ?_
    have : (‖z‖ - 1) * ‖z‖⁻¹ = 1 - ‖z‖⁻¹ := by field_simp
    rw [this]
    linarith [inv_pos.mpr hz_pos]
  exact h2.trans hK

/-- Unimodular scalar rotation preserves `HasKreissBound`. -/
theorem HasKreissBound.smul_unit {T : H →L[ℂ] H} {K : ℝ} (h : HasKreissBound T K)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) : HasKreissBound (ζ • T) K := by
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
  intro z hz
  have hz' : 1 < ‖ζ⁻¹ * z‖ := by rwa [norm_mul, norm_inv, hζ, inv_one, one_mul]
  obtain ⟨hu, hle⟩ := h (ζ⁻¹ * z) hz'
  have hfac : z • (1 : H →L[ℂ] H) - ζ • T = ζ • ((ζ⁻¹ * z) • 1 - T) := by
    rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hζ0]
  have hu' : IsUnit (z • (1 : H →L[ℂ] H) - ζ • T) := by
    rw [hfac]
    obtain ⟨R, hR1, hR2⟩ := isUnit_iff_exists.mp hu
    exact isUnit_iff_exists.mpr ⟨ζ⁻¹ • R, by rw [smul_mul_smul_comm, mul_inv_cancel₀ hζ0, one_smul, hR1],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hζ0, one_smul, hR2]⟩
  refine ⟨hu', ?_⟩
  have hinv : Ring.inverse (z • (1 : H →L[ℂ] H) - ζ • T) =
      ζ⁻¹ • Ring.inverse ((ζ⁻¹ * z) • (1 : H →L[ℂ] H) - T) := by
    have hmul : (z • (1 : H →L[ℂ] H) - ζ • T) *
        (ζ⁻¹ • Ring.inverse ((ζ⁻¹ * z) • (1 : H →L[ℂ] H) - T)) = 1 := by
      rw [hfac, smul_mul_smul_comm, mul_inv_cancel₀ hζ0, one_smul]
      exact Ring.mul_inverse_cancel _ hu
    calc
      Ring.inverse (z • (1 : H →L[ℂ] H) - ζ • T)
          = Ring.inverse (z • (1 : H →L[ℂ] H) - ζ • T) *
              ((z • (1 : H →L[ℂ] H) - ζ • T) *
                (ζ⁻¹ • Ring.inverse ((ζ⁻¹ * z) • (1 : H →L[ℂ] H) - T))) := by rw [hmul, mul_one]
      _ = (Ring.inverse (z • (1 : H →L[ℂ] H) - ζ • T) * (z • (1 : H →L[ℂ] H) - ζ • T)) *
            (ζ⁻¹ • Ring.inverse ((ζ⁻¹ * z) • (1 : H →L[ℂ] H) - T)) := by rw [mul_assoc]
      _ = ζ⁻¹ • Ring.inverse ((ζ⁻¹ * z) • (1 : H →L[ℂ] H) - T) := by
            rw [Ring.inverse_mul_cancel _ hu', one_mul]
  rw [hinv, norm_smul, norm_inv, hζ, inv_one, one_mul]
  have hnz : ‖ζ⁻¹ * z‖ = ‖z‖ := by rw [norm_mul, norm_inv, hζ, inv_one, one_mul]
  rwa [hnz] at hle

/-- Hilbert-space adjoint transfer: `HasKreissBound T K → HasKreissBound (adjoint T) K`,
and `resolvent (adjoint T) z = adjoint (resolvent T (conj z))`. -/
theorem resolvent_adjoint [CompleteSpace H] {T : H →L[ℂ] H} {z : ℂ}
    (hz : starRingEnd ℂ z ∈ resolventSet ℂ T) :
    z ∈ resolventSet ℂ (ContinuousLinearMap.adjoint T) ∧
      resolvent (ContinuousLinearMap.adjoint T) z =
        ContinuousLinearMap.adjoint (resolvent T (starRingEnd ℂ z)) := by
  have h1 : (starRingEnd ℂ z • (1 : H →L[ℂ] H) - T) * resolvent T (starRingEnd ℂ z) = 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Ring.mul_inverse_cancel _ hz
  have h2 : resolvent T (starRingEnd ℂ z) * (starRingEnd ℂ z • (1 : H →L[ℂ] H) - T) = 1 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Ring.inverse_mul_cancel _ hz
  have hadj_sub : ContinuousLinearMap.adjoint (starRingEnd ℂ z • (1 : H →L[ℂ] H) - T) =
      z • (1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint T := by
    rw [map_sub, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply]
    simp
  have hd1 : ContinuousLinearMap.adjoint (resolvent T (starRingEnd ℂ z)) *
      (z • (1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint T) = 1 := by
    rw [← hadj_sub]
    change (ContinuousLinearMap.adjoint (resolvent T (starRingEnd ℂ z))).comp
      (ContinuousLinearMap.adjoint (starRingEnd ℂ z • (1 : H →L[ℂ] H) - T)) = 1
    rw [← ContinuousLinearMap.adjoint_comp,
      show (starRingEnd ℂ z • (1 : H →L[ℂ] H) - T).comp (resolvent T (starRingEnd ℂ z)) = 1 from h1]
    exact ContinuousLinearMap.adjoint_id
  have hd2 : (z • (1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint T) *
      ContinuousLinearMap.adjoint (resolvent T (starRingEnd ℂ z)) = 1 := by
    rw [← hadj_sub]
    change (ContinuousLinearMap.adjoint (starRingEnd ℂ z • (1 : H →L[ℂ] H) - T)).comp
      (ContinuousLinearMap.adjoint (resolvent T (starRingEnd ℂ z))) = 1
    rw [← ContinuousLinearMap.adjoint_comp,
      show (resolvent T (starRingEnd ℂ z)).comp (starRingEnd ℂ z • (1 : H →L[ℂ] H) - T) = 1 from h2]
    exact ContinuousLinearMap.adjoint_id
  have hmem : z ∈ resolventSet ℂ (ContinuousLinearMap.adjoint T) := by
    change IsUnit (algebraMap ℂ (H →L[ℂ] H) z - ContinuousLinearMap.adjoint T)
    rw [Algebra.algebraMap_eq_smul_one]
    exact isUnit_iff_exists.mpr ⟨ContinuousLinearMap.adjoint (resolvent T (starRingEnd ℂ z)), hd2, hd1⟩
  refine ⟨hmem, (spectrum.resolvent_eq_iff_mul_left_eq_one hmem).mpr ?_⟩
  rwa [Algebra.algebraMap_eq_smul_one]

theorem HasKreissBound.adjoint [CompleteSpace H] {T : H →L[ℂ] H} {K : ℝ}
    (h : HasKreissBound T K) : HasKreissBound (ContinuousLinearMap.adjoint T) K := by
  intro z hz
  have hzc : 1 < ‖starRingEnd ℂ z‖ := by simpa using hz
  obtain ⟨hmem, hreq⟩ := resolvent_adjoint (h.mem_resolventSet hzc)
  refine ⟨?_, ?_⟩
  · change IsUnit (algebraMap ℂ (H →L[ℂ] H) z - ContinuousLinearMap.adjoint T) at hmem
    rwa [Algebra.algebraMap_eq_smul_one] at hmem
  · rw [← Algebra.algebraMap_eq_smul_one]
    change (‖z‖ - 1) * ‖resolvent (ContinuousLinearMap.adjoint T) z‖ ≤ K
    rw [hreq, LinearIsometryEquiv.norm_map]
    have := h.norm_resolvent_le hzc
    simpa using this

/-- Unitary conjugation preserves `HasKreissBound`. -/
theorem HasKreissBound.conj_unitary {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {T : H₁ →L[ℂ] H₁} {K : ℝ} (h : HasKreissBound T K) :
    HasKreissBound (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) K := by
  set S : H₂ →L[ℂ] H₂ :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hconj : ∀ (A : H₁ →L[ℂ] H₁),
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      U.conj A := fun _ => rfl
  intro z hz
  obtain ⟨hu, hle⟩ := h z hz
  have hsub : z • (1 : H₂ →L[ℂ] H₂) - S =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((z • (1 : H₁ →L[ℂ] H₁) - T).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext x
    simp [S]
  obtain ⟨R, hR1, hR2⟩ := isUnit_iff_exists.mp hu
  let R₂ : H₂ →L[ℂ] H₂ :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (R.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have h1 : (z • (1 : H₂ →L[ℂ] H₂) - S) * R₂ = 1 := by
    ext x
    have happ : (z • (1 : H₁ →L[ℂ] H₁) - T) (R (U.symm x)) = U.symm x :=
      congrArg (fun A : H₁ →L[ℂ] H₁ => A (U.symm x)) hR1
    change (z • (1 : H₂ →L[ℂ] H₂) - S) (R₂ x) = x
    simp only [hsub, R₂, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.symm_apply_apply]
    rw [happ, LinearIsometryEquiv.apply_symm_apply]
  have h2 : R₂ * (z • (1 : H₂ →L[ℂ] H₂) - S) = 1 := by
    ext x
    have happ : R ((z • (1 : H₁ →L[ℂ] H₁) - T) (U.symm x)) = U.symm x :=
      congrArg (fun A : H₁ →L[ℂ] H₁ => A (U.symm x)) hR2
    change R₂ ((z • (1 : H₂ →L[ℂ] H₂) - S) x) = x
    simp only [hsub, R₂, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.symm_apply_apply]
    rw [happ, LinearIsometryEquiv.apply_symm_apply]
  have hu₂ : IsUnit (z • (1 : H₂ →L[ℂ] H₂) - S) := isUnit_iff_exists.mpr ⟨R₂, h1, h2⟩
  refine ⟨hu₂, ?_⟩
  have hinv₂ : Ring.inverse (z • (1 : H₂ →L[ℂ] H₂) - S) = R₂ := by
    calc
      Ring.inverse (z • (1 : H₂ →L[ℂ] H₂) - S)
          = Ring.inverse (z • (1 : H₂ →L[ℂ] H₂) - S) * ((z • (1 : H₂ →L[ℂ] H₂) - S) * R₂) := by
            rw [h1, mul_one]
      _ = (Ring.inverse (z • (1 : H₂ →L[ℂ] H₂) - S) * (z • (1 : H₂ →L[ℂ] H₂) - S)) * R₂ := by
            rw [mul_assoc]
      _ = R₂ := by rw [Ring.inverse_mul_cancel _ hu₂, one_mul]
  have hinv₁ : Ring.inverse (z • (1 : H₁ →L[ℂ] H₁) - T) = R := by
    calc
      Ring.inverse (z • (1 : H₁ →L[ℂ] H₁) - T)
          = Ring.inverse (z • (1 : H₁ →L[ℂ] H₁) - T) * ((z • (1 : H₁ →L[ℂ] H₁) - T) * R) := by
            rw [hR1, mul_one]
      _ = (Ring.inverse (z • (1 : H₁ →L[ℂ] H₁) - T) * (z • (1 : H₁ →L[ℂ] H₁) - T)) * R := by
            rw [mul_assoc]
      _ = R := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
  have hnormR₂ : ‖R₂‖ ≤ ‖R‖ := by
    refine ContinuousLinearMap.opNorm_le_bound R₂ (norm_nonneg R) fun x => ?_
    simp only [R₂, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.norm_map]
    exact (R.le_opNorm (U.symm x)).trans_eq (by rw [LinearIsometryEquiv.norm_map])
  rw [hinv₂]
  rw [hinv₁] at hle
  exact (mul_le_mul_of_nonneg_left hnormR₂ (by linarith)).trans hle

end HilbertKreiss

section Annihilation

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- `A` is annihilated by a nonzero complex polynomial of degree at most `n`. -/
def Annihilated (A : B) (n : ℕ) : Prop :=
  ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ aeval A p = 0

theorem finite_annihilated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →L[ℂ] E) :
    Annihilated A (Module.finrank ℂ E) := by
  let f : (E →L[ℂ] E) →ₐ[ℂ] (E →ₗ[ℂ] E) :=
    { toFun := fun T => T.toLinearMap
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨A.toLinearMap.charpoly, A.toLinearMap.charpoly_monic.ne_zero,
    A.toLinearMap.charpoly_natDegree.le, ?_⟩
  have he : f (aeval A A.toLinearMap.charpoly) = 0 := by
    rw [← aeval_algHom_apply]
    exact LinearMap.aeval_self_charpoly _
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x

theorem Annihilated.minimal {A : B} {n : ℕ} (h : Annihilated A n) :
    ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ aeval A p = 0 ∧
      ∀ z ∈ resolventSet ℂ A, p.eval z ≠ 0 := by
  classical
  have hex : ∃ d, Annihilated A d := ⟨n, h⟩
  obtain ⟨p, hp, hd, he⟩ := Nat.find_spec hex
  refine ⟨p, hp, hd.trans (Nat.find_min' hex h), he, ?_⟩
  intro z hz hzero
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot z from hzero)
  rw [hq] at hp hd he
  have hq0 := right_ne_zero_of_mul hp
  rw [natDegree_mul (X_sub_C_ne_zero z) hq0, natDegree_X_sub_C] at hd
  rw [map_mul, map_sub, aeval_X, aeval_C] at he
  have hu : IsUnit (A - algebraMap ℂ B z) := by
    rw [← neg_sub]
    exact IsUnit.neg hz
  have hh := Nat.find_min' hex
    (show Annihilated A q.natDegree from ⟨q, hq0, le_rfl, hu.mul_right_eq_zero.mp he⟩)
  omega

end Annihilation

section ExponentConstants

/-- `d(K) = √(1 - K⁻²)`. -/
def dVal (K : ℝ) : ℝ := Real.sqrt (1 - (K ^ 2)⁻¹)

/-- `D(K) = K + √(K² - 1)`. -/
def DVal (K : ℝ) : ℝ := K + Real.sqrt (K ^ 2 - 1)

/-- Exact Kreiss dimension exponent `b(K) = 1 - D(K)⁻²`. -/
def bVal (K : ℝ) : ℝ := 1 - (DVal K ^ 2)⁻¹

theorem dVal_sq {K : ℝ} (hK : 1 ≤ K) : dVal K ^ 2 = 1 - (K ^ 2)⁻¹ := by
  unfold dVal
  refine Real.sq_sqrt ?_
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hinv : (K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK2
  linarith

theorem dVal_pos {K : ℝ} (hK : 1 < K) : 0 < dVal K := by
  unfold dVal
  refine Real.sqrt_pos.mpr ?_
  have hK2 : 1 < K ^ 2 := by nlinarith
  have hinv : (K ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK2
  linarith

theorem dVal_lt_one {K : ℝ} (hK : 1 ≤ K) : dVal K < 1 := by
  have hsq : dVal K ^ 2 < 1 := by
    rw [dVal_sq hK]
    have : 0 < (K ^ 2)⁻¹ := by positivity
    linarith
  nlinarith [Real.sqrt_nonneg (1 - (K ^ 2)⁻¹)]

theorem one_sub_dVal_sq {K : ℝ} (hK : 1 ≤ K) : 1 - dVal K ^ 2 = (K ^ 2)⁻¹ := by
  rw [dVal_sq hK]; ring

theorem dVal_nonneg (K : ℝ) : 0 ≤ dVal K := Real.sqrt_nonneg _

theorem DVal_eq_K_mul_one_add_d {K : ℝ} (hK : 1 ≤ K) : DVal K = K * (1 + dVal K) := by
  unfold DVal dVal
  have hK0 : 0 < K := by linarith
  have hmul : K * Real.sqrt (1 - (K ^ 2)⁻¹) = Real.sqrt (K ^ 2 - 1) := by
    have hsq : (K * Real.sqrt (1 - (K ^ 2)⁻¹)) ^ 2 = K ^ 2 - 1 := by
      rw [mul_pow, Real.sq_sqrt (by
        have hK2 : 1 ≤ K ^ 2 := by nlinarith
        linarith [inv_le_one_of_one_le₀ hK2])]
      field_simp [hK0.ne']
    rw [← hsq, Real.sqrt_sq (mul_nonneg hK0.le (Real.sqrt_nonneg _))]
  linarith

theorem DVal_gt_one {K : ℝ} (hK : 1 < K) : 1 < DVal K := by
  unfold DVal
  linarith [Real.sqrt_nonneg (K ^ 2 - 1)]

theorem DVal_pos {K : ℝ} (hK : 1 ≤ K) : 0 < DVal K := by
  unfold DVal
  linarith [Real.sqrt_nonneg (K ^ 2 - 1)]

theorem DVal_sq_eq {K : ℝ} (hK : 1 ≤ K) :
    DVal K ^ 2 = (1 + dVal K) / (1 - dVal K) := by
  rw [DVal_eq_K_mul_one_add_d hK]
  have hd_lt : dVal K < 1 := dVal_lt_one hK
  have h1md : 0 < 1 - dVal K := by linarith
  have hK0 : K ≠ 0 := by linarith
  have hsq := dVal_sq hK
  have hK2_eq : K ^ 2 * (1 - dVal K ^ 2) = 1 := by
    rw [one_sub_dVal_sq hK]; field_simp [hK0]
  rw [mul_pow, eq_div_iff h1md.ne']
  nlinarith

theorem DVal_eq_sqrt_ratio {K : ℝ} (hK : 1 ≤ K) :
    DVal K = Real.sqrt ((1 + dVal K) / (1 - dVal K)) := by
  rw [← DVal_sq_eq hK, Real.sqrt_sq (DVal_pos hK).le]

theorem bVal_eq_two_d_div {K : ℝ} (hK : 1 ≤ K) :
    bVal K = 2 * dVal K / (1 + dVal K) := by
  unfold bVal
  rw [DVal_sq_eq hK, inv_div]
  have h1pd : 0 < 1 + dVal K := by linarith [dVal_nonneg K]
  field_simp [h1pd.ne']
  ring

theorem bVal_pos {K : ℝ} (hK : 1 < K) : 0 < bVal K := by
  rw [bVal_eq_two_d_div hK.le]
  have hd := dVal_pos hK
  positivity

theorem bVal_lt_one {K : ℝ} (hK : 1 ≤ K) : bVal K < 1 := by
  unfold bVal
  have hD : 0 < DVal K := DVal_pos hK
  have : 0 < (DVal K ^ 2)⁻¹ := by positivity
  linarith

theorem one_sub_bVal (K : ℝ) : 1 - bVal K = (DVal K ^ 2)⁻¹ := by
  unfold bVal; ring

theorem two_sub_bVal_mul_d {K : ℝ} (hK : 1 ≤ K) : (2 - bVal K) * dVal K = bVal K := by
  rw [bVal_eq_two_d_div hK]
  have h1pd : 0 < 1 + dVal K := by linarith [dVal_nonneg K]
  field_simp [h1pd.ne']
  ring

theorem K_eq_of_bVal {K : ℝ} (hK : 1 ≤ K) :
    K = (2 - bVal K) / (2 * Real.sqrt (1 - bVal K)) := by
  have hD_pos : 0 < DVal K := DVal_pos hK
  have hsqrt : Real.sqrt (1 - bVal K) = (DVal K)⁻¹ := by
    rw [one_sub_bVal K, Real.sqrt_inv, Real.sqrt_sq hD_pos.le]
  rw [hsqrt, one_sub_bVal K |> fun h => show 2 - bVal K = 1 + (DVal K ^ 2)⁻¹ by linarith]
  have hD_ne : DVal K ≠ 0 := hD_pos.ne'
  have hprod : DVal K * (K - Real.sqrt (K ^ 2 - 1)) = 1 := by
    unfold DVal
    have hsq : Real.sqrt (K ^ 2 - 1) ^ 2 = K ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    nlinarith
  have hinvD : (DVal K)⁻¹ = K - Real.sqrt (K ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right hprod
  have hsum : DVal K + (DVal K)⁻¹ = 2 * K := by
    unfold DVal at hinvD ⊢; linarith
  field_simp [hD_ne]
  nlinarith

/-- Inverse formula: for any `b ∈ (0, 1)`, `K_of_b b = (2 - b) / (2 √(1 - b))` satisfies
`1 < K_of_b b` and `bVal (K_of_b b) = b`. -/
def KOfB (b : ℝ) : ℝ := (2 - b) / (2 * Real.sqrt (1 - b))

theorem one_lt_KOfB {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : 1 < KOfB b := by
  unfold KOfB
  have hs : 0 < Real.sqrt (1 - b) := Real.sqrt_pos.mpr (by linarith)
  rw [one_lt_div (by positivity)]
  have hsq : (2 * Real.sqrt (1 - b)) ^ 2 < (2 - b) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  nlinarith

theorem bVal_KOfB {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) : bVal (KOfB b) = b := by
  have hK : 1 < KOfB b := one_lt_KOfB hb0 hb1
  have hs : 0 < Real.sqrt (1 - b) := Real.sqrt_pos.mpr (by linarith)
  have hK2_sub : KOfB b ^ 2 - 1 = (b / (2 * Real.sqrt (1 - b))) ^ 2 := by
    unfold KOfB
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have h4 : (4 : ℝ) * (1 - b) ≠ 0 := by linarith
    field_simp [h4]
    ring
  have hsqrt_K : Real.sqrt (KOfB b ^ 2 - 1) = b / (2 * Real.sqrt (1 - b)) := by
    rw [hK2_sub, Real.sqrt_sq (by positivity)]
  have hD : DVal (KOfB b) = 1 / Real.sqrt (1 - b) := by
    unfold DVal
    rw [hsqrt_K, KOfB]
    field_simp [hs.ne']
    ring
  unfold bVal
  rw [hD, div_pow, one_pow, Real.sq_sqrt (by linarith), inv_div, div_one]
  ring

theorem bVal_strictMono : StrictMonoOn bVal (Set.Ici 1) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  have hK1 : 1 ≤ K₁ := hK₁
  have hK2 : 1 ≤ K₂ := hK₂
  have hD_lt : DVal K₁ < DVal K₂ := by
    unfold DVal
    have hsq : K₁ ^ 2 - 1 < K₂ ^ 2 - 1 := by nlinarith
    have hrt : Real.sqrt (K₁ ^ 2 - 1) < Real.sqrt (K₂ ^ 2 - 1) :=
      Real.sqrt_lt_sqrt (by nlinarith) hsq
    linarith
  have hD1_pos : 0 < DVal K₁ := DVal_pos hK1
  have hsq_lt : DVal K₁ ^ 2 < DVal K₂ ^ 2 := by nlinarith
  have hinv_lt : (DVal K₂ ^ 2)⁻¹ < (DVal K₁ ^ 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) hsq_lt
  unfold bVal
  linarith

/-- Section 7 asymptotic near `K = 1`: `b(1 + h) / (2 √(2 h)) → 1` as `h → 0⁺`. -/
theorem bVal_tendsto_near_one :
    Tendsto (fun h : ℝ => bVal (1 + h) / (2 * Real.sqrt (2 * h)))
      (𝓝[>] 0) (𝓝 1) := by
  have h_eq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      bVal (1 + h) / (2 * Real.sqrt (2 * h)) =
        Real.sqrt ((2 + h) / 2) / ((1 + h) * (1 + dVal (1 + h))) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hK : 1 ≤ 1 + h := by linarith
    have hK_pos : 0 < 1 + h := by linarith
    rw [bVal_eq_two_d_div hK]
    have hd_eq : dVal (1 + h) = Real.sqrt (2 * h) * Real.sqrt ((2 + h) / 2) / (1 + h) := by
      unfold dVal
      have h1 : 1 + h = Real.sqrt ((1 + h) ^ 2) := (Real.sqrt_sq hK_pos.le).symm
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * h)]
      conv_rhs => rw [h1]
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [hK_pos.ne']
      ring
    have h2h : Real.sqrt (2 * h) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1pd : 1 + dVal (1 + h) ≠ 0 := by linarith [dVal_nonneg (1 + h)]
    rw [hd_eq]
    field_simp [h2h, h1pd, hK_pos.ne']
  rw [tendsto_congr' h_eq]
  have hnum : Tendsto (fun h : ℝ => Real.sqrt ((2 + h) / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun h : ℝ => (2 + h) / 2) (𝓝 (0 : ℝ)) (𝓝 ((2 + 0) / 2)) :=
      (tendsto_const_nhds.add tendsto_id).div_const 2
    norm_num at h1
    have h2 : Tendsto (fun h : ℝ => Real.sqrt ((2 + h) / 2)) (𝓝 (0 : ℝ)) (𝓝 1) := by
      have := (Real.continuous_sqrt.tendsto 1).comp h1
      simpa [Function.comp_def] using this
    exact h2.mono_left nhdsWithin_le_nhds
  have hd0 : Tendsto (fun h : ℝ => dVal (1 + h)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ => 1 - ((1 + h) ^ 2)⁻¹) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hsq : Tendsto (fun h : ℝ => (1 + h) ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((1 + 0) ^ 2)) :=
        (tendsto_const_nhds.add tendsto_id).pow 2
      norm_num at hsq
      have := tendsto_const_nhds (x := (1 : ℝ)).sub (hsq.inv₀ one_ne_zero)
      norm_num at this
      exact this
    have h2 : Tendsto (fun h : ℝ => Real.sqrt (1 - ((1 + h) ^ 2)⁻¹)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def] using this
    exact h2.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun h : ℝ => (1 + h) * (1 + dVal (1 + h))) (𝓝[>] 0) (𝓝 1) := by
    have h1a : Tendsto (fun h : ℝ => 1 + h) (𝓝 (0 : ℝ)) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h1a
    have h1 : Tendsto (fun h : ℝ => 1 + h) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      h1a.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun h : ℝ => 1 + dVal (1 + h)) (𝓝[>] 0) (𝓝 1) := by
      have := tendsto_const_nhds (x := (1 : ℝ)).add hd0
      simpa using this
    simpa using h1.mul h2
  have hfin : Tendsto (fun h : ℝ => Real.sqrt ((2 + h) / 2) / ((1 + h) * (1 + dVal (1 + h))))
      (𝓝[>] 0) (𝓝 (1 / 1)) := hnum.div hden one_ne_zero
  rwa [div_one] at hfin

/-- Section 7 asymptotic as `K → ∞`: `4 K² (1 - b(K)) → 1`. -/
theorem one_sub_bVal_tendsto_atTop :
    Tendsto (fun K : ℝ => 4 * K ^ 2 * (1 - bVal K)) atTop (𝓝 1) := by
  have h_eq : ∀ᶠ K in atTop,
      4 * K ^ 2 * (1 - bVal K) = 4 / (1 + dVal K) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with K hK
    rw [one_sub_bVal K, DVal_eq_K_mul_one_add_d hK, mul_pow, mul_inv]
    have hK0 : K ≠ 0 := by linarith
    field_simp [hK0]
  rw [tendsto_congr' h_eq]
  have hd1 : Tendsto dVal atTop (𝓝 1) := by
    have hinv : Tendsto (fun K : ℝ => (K ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hsub : Tendsto (fun K : ℝ => 1 - (K ^ 2)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hinv
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hsub
    exact (by simpa [Function.comp_def] using hcomp :
      Tendsto (fun K : ℝ => Real.sqrt (1 - (K ^ 2)⁻¹)) atTop (𝓝 1))
  have hden : Tendsto (fun K : ℝ => (1 + dVal K) ^ 2) atTop (𝓝 4) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ)).add hd1).pow 2)
    norm_num at this
    exact this
  have hlim : Tendsto (fun K : ℝ => 4 / (1 + dVal K) ^ 2) atTop (𝓝 (4 / 4)) :=
    tendsto_const_nhds.div hden (by norm_num : (4 : ℝ) ≠ 0)
  norm_num at hlim
  exact hlim

end ExponentConstants

end ExactKreiss
