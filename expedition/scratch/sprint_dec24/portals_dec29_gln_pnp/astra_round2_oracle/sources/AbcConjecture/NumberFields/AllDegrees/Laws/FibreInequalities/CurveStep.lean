import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.ContactStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreFinite
import AbcConjecture.NumberFields.Effective.Fiber.Steps
import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace CurveStepOf

theorem norm_center_fibre_sq (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) {p : A.F × A.F} (hp : E.Off p) :
    nrm (E.fib p).ctr ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.RR), FiniteLengthSystem.lg (E.Gam (e + 1)) -
        (2 * E.RR + 1) * ∑ v, (E.z v).mean - E.RR * (E.RR + 1) * A.M.mass - (∑ v, (E.z v).mean) ^ 2 := by
  have a := HarderNarasimhan.Data.sum_length_sections E.toData hp.1
  have b := HarderNarasimhan.Data.mean_fib E.toData hp.1
  rw [HarderNarasimhan.Data.hnCurve_fiber_of_off E.toData hp] at a b
  have hm : mass (A.M.Sub Unit) = 1 := A.mass
  rw [Fil.norm_centered_sq hm, b]
  linarith

theorem norm_centre_fibre_eq (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) {p p' : A.F × A.F} (hp : E.Off p) (hp' : E.Off p') :
    nrm (E.fib p).ctr = nrm (E.fib p').ctr := by
  rw [← Real.sqrt_sq (nrm_nonneg (E.fib p).ctr), ← Real.sqrt_sq (nrm_nonneg (E.fib p').ctr),
    norm_center_fibre_sq A E hp, norm_center_fibre_sq A E hp']

end CurveStepOf

open CurveStepOf in
theorem curveStep_of (hSum : CurveB.TorsionSum) (hCon : CurveB.ContactFibre) : CurveStep := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hRR : C.E.RR = k * R := by simp [HarderNarasimhan.Data.RR, C.range]
  have hs0 : ∀ v, (0 : A.O) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have off0 : C.E.Off (0, 1) := by simpa using CurveA.FiberObject.off C hs0
  have fin0 : A.Fin' (C.E.fib (0, 1)) := by simpa [Host.Curve.fib] using CurveA.FiberObject.fin C hs0
  have int0 : HarderNarasimhan.IsIntegerLabel (C.E.fib (0, 1)) (k * R) := by simpa [Host.Curve.fib] using CurveA.FiberObject.intLab C hs0
  refine ⟨CurveB.tauZero A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (hSum A C.E off0 s).trans ?_
    have hD := A.D_nonneg fin0
    have hlog : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [curveMargin, C.lab, hRR, C.H_eq]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) hlog]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have upos : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have hsu : ∀ v, (((q : ℕ) ^ m : ℕ) : A.O) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have offu : C.E.Off ((u : A.F), 1) := by simpa [hu] using CurveA.FiberObject.off C hsu
  have e0 : C.fib 0 = C.E.fib (0, 1) := by simp [Host.Curve.fib]
  have e1 : C.fib ((q : ℕ) ^ m) = C.E.fib ((u : A.F), 1) := by simp [Host.Curve.fib, hu]
  obtain ⟨z', fz, iz, -, dz⟩ := A.exists_round_smul fin0 (HarderNarasimhan.IsIntegerLabel.within int0) ((k : ℝ≥0)⁻¹)
  have iz' : HarderNarasimhan.IsIntegerLabel z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at iz
  have G := hCon A C.E q off0 upos.ne' offu fz iz'
  rw [hvu] at G
  push_cast at G
  have ct := HarderNarasimhan.ct A.mass C.E.toData hk 1 (by simp) (by simpa using off0) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) iz'
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at ct
  have hm : mass (A.M.Sub Unit) = 1 := A.mass
  have short := Fil.dist_centered_le₂ hm z' ((k : ℝ≥0)⁻¹ • C.E.fib (0, 1))
  rw [Fil.centering_smul] at short
  have Y0 : 0 ≤ nrm (C.E.fib (0, 1)).ctr := nrm_nonneg _
  have hQ : nrm (C.E.fib (0, 1)).ctr ^ 2 / k - 2 * nrm (C.E.fib (0, 1)).ctr ≤
      (C.E.h A.mass).conInt 1 z' (R + 1) - z'.mean * ∑ v, (C.E.z v).mean := by
    nlinarith [ct, mul_le_mul_of_nonneg_right (short.trans dz) Y0]
  have hb : ((m : ℝ≥0) : ℝ) * ((nrm (C.E.fib (0, 1)).ctr / k) ^ 2 - 2 * (nrm (C.E.fib (0, 1)).ctr / k)) -
      2 * ((R : ℝ) + 1) * CurveB.tauZero A C.E q / k ≤
      (A.pl q).b ((k : ℝ≥0)⁻¹ • C.E.fib ((u : A.F), 1)) ((A.pl q).nu ((m : ℝ≥0) • z')) := by
    have h := (A.pl q).b_smul (k : ℝ≥0)⁻¹ 0 (C.E.fib ((u : A.F), 1)) ((A.pl q).nu ((m : ℝ≥0) • z'))
    rw [Fil.addConst_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * CurveB.tauZero A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hX0 : nrm ((k : ℝ≥0)⁻¹ • C.E.fib (0, 1)).ctr = nrm (C.E.fib (0, 1)).ctr / k := by
    rw [Fil.centering_smul, HCone.nrm_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : nrm ((k : ℝ≥0)⁻¹ • C.E.fib ((u : A.F), 1)).ctr = nrm (C.E.fib (0, 1)).ctr / k := by
    rw [Fil.centering_smul, HCone.nrm_smul, norm_centre_fibre_eq A C.E offu off0, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : nrm (C.E.fib (0, 1)).ctr / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := TwistBound.norm_ctr_le_of_mesh hm (Nat.cast_nonneg _) (mesh_iff_intLab.2 int0)
    push_cast at h
    linarith
  have step := AbcNumberFields.E.Fiber.FiberCurveBound.StepFib.geo (A.pl q) _ _ z' (m : ℝ≥0) _ _ hX0 hX1 dz hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hin : (m : ℝ) ^ 2 * (8 * (nrm (C.E.fib (0, 1)).ctr / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * CurveB.tauZero A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * CurveB.tauZero A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (nrm (C.E.fib (0, 1)).ctr / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * CurveB.tauZero A C.E q / k) =
        4 * m * (R + 1) * CurveB.tauZero A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt hin]

end AbcNumberFields.DegreeFree.Laws
