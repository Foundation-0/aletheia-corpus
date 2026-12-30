import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcNumberFields.DegreeFree

namespace UnitOf

variable {p : ℕ} [Fact p.Prime]

theorem p_dvd_of_coeff_zero {x : Witt p} (hx : x.coeff 0 = 0) : (p : Witt p) ∣ x := by
  have hker : x ∈ RingHom.ker (WittVector.constantCoeff : Witt p →+* JetTheory.Kb p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at hker

def residueUnit {u : Witt p} (hu : IsUnit u) : (JetTheory.Kb p)ˣ :=
  (hu.map (WittVector.constantCoeff : Witt p →+* JetTheory.Kb p)).unit

theorem residueUnit_val {u : Witt p} (hu : IsUnit u) : (residueUnit hu : JetTheory.Kb p) = u.coeff 0 := by
  simp [residueUnit, WittVector.constantCoeff_apply]

def oneUnit {u : Witt p} (hu : IsUnit u) : Witt p :=
  WittVector.teichmuller p (((residueUnit hu)⁻¹ : (JetTheory.Kb p)ˣ) : JetTheory.Kb p) * u

theorem teichmuller_mul_oneUnit {u : Witt p} (hu : IsUnit u) :
    WittVector.teichmuller p (residueUnit hu : JetTheory.Kb p) * oneUnit hu = u := by
  rw [oneUnit, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem oneUnit_coeff_zero {u : Witt p} (hu : IsUnit u) : (oneUnit hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, oneUnit, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← residueUnit_val hu, Units.inv_mul]

theorem p_dvd_oneUnit_sub_one {u : Witt p} (hu : IsUnit u) : (p : Witt p) ∣ oneUnit hu - 1 := by
  apply p_dvd_of_coeff_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, oneUnit_coeff_zero, sub_self]

theorem isUnit_oneUnit {u : Witt p} (hu : IsUnit u) : IsUnit (oneUnit hu) :=
  ((residueUnit hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem isFrame_diagonal_mul {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → Witt p}
    (hv : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (Witt p)} (hw : IsFrame w) : IsFrame (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, hv, one_mul,
      WittVector.constantCoeff_apply]
  unfold IsFrame
  rw [hrows]
  exact hw

end UnitOf

open UnitOf in
theorem unitOf : UnitOf := by
  intro hNL hRow hTeich hOne p _ _ W n ζ ξ κ hn hp2 hex htor hT A σ _ _ _ Z w a u hZ hw hu
  classical
  set t : σ → (JetTheory.Kb p)ˣ := fun α => residueUnit (hu α)
  set v : σ → Witt p := fun α => oneUnit (hu α)
  have hmat : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : JetTheory.Kb p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, teichmuller_mul_oneUnit]
  have hdetT : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : JetTheory.Kb p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have hdetV : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => isUnit_oneUnit (hu α)
  rw [hmat, hRow hNL p W n ζ ξ κ hn hp2 hex htor hT _ a hdetT
      (fun E hE => hTeich hNL p W n ζ ξ κ hn hp2 hex htor hT E a t hE) Z _ hZ
      (isFrame_diagonal_mul (fun α => oneUnit_coeff_zero (hu α)) hw),
    hRow hNL p W n ζ ξ κ hn hp2 hex htor hT _ a hdetV
      (fun E hE => hOne hNL p W n ζ ξ κ hn hp2 hex htor hT E a v hE fun α => p_dvd_oneUnit_sub_one (hu α)) Z w hZ hw]

end AbcNumberFields.DegreeFree.Continued.Frames
