import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibreStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace FibreLawOfParts

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem planeShear_coeff_zero (t : Witt p) (w : Matrix Bool A (Witt p)) (α : Bool) (l : A) :
    (planeShear t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [planeShear, shearRows, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem isFrame_planeShear (t : Witt p) {w : Matrix Bool A (Witt p)} (hw : IsFrame w) :
    IsFrame (planeShear t w) := by
  unfold IsFrame at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, planeShear_coeff_zero] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem isUnit_intCast_sub {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : Witt p) - (b : Witt p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (JetTheory.Kb p) (a : ZMod p) = algebraMap (ZMod p) (JetTheory.Kb p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (JetTheory.Kb p)).injective e'

end FibreLawOfParts

open FibreLawOfParts

theorem fibreLawOfParts_holds : FibreLawOfParts := by
  intro hPairStatement hGram hCone hCurveProperty hStrong p _ _ W n ζ ξ κ _ _ _ _ hFR hCL A _ _ Z w j k N c s hZ hw hinj hunit
    hc0 hc1 hcle
  show dist (hS p (fun v => ptK (N v : ZMod p)) (fun v => c v • ξ Z (planeShear (N v : Witt p) w) (planeWeight j))
      (residuePoint s)) ((∑ v, c v) • ξ Z (planeShear s w) (planeWeight j)) ≤ √(2 * κ)
  have hframe : ∀ t : Witt p, IsFrame (planeShear t w) := fun t => isFrame_planeShear t hw
  have hnrm : ∀ v, nrm (ξ Z (planeShear (N v : Witt p) w) (planeWeight j)) =
      nrm (ξ Z (planeShear s w) (planeWeight j)) := by
    intro v
    have h1 := (hGram p W n ζ ξ κ hFR Z (planeShear (N v : Witt p) w) j hZ (hframe _)).1
    have h2 := (hGram p W n ζ ξ κ hFR Z (planeShear s w) j hZ (hframe s)).1
    exact (pow_left_inj₀ (HCone.nrm_nonneg _) (HCone.nrm_nonneg _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, g3⟩ := hGram p W n ζ ξ κ hFR Z (planeShear s w) j hZ (hframe s)
  have hne : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have hpair := hPairStatement p W n ζ ξ κ hFR Z w j (N 0) (N 1) s hZ hw (isUnit_intCast_sub hne)
  have hstrong := hStrong p W k N (fun v => c v • ξ Z (planeShear (N v : Witt p) w) (planeWeight j)) s hinj
  simp only [hc0, hc1, one_smul, hpair, HCone.nrm_smul, hnrm] at hstrong
  rw [← Finset.sum_mul] at hstrong
  have hcurve := hCurveProperty p W n ζ ξ κ hFR hCL Z w j (k + 2) N c s hZ hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have hsumR : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [hsumR] at hcurve
  rw [hsum]
  exact hCone p W _ _ _ _ κ hcurve (by exact_mod_cast hstrong) g2 g3

end AbcNumberFields.DegreeFree.Continued.Curve
