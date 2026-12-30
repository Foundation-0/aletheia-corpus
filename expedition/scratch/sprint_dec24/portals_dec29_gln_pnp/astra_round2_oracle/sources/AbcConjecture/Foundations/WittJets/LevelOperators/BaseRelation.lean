module

public import AbcConjecture.Foundations.WittJets.LevelOperators.BaseRelationDepthZero
import AbcConjecture.Foundations.WittJets.LevelOperators.TwoPlanes.BaseRelation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

namespace ExactModuleSystem
open Classical in
def gam (a : ℕ) (u : AA p m) (D : ℕ) (t : Kb p) : ValuePreservingAut (Ω.Sub Unit) :=
  if h : t = 0 then 1 else ofUnit ((X.nl a).tor p D (Units.mk0 t h))⁻¹ * X.a (basisShear a u) *
    ofUnit ((X.nl a).tor p D (Units.mk0 t h))
theorem gam_zero (a : ℕ) (u : AA p m) (D : ℕ) : X.gam a u D 0 = 1 := dite_eq_left rfl
private theorem gam_unit (a : ℕ) (u : AA p m) (D : ℕ) (t : (Kb p)ˣ) :
    X.gam a u D t = ofUnit ((X.nl a).tor p D t)⁻¹ * X.a (basisShear a u) * ofUnit ((X.nl a).tor p D t) := by
  rw [gam, dite_eq_right t.ne_zero, Units.mk0_val]
theorem gam_zero_left (a D : ℕ) (t : Kb p) : X.gam a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.gam_zero a 0 D
  · rw [gam_unit, basisShear_zero, map_one, mul_one, map_inv, inv_mul_cancel]
theorem gam_add (a : ℕ) (u u' : AA p m) (D : ℕ) (t : Kb p) :
    X.gam a (u + u') D t = X.gam a u D t * X.gam a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [gam_zero, mul_one]
  · simp only [gam_unit, basisShear_add, map_mul, map_inv ofUnit]
    group
theorem tor_gam (a : ℕ) (u : AA p m) (D : ℕ) (r : (Kb p)ˣ) (t : Kb p) :
    ofUnit ((X.nl a).tor p D r)⁻¹ * X.gam a u D t * ofUnit ((X.nl a).tor p D r) = X.gam a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, gam_zero, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [gam_unit, map_mul, map_inv ofUnit]
    group
private theorem gam_smul (a : ℕ) (u : AA p m) (D : ℕ) (t : (Kb p)ˣ) {N : Sm p m} (h : IsAdmissibleModule N)
    (hN : Homog (Finsupp.single a 1) N) :
    X.gam a u D t • X.ζ N = ofUnit ((X.nl a).tor p D t)⁻¹ • X.ζ (mv (basisShear a u) N) := by
  rw [gam_unit, mul_smul, mul_smul, TwoPlanes.tor_fix (n := X.nl a) (X.weightedLevel_keeps_zeta_of_homog h hN), X.a_zeta _ h]
theorem gam_zeta (a : ℕ) (u : AA p m) (D : ℕ) (t : Kb p) {N : Sm p m} (h : IsAdmissibleModule N) (hN : N ≤ hyp 1 a) :
    X.gam a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [gam_zero, one_smul]
  · rw [X.gam_smul a u D t h (TwoPlanes.homog_of_le_hyp hN), TwoPlanes.mv_shear_of_le_hyperplane u hN]
    exact TwoPlanes.tor_inv_fix (X.weightedLevel_keeps_zeta_of_homog h (TwoPlanes.homog_of_le_hyp hN)) D t

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem gamma_smul_planeModule (D : ℕ) (t : (Kb p)ˣ) : X.gam a (eA b) D t • X.ζ (ph i a b 0) = X.phT i a b 1 D t ∧
    (X.gam a (eA b) D t)⁻¹ • X.ζ (ph i a b 0) = X.phT i a b (-1) D t := by
  have key : ∀ q, X.gam a (q • eA b) D t • X.ζ (ph i a b 0) = X.phT i a b q D t := fun q => by
    rw [X.gam_smul _ _ _ _ (.inl (TwoPlanes.planeModule_fg _ _ _ _)) (TwoPlanes.homog_planeModule_zero _), TwoPlanes.mv_shear_ph_eq_ph_add h, zero_add, phT]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← gam_add, add_neg_cancel, gam_zero_left]
private theorem torusPlaneModule_mul (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (Kb p)ˣ) :
    X.phT i a b s D (t * r) = ofUnit ((X.nl a).tor p D r)⁻¹ • X.phT i a b s D t := by
  simp only [phT, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem moduleWeightFixedProperty_planeModule {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) : X.ModuleWeightFixedProperty (Finsupp.single a 1) (ph i a b s) := TwoPlanes.moduleWeightFixedProperty_ph_of_isUnit X h hs
theorem baseRel : X.BaseRel i a b := TwoPlanes.baseRel X hi h
private theorem gam_rel_units (s t r : ι → (Kb p)ˣ) (hr : ∀ x, (s x : Kb p) + t x = r x) :
    Sim p (fun D x => ((X.gam a (eA b) D (t x))⁻¹ * X.gam a (eA b) D (r x) * (X.gam a (eA b) D (s x))⁻¹) •
      X.ζ (ph i a b 0)) fun _ _ => X.ζ (ph i a b 0) := by
  have one : ∀ x, ((s x / r x : (Kb p)ˣ) : Kb p) + (t x / r x : (Kb p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.baseRel hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => ofUnit ((X.nl a).tor p D (r x))⁻¹).smul fun D x => (X.gam a (eA b) D (t x))⁻¹
  refine (Sim.of_eq fun D x => ?_).trans (base.trans (.of_eq fun D x => ?_))
  · have e := X.torusPlaneModule_mul (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.gamma_smul_planeModule h D (s x)).2, e, X.gam_unit a _ D (r x), mul_smul, mul_smul, map_inv ofUnit,
      smul_inv_smul]
  · rw [← torusPlaneModule_mul, div_mul_cancel, ← (X.gamma_smul_planeModule h D (t x)).1, inv_smul_smul]
theorem gam_rel (s t : ι → Kb p) (hst : ∀ x, s x + t x ≠ 0) :
    Sim p (fun D x => ((X.gam a (eA b) D (t x))⁻¹ * X.gam a (eA b) D (s x + t x) * (X.gam a (eA b) D (s x))⁻¹) •
      X.ζ (ph i a b 0)) fun _ _ => X.ζ (ph i a b 0) := by
  refine Sim.of_cases (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases hJ : J
  · refine .of_eq fun D x => ?_
    rcases x.2.mpr hJ with e | e <;> simp [e, gam_zero]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => hJ (x.2.mp e)
    exact X.gam_rel_units hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end ExactModuleSystem

end AbcFoundations.WittJets
