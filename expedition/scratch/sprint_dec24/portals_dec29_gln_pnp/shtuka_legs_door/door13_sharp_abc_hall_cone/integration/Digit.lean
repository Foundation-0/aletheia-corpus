import UniversalCurvatureRigidity
import New.ModP.DigitProfile.DigitWeight

set_option autoImplicit false
noncomputable section
open Discrete CatZeroCone NumberField ModP ModP.DigitProfile FiltrationCone DigitHeight
open scoped NNReal RealInnerProductSpace

namespace Door13Digit
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)

def oneDigit (_ : Unit) : DigitProfile := DigitWeight.low 1 1

theorem oneCompact : IsCompactlySupported oneDigit :=
  DigitWeight.isCompactlySupported (fun _ : Unit => DigitWeight.low 1 1)

theorem oneEnergy : profileInner oneDigit oneDigit = 1 := by
  simp [profileInner, oneDigit, DigitWeight.logInner_low]

theorem constant_loses (a : Unit → DigitProfile) (v : Unit → 𝓞 F) :
    ‖X.digitPoint a (fun _ => v)‖^2 = 0 := by
  have hi : Independent (fun _ => v) (fun _ => v) :=
    ((DependsOnFinite.const v).independent_unit).mono .rfl (fun _ _ _ => rfl)
  rw [← inner_self]
  exact hi.inner_eq_zero dependsOnVar_digitPoint dependsOnVar_digitPoint

theorem zeroLimit (a : Unit → DigitProfile) :
    X.limitDigitFiltration a (fun _ => 0) = 0 := by
  have h := X.represents_limitDigitFiltration a 0 (uniform_pattern ∅)
  exact h.unique Ultralimit.Represents.zero (by intro i; simp)

theorem zeroDigits (V : SampleSpace → Unit → 𝓞 F) :
    X.digitPoint (fun _ : Unit => (DigitWeight.low 1 0 : DigitProfile)) V = 0 := by
  rw [DigitWeight.low_zero]
  exact X.digitPoint_zero

theorem endpoints :
    (∃ V : SampleSpace → Unit → 𝓞 F, DependsOnFinite V ∧
      ‖X.digitPoint oneDigit V‖^2 = 0 ∧ ¬ X.HasFullNorm oneDigit V) ∧
    (∃ W : SampleSpace → Unit → 𝓞 F, X.HasFullNorm oneDigit W ∧
      ‖X.digitPoint oneDigit W‖^2 = 1) := by
  constructor
  · refine ⟨fun _ => 0, DependsOnFinite.const _, constant_loses X _ _, fun h => ?_⟩
    have eq := h.norm_sq_eq.trans oneEnergy
    rw [constant_loses] at eq
    exact zero_ne_one eq
  · obtain ⟨W,_,hw,_⟩ := exists_independent_of_eventually
      (DependsOnFinite.const (0 : Unit → 𝓞 F)) (X.eventually_hasFullNorm oneCompact)
    exact ⟨W, hw, hw.norm_sq_eq.trans oneEnergy⟩

/-- Even a point of full energy can lose all of it under conditional projection. -/
theorem conditional_extremes :
    ∃ W : SampleSpace → Unit → 𝓞 F, X.HasFullNorm oneDigit W ∧
      ‖X.digitPoint oneDigit W‖^2 = 1 ∧
      condProj (fun _ => ()) (X.digitPoint oneDigit W) = 0 ∧
      condProj W (X.digitPoint oneDigit W) = X.digitPoint oneDigit W := by
  obtain ⟨W,h,eq⟩ := (endpoints X).2
  have dep : DependsOnVar (X.digitPoint oneDigit W) W := dependsOnVar_digitPoint
  exact ⟨W,h,eq,h.dependsOnFinite.independent_unit.condProj_eq_zero dep,dep.condProj_eq_self⟩

theorem oneSharp (c : ℝ) : (∀ V : SampleSpace → Unit → 𝓞 F, DependsOnFinite V →
    ‖X.digitPoint oneDigit V‖^2 ≤ c * profileInner oneDigit oneDigit) ↔ 1 ≤ c := by
  constructor
  · intro h
    obtain ⟨W,hw,eq⟩ := (endpoints X).2
    simpa [eq,oneEnergy] using h W hw.dependsOnFinite
  · intro h V _
    have le := (X.norm_digitPoint_sq_le (a := oneDigit) (V := V)).trans
      (X.norm_limitDigitFiltration_sq_le oneCompact)
    rw [oneEnergy] at le ⊢
    simpa using le.trans h

theorem realConeWitness : ∃ Y : FiltrationCone ℚ, ∃ V : SampleSpace → Unit → 𝓞 ℚ,
    DependsOnFinite V ∧ ‖Y.digitPoint oneDigit V‖^2 < profileInner oneDigit oneDigit := by
  obtain ⟨Y⟩ := (AdelicModel.nonempty ℚ).map FiltrationCone.mk
  obtain ⟨V,hv,h,_⟩ := (endpoints Y).1
  exact ⟨Y,V,hv,by rw [h,oneEnergy]; exact zero_lt_one⟩

variable {κ : Type} [Fintype κ] {a : κ → DigitProfile} {V : SampleSpace → κ → 𝓞 F}

theorem losses :
    profileInner a a - ‖X.digitPoint a V‖^2 =
    (profileInner a a - ‖X.limitDigitFiltration a V‖^2) +
      dist (X.limitDigitFiltration a V) (X.reduce (X.digitPoint a V)) ^ 2 := by
  rw [dist_sq_eq, X.inner_reduce_digitPoint, X.isConeEmbedding_reduce.norm_map]
  ring

theorem exactCriterion (ha : IsCompactlySupported a) (hV : DependsOnFinite V) :
    ‖X.digitPoint a V‖^2 = profileInner a a ↔ X.HasFullNorm a V :=
  ⟨fun e => (hasFullNorm_and_reduce_eq ha hV e.ge).1, fun h => h.norm_sq_eq⟩

#print axioms oneCompact
#print axioms oneEnergy
#print axioms constant_loses
#print axioms zeroLimit
#print axioms zeroDigits
#print axioms endpoints
#print axioms conditional_extremes
#print axioms oneSharp
#print axioms realConeWitness
#print axioms losses
#print axioms exactCriterion
#print axioms CurvatureRigidity.universal_curvature_rigidity
#print axioms CurvatureRigidity.height_rigidity
#print axioms CurvatureRigidity.tripod_ones
end Door13Digit
