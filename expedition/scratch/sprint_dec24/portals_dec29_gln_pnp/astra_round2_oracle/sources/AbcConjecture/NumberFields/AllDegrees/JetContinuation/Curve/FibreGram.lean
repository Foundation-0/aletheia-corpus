import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibreStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace FibreGram

variable {n : ℕ}

def gramForm (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * gram Bool n κ x y * b y

def unitWeight (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem gramForm_add_left (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    gramForm κ (a + a') b = gramForm κ a b + gramForm κ a' b := by
  simp only [gramForm, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem gramForm_add_right (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    gramForm κ a (b + b') = gramForm κ a b + gramForm κ a b' := by
  simp only [gramForm, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem gramForm_unitWeight (κ : ℝ) (q r : Bool × Fin n) :
    gramForm κ (unitWeight q) (unitWeight r) = gram Bool n κ q r := by
  simp only [gramForm, unitWeight, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem planeWeight_zero (h : 0 < n) : planeWeight (⟨0, h⟩ : Fin n) = unitWeight (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [planeWeight, unitWeight, Fin.ext_iff]

theorem planeWeight_succ {k : ℕ} (h : k + 1 < n) :
    planeWeight (⟨k + 1, h⟩ : Fin n) = unitWeight (false, ⟨k + 1, h⟩) + unitWeight (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [planeWeight, unitWeight, Fin.ext_iff]

theorem pairWeight_zero (h : 0 < n) :
    pairWeight (⟨0, h⟩ : Fin n) = unitWeight (false, ⟨0, h⟩) + unitWeight (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [pairWeight, unitWeight, Fin.ext_iff]

theorem pairWeight_succ {k : ℕ} (h : k + 1 < n) :
    pairWeight (⟨k + 1, h⟩ : Fin n) = (unitWeight (false, ⟨k + 1, h⟩) + unitWeight (true, ⟨k + 1, h⟩)) +
      (unitWeight (false, ⟨k, by omega⟩) + unitWeight (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [pairWeight, unitWeight, Fin.ext_iff]

end FibreGram

open FibreGram in
theorem fibreGram : FibreGram := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j hZ hw
  have key : ∀ a b, ip (ξ Z w a) (ξ Z w b) = gramForm κ a b := fun a b => hξ.gram Z w a b hZ hw
  rw [← coneInner_self, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [planeWeight_zero hj, pairWeight_zero hj]
    simp only [gramForm_add_left, gramForm_add_right, gramForm_unitWeight]
    simp [gram]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [planeWeight_succ hj, pairWeight_succ hj]
    simp only [gramForm_add_left, gramForm_add_right, gramForm_unitWeight]
    simp [gram]
    exact ⟨by ring, by ring, by ring⟩

end AbcNumberFields.DegreeFree.Continued.Curve
