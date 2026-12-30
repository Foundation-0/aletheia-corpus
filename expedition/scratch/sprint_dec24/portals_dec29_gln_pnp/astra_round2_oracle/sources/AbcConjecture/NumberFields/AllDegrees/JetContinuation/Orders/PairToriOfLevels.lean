import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.ActionStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace PairToriOfLevels

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def shiftMatrix (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem pairVars_eq_sum (Z X : NameSampleSpace → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    pairVars Z X z = fun α ω => ∑ β, ((shiftMatrix (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * pairVars Z X 0 β ω := by
  funext α ω
  cases α <;> simp [pairVars, shiftMatrix]
  ring

omit [Fact p.Prime] in
theorem unif_pairVars {Z X : NameSampleSpace → ZMod (p ^ n)} (h : Unif fun ω b => pairVars Z X 0 b ω) (z : ZMod (p ^ n)) :
    Unif fun ω b => pairVars Z X z b ω :=
  h.of_ker fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, pairVars, zero_mul, add_zero, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem isFrame_of_coeff {w : Matrix Unit Bool (Witt p)} (h : (w () false).coeff 0 ≠ 0) : IsFrame w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem isFrame_pairRow (y : Witt p) : IsFrame (pairRow y) :=
  isFrame_of_coeff (by simp [pairRow])

omit [NeZero p] in
theorem pairRow_mul_shift (r : ℤ) (s : Witt p) :
    pairRow s * (shiftMatrix r).map (Int.cast : ℤ → Witt p) = pairRow ((r : Witt p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, pairRow, shiftMatrix]
  ring

end PairToriOfLevels

open PairToriOfLevels in
theorem pairToriOfLevels : PairToriOfLevels := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have hUz := unif_pairVars hU z
  have pull : ∀ s, ξ (pairVars Z X z) (pairRow s) a = ξ (pairVars Z X 0) (pairRow ((z.val : Witt p) + s)) a := by
    intro s
    have e := hF.pull (pairVars Z X 0) (shiftMatrix (z.val : ℤ)) (pairRow s) a hU
      (by rw [pairVars_eq_sum Z X z] at hUz; exact hUz) (isFrame_pairRow s)
    rw [← pairVars_eq_sum, pairRow_mul_shift] at e
    simpa using e
  have hframe : IsFrame (scaleColumn false t (pairRow (y - (z.val : Witt p)))) :=
    isFrame_of_coeff (by simp [scaleColumn, pairRow])
  have e1 : ξ (pairVars Z X 0) (pairRow y) a = ξ (pairVars Z X z) (pairRow (y - (z.val : Witt p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (pairVars Z X 0) (pairRow ((z.val : Witt p) + WittVector.teichmuller p ((t⁻¹ : (Kb p)ˣ) : Kb p) *
      (y - (z.val : Witt p)))) a = ξ (pairVars Z X z) (scaleColumn false t (pairRow (y - (z.val : Witt p)))) a := by
    rw [← pull, ← hF.unit (pairVars Z X z) _ a (fun _ => WittVector.teichmuller p ((t⁻¹ : (Kb p)ˣ) : Kb p)) hUz hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [scaleColumn, pairRow, ← mul_assoc, ← map_mul]
    · simp [scaleColumn, pairRow]
  have h := (hL z).2 _ a t (isFrame_pairRow (y - (z.val : Witt p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end AbcNumberFields.DegreeFree.Continued
