import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibreStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace FibrePairSum

variable {p : ℕ} [Fact p.Prime]

def combRows {A : Type} (a b c d : Witt p) (w : Matrix Bool A (Witt p)) : Matrix Bool A (Witt p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem planeShear_eq_combRows {A : Type} (t : Witt p) (w : Matrix Bool A (Witt p)) :
    planeShear t w = combRows 1 t 0 1 w := by
  funext α l
  cases α <;> simp [planeShear, shearRows, combRows]

theorem isFrame_combRows {A : Type} {w : Matrix Bool A (Witt p)} (hw : IsFrame w) {a b c d : Witt p}
    (h : IsUnit (a * d - b * c)) : IsFrame (combRows a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := JetTheory.Kb p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold IsFrame at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, combRows, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have k1 := key true
  have k2 := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at k1 k2
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * k2 - c.coeff 0 * k1
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * k1 - b.coeff 0 * k2
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → NameSampleSpace → ZMod (p ^ n)}

theorem point_shear (hξ : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) {M M' : Matrix Bool A (Witt p)}
    (hM : IsFrame M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : Witt p) (hαγ : α ≠ γ)
    (hlev : ∀ m, lev (fun i => a (α, i)) m ≤ lev (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.shear Z M a α γ 0 χ hαγ hZ hM (fun m => by simpa using hlev m)
  simpa only [pow_zero, one_mul] using this.symm

theorem point_unit (hξ : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) {M M' : Matrix Bool A (Witt p)}
    (hM : IsFrame M) (a : Bool × Fin n → ℝ≥0) (u : Bool → Witt p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u hZ hM hu

theorem lev_planeWeight (j : Fin n) (m : ℕ) :
    lev (fun i => planeWeight j (true, i)) m ≤ lev (fun i => planeWeight j (false, i)) m := by
  have hr : lev (fun i => planeWeight j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold lev planeWeight
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold lev planeWeight
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem point_planeShear (hξ : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) {w : Matrix Bool A (Witt p)}
    (hw : IsFrame w) (j : Fin n) {N N' : Witt p} (h : IsUnit (N' - N)) :
    ξ Z (planeShear N w) (planeWeight j) = ξ Z (combRows 1 N 1 N' w) (planeWeight j) := by
  set χ : Witt p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have hχu : IsUnit χ := h.unit⁻¹.isUnit
  rw [planeShear_eq_combRows]
  calc ξ Z (combRows 1 N 0 1 w) (planeWeight j) = ξ Z (combRows 1 N χ (χ * N') w) (planeWeight j) :=
        point_shear (M := combRows 1 N 0 1 w) hξ hZ (isFrame_combRows hw (by simp)) _ true false χ (by decide)
          (lev_planeWeight j) (by
            funext α l
            cases α
            · simp [combRows, Matrix.updateRow_apply]
            · simp [combRows, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (combRows 1 N 1 N' w) (planeWeight j) :=
        point_unit (M := combRows 1 N 1 N' w) hξ hZ (isFrame_combRows hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [hχu])
          (by
            funext α l
            cases α
            · simp [combRows]
            · simp [combRows]
              ring)

theorem point_swap (hξ : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) {w : Matrix Bool A (Witt p)}
    {N N' : Witt p} (hM : IsFrame (combRows 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (combRows 1 N' 1 N w) a = ξ Z (combRows 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (combRows 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩ (fun q => a (!q.1, q.2)) hZ hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (combRows 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id = combRows 1 N' 1 N w := by
    funext α l
    cases α <;> simp [combRows]
  rw [hsub]
  congr 1
  funext q
  simp

theorem planeWeight_add_swap (j : Fin n) :
    (planeWeight j + fun q => planeWeight j (!q.1, q.2)) = pairWeight j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [planeWeight, pairWeight, add_comm]

theorem point_pairWeight (hξ : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) {w : Matrix Bool A (Witt p)}
    (hw : IsFrame w) (j : Fin n) {N N' : Witt p} (h : IsUnit (N' - N)) (s : Witt p) :
    ξ Z (combRows 1 N 1 N' w) (pairWeight j) = ξ Z (planeShear s w) (pairWeight j) := by
  rw [planeShear_eq_combRows]
  calc ξ Z (combRows 1 N 1 N' w) (pairWeight j) = ξ Z (combRows 1 N 0 (N' - N) w) (pairWeight j) :=
        point_shear (M := combRows 1 N 1 N' w) hξ hZ (isFrame_combRows hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [combRows, Matrix.updateRow_apply]
            · simp [combRows, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (combRows 1 N 0 1 w) (pairWeight j) :=
        point_unit (M := combRows 1 N 0 1 w) hξ hZ (isFrame_combRows hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [combRows]
            · simp [combRows])
    _ = ξ Z (combRows 1 s 0 1 w) (pairWeight j) :=
        point_shear (M := combRows 1 N 0 1 w) hξ hZ (isFrame_combRows hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [combRows, Matrix.updateRow_apply]
              ring
            · simp [combRows, Matrix.updateRow_apply])

end FibrePairSum

open FibrePairSum in
theorem fibrePairSum : FibrePairSum := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s hZ hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : IsFrame (combRows 1 N 1 N' w) := isFrame_combRows hw (by convert h' using 1; ring)
  rw [point_planeShear hξ hZ hw j h', point_planeShear hξ hZ hw j h, point_swap hξ hZ hM, ← hξ.add Z _ _ _ hZ hM,
    planeWeight_add_swap, point_pairWeight hξ hZ hw j h' s]

end AbcNumberFields.DegreeFree.Continued.Curve
