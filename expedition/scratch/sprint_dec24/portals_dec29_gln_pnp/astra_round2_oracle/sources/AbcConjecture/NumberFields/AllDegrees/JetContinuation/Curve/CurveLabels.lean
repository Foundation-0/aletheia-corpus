import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibreStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace CurveLabels

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem isFrame_planeShear {A : Type} (t : Witt p) {w : Matrix Bool A (Witt p)} (hw : IsFrame w) :
    IsFrame (planeShear t w) := by
  unfold IsFrame at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (planeShear t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [planeShear, shearRows, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have sol := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := sol false
  have h1 := sol true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem lev_planeWeight_false {n : ℕ} (j : Fin n) (l : ℕ) :
    lev (fun i => planeWeight j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold lev planeWeight
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem lev_planeWeight_true {n : ℕ} (j : Fin n) (l : ℕ) :
    lev (fun i => planeWeight j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold lev planeWeight
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have hne : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [hne]

theorem interlace_planeWeight {n : ℕ} (j : Fin n) :
    Interlace (fun i => planeWeight j (false, i)) fun i => planeWeight j (true, i) := by
  intro l
  rw [lev_planeWeight_false, lev_planeWeight_false, lev_planeWeight_true]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem mass_planeWeight_sub {n : ℕ} (j : Fin n) (κ : ℝ) :
    Heights.mass n κ (fun i => planeWeight j (false, i)) - Heights.mass n κ (fun i => planeWeight j (true, i)) = κ := by
  have hX : Heights.mass n κ (fun i => planeWeight j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold Heights.mass planeWeight
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : Heights.mass n κ (fun i => planeWeight j (true, i)) = (j : ℕ) * κ := by
    unfold Heights.mass planeWeight
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have hne : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [hne]
  rw [hX, hY]; ring

theorem nrm_planeWeight_eq {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}
    (hR : IsFrameRule ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n))
    {w w' : Matrix Bool A (Witt p)} (j : Fin n) (hZ : Unif (fun ω α => Z α ω)) (hw : IsFrame w) (hw' : IsFrame w') :
    nrm (ξ Z w (planeWeight j)) = nrm (ξ Z w' (planeWeight j)) := by
  have h := hR.gram Z w (planeWeight j) (planeWeight j) hZ hw
  have h' := hR.gram Z w' (planeWeight j) (planeWeight j) hZ hw'
  rw [ConeCalculus.cone_inner_self_eq_norm_sq] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ConeCalculus.nrm_nonneg _) (ConeCalculus.nrm_nonneg _) two_ne_zero).1 h

theorem dist_smul_self {X : Type*} [MetricSpace X] [HCone X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * nrm x := by
  have h := HCone.dist_ray c 1 x
  rw [one_smul] at h
  rw [h, HCone.nrm, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end CurveLabels

open CurveLabels in
theorem curveLabels : CurveLabels := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s hZ hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (planeWeight j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (planeShear (N v : Witt p) w) (planeWeight j)) s hZ hw inj
    (fun _ => interlace_planeWeight j) hN hs
  have norms : ∀ t : Witt p, nrm (ξ Z (planeShear t w) (planeWeight j)) = nrm (ξ Z w (planeWeight j)) :=
    fun t => nrm_planeWeight_eq hR Z j hZ (isFrame_planeShear t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, mass_planeWeight_sub]
  change _ = ∑ v, nrm (ξ Z w (planeWeight j)) * (nrm (ξ Z w (planeWeight j)) -
    dist (c v • ξ Z (planeShear (N v : Witt p) w) (planeWeight j)) (ξ Z (planeShear (N v : Witt p) w) (planeWeight j))) - κ
  simp only [dist_smul_self (hc _), norms, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end AbcNumberFields.DegreeFree.Continued.Curve
