import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.ShearedRelationNorms

open MvPolynomial IsogenyEstimate.G IsogenyEstimate.E

lemma sVars_eq_below (z : ℕ) (w : Fin 10) (h : w.val + 1 = z) : sVars z = below w := by
  apply Finset.ext; intro i
  simp only [sVars, below, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

lemma aeval_shearInv {Kf : Type} [Field Kf] (η : Fin 10 → Kf) (w : Fin 10) (c : Fin 10 → ℕ)
    (j : Fin 10) :
    aeval η (shearInv w c j) = if j < w then η j - (c j : Kf) * η w else η j := by
  unfold shearInv
  split_ifs <;> simp

lemma deriv_combo_apply {Kf : Type} [Field Kf] [CharZero Kf] (d0 : Derivation ℚ Kf Kf) (s : Finset (Fin 10))
    (a : Fin 10 → Kf) (d : Fin 10 → Derivation ℚ Kf Kf) (x : Kf) :
    (d0 + ∑ i ∈ s, a i • d i) x = d0 x + ∑ i ∈ s, a i * d i x := by
  classical
  rw [Derivation.add_apply]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

end IsogenyEstimate.X.ShearedRelationNorms

namespace IsogenyEstimate.X

open MvPolynomial IsogenyEstimate.G IsogenyEstimate.E

theorem X0c_of_E1a_E1b_E6a (h1a : E1a) (h1b : E1b) (h6a : E6a) : X0c := by
  intro F _ _ z δ ξ m Kf _ _ η hG w hw l d hd hex N0 hvars hdeg
  classical
  have hsb := ShearedRelationNorms.sVars_eq_below z w hw
  have hN0 : N0 ≠ 0 := by
    rintro rfl; simp at hdeg
  have hpre : d w l ≠ 0 ∨ ∃ i, i < w ∧ d i l ≠ 0 := by
    obtain ⟨i, hi, hil⟩ := hex
    by_cases hiw : i = w
    · left; rw [← hiw]; exact hil
    · right
      refine ⟨i, ?_, hil⟩
      rcases lt_or_gt_of_ne hiw with h | h
      · exact h
      · exfalso; rw [Fin.lt_def] at h; omega
  obtain ⟨c, hcb, hc0, hne, hlead⟩ :=
    h1a 10 w N0 hN0 (hsb ▸ hvars) Kf (d w l) (fun i => d i l) hpre
  refine ⟨c, hcb, hc0, ⟨hlead, ?_⟩, ?_⟩
  · rw [(h1b 10 w c (N0.totalDegree + 1) hcb N0).1]; exact hdeg
  intro d' hd'
  set s : Finset (Fin 10) := Finset.univ.filter (fun i => i < w) with hs
  set D : Derivation ℚ Kf Kf := d w + ∑ i ∈ s, (c i : Kf) • d i with hD
  have hwz : w.val < z := by omega
  have hd'w : d' (η w) = 1 := by
    have := hd' w hwz
    dsimp only at this
    rw [ShearedRelationNorms.aeval_shearInv, if_neg (lt_irrefl w), if_pos rfl] at this
    exact this
  have hagree : ∀ j : Fin 10, j.val < z → d' (η j) = D (η j) := by
    intro j hj
    rw [hD, ShearedRelationNorms.deriv_combo_apply]
    by_cases hjw : j = w
    · subst hjw
      rw [hd'w, hd j hj j hj, if_pos rfl]
      rw [Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [hs, Finset.mem_filter] at hi
      rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (ne_of_gt hi.2), mul_zero]
    · have hjlt : j < w := by
        rcases lt_or_gt_of_ne hjw with h | h
        · exact h
        · exfalso; rw [Fin.lt_def] at h; omega
      have h1 := hd' j hj
      dsimp only at h1
      rw [ShearedRelationNorms.aeval_shearInv, if_pos hjlt, if_neg hjw, map_sub, Derivation.leibniz,
        hd'w, smul_eq_mul, mul_one] at h1
      have hcj : d' ((c j : Kf)) = 0 := by
        have : ((c j : Kf)) = algebraMap ℚ Kf (c j : ℚ) := by simp
        rw [this, Derivation.map_algebraMap]
      rw [hcj, smul_zero, add_zero, sub_eq_zero] at h1
      rw [h1, hd w hwz j hj, if_neg hjw, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [hd j hj j hj, if_pos rfl, mul_one]
      · intro i hi hij
        rw [hs, Finset.mem_filter] at hi
        rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (Ne.symm hij), mul_zero]
      · intro hj'; exfalso; apply hj'; rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hjlt⟩
  have hE : IsDual z η (d w + (d' - D)) w := by
    intro j hj
    rw [Derivation.add_apply, Derivation.sub_apply, hagree j hj, sub_self, add_zero]
    exact hd w hwz j hj
  obtain ⟨d0, _, huniq⟩ := h6a F Kf z δ ξ m η hG w hwz
  have e1 := huniq _ hE
  have e2 := huniq _ (hd w hwz)
  have hdD : d' = D := by
    have : d w + (d' - D) = d w := e1.trans e2.symm
    have h0 : d' - D = 0 := by
      have := congrArg (fun e => e - d w) this
      simpa using this
    exact sub_eq_zero.mp h0
  rw [hdD, hD, ShearedRelationNorms.deriv_combo_apply]
  convert hne using 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end IsogenyEstimate.X
