import AbelianVarieties.EffectiveTheta.Siegel.CosetSums
import AbelianVarieties.EffectiveTheta.Siegel.Dominance

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {M : ℕ}

private theorem five_le (hM : siegelLevel g ≤ M) : 5 ≤ M := by
  have h₁ : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
  have h₂ := Nat.factorial_pos (g + 2)
  unfold siegelLevel at hM
  nlinarith

private theorem exp_mul_lt (hM : siegelLevel g ≤ M) : Real.exp (-((g + 2) * M)) * (6 * M ^ 2) < 1 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast five_le hM
  have h₁ := Real.pow_div_factorial_le_exp (2 * M : ℝ) (by positivity) 3
  have h₂ : Real.exp (2 * M) ≤ Real.exp ((g + 2) * M) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  norm_num [Nat.factorial] at h₁
  nlinarith [mul_pos (show (0 : ℝ) < M ^ 2 by positivity) (show (0 : ℝ) < 2 * M - 9 by linarith)]

private theorem exp_lt_half (hM : siegelLevel g ≤ M) : Real.exp (-((g + 2) * M)) < 1 / 2 := by
  have m : (5 : ℝ) ≤ M := by exact_mod_cast five_le hM
  have := exp_mul_lt hM
  nlinarith [Real.exp_pos (-((g + 2 : ℝ) * M)), mul_self_nonneg (M - 5 : ℝ),
    mul_pos (Real.exp_pos (-((g + 2 : ℝ) * M))) (show (0 : ℝ) < 6 * M ^ 2 - 2 by nlinarith)]

private theorem moment_one (h : Ω.IsSymm) (a : V (Fin g)) : (moment Ω a fun _ => 1) = ThetaSeriesValue Ω a :=
  (jet_eq_moment a none).symm.trans (jet_none h a)

private theorem Reduced.norm_weight_sub_le (h : Reduced Ω) (hM : siegelLevel g ≤ M) {p : (Fin g → ℝ) → ℂ} (hp : IsWeight p)
    {c : ℂ} (k : ∀ b : ThetaIndex (Fin g) M, moment Ω (pt b) p = c * moment Ω (pt b) fun _ => 1) {m : Fin g → ℤ}
    (hm : ∀ i, |m i| ≤ 2) : ‖p (fun i => m i / M) - c‖ ≤ Real.exp (-((g + 2) * M)) * (1 + ‖c‖) := by
  have m5 := five_le hM
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by omega]
  obtain ⟨u, -, hu⟩ := exists_isolate (N := M) (by omega) (0 : V (Fin g)) m
  have one : IsWeight fun _ : Fin g → ℝ => 1 := isWeight_elim none
  have e₁ := hu Ω _ p h.above hp
  have e₂ := hu Ω _ _ h.above one
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at e₁ e₂
  have hv (i) : |(m i : ℝ) / M| ≤ 2 / M := by
    rw [abs_div, abs_of_pos m0]
    gcongr
    exact_mod_cast hm i
  have b₁ := h.norm_cosetSum_sub_le hM hv hp 0
  have b₂ := h.norm_cosetSum_sub_le hM hv one 0
  have e : cosetSum M Ω 0 (fun i => m i / M) p = c * cosetSum M Ω 0 (fun i => m i / M) fun _ => 1 := by
    rw [← e₁, ← e₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [k, mul_left_comm]
  have G0 : 0 < ‖gaussian Ω 0 fun i => m i / M‖ := norm_pos_iff.2 (ex_ne_zero₂ _)
  rw [e] at b₁
  generalize cosetSum M Ω 0 (fun i => m i / M) (fun _ => 1) = S at b₁ b₂
  generalize (gaussian Ω 0 fun i => m i / M) = G at b₁ b₂ G0
  refine le_of_mul_le_mul_right ?_ G0
  calc _ = ‖c * (S - 1 * G) - (c * S - p (fun i => m i / M) * G)‖ := by
        rw [← norm_mul]
        congr 1
        ring
    _ ≤ ‖c‖ * (Real.exp (-((g + 2) * M)) * ‖G‖) + Real.exp (-((g + 2) * M)) * ‖G‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ b₁)
        rw [norm_mul]
        gcongr
    _ = _ := by ring

private theorem Reduced.norm_lt_one (h : Reduced Ω) (hM : siegelLevel g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) (d : ∀ i j, ‖D i j‖ ≤ 1) {c : ℂ} (k : ∀ b : ThetaIndex (Fin g) M,
      moment Ω (pt b) (fun x => cx x ⬝ᵥ D *ᵥ cx x) = c * moment Ω (pt b) fun _ => 1) (i j : Fin g) : ‖D i j‖ < 1 := by
  have m0 : (0 : ℝ) < M := by positivity [show 0 < M by have := five_le hM; omega]
  have hδ := exp_lt_half hM
  have hδ' := exp_mul_lt hM
  have δ0 := Real.exp_pos (-((g + 2 : ℝ) * M))
  have key := fun m => h.norm_weight_sub_le hM (isWeight_form d) k (m := m)
  generalize Real.exp (-((g + 2 : ℝ) * M)) = δ at hδ hδ' δ0 key
  have c0 : ‖c‖ ≤ δ * (1 + ‖c‖) := by simpa [cx, dotProduct] using key 0 (by simp)
  have c1 : ‖c‖ ≤ 1 := by nlinarith [norm_nonneg c]
  have bound (m : Fin g → ℤ) (hm : ∀ i, |m i| ≤ 2) :
      ‖(fun i => (m i : ℂ)) ⬝ᵥ D *ᵥ fun i => (m i : ℂ)‖ ≤ 4 * δ * M ^ 2 := by
    have e : cx (fun i => (m i : ℝ) / M) = (M : ℂ)⁻¹ • fun i => (m i : ℂ) := by
      funext i
      simp [cx, div_eq_inv_mul]
    have := (norm_le_norm_sub_add _ c).trans (add_le_add (key m hm) c0)
    rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, norm_smul, norm_smul, norm_inv, norm_natCast,
      inv_mul_le_iff₀ m0, inv_mul_le_iff₀ m0] at this
    refine this.trans ?_
    nlinarith [mul_nonneg (mul_pos δ0 (pow_pos m0 2)).le (sub_nonneg.2 c1)]
  have cast (l : Fin g) : (fun i => ((Pi.single l 1 : Fin g → ℤ) i : ℂ)) = Pi.single l 1 := by
    funext i
    simp [Pi.single_apply]
  have small (l i : Fin g) : |(Pi.single l 1 : Fin g → ℤ) i| ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have diag (l : Fin g) : ‖D l l‖ ≤ 4 * δ * M ^ 2 := by
    simpa [cast] using bound (Pi.single l 1) fun i => (small l i).trans one_le_two
  have off : ‖D i i + D j j + 2 * D i j‖ ≤ 4 * δ * M ^ 2 := by
    have := bound (Pi.single i 1 + Pi.single j 1) fun l =>
      (abs_add_le _ _).trans ((add_le_add (small i l) (small j l)).trans_eq one_add_one_eq_two)
    have e : (fun l => ((Pi.single i 1 + Pi.single j 1 : Fin g → ℤ) l : ℂ)) = Pi.single i 1 + Pi.single j 1 := by
      rw [← cast, ← cast]
      funext l
      simp
    rw [e] at this
    convert this using 2
    simp [mulVec_add, hD.apply i j]
    ring
  have two : ‖2 * D i j‖ ≤ ‖D i i + D j j + 2 * D i j‖ + ‖D i i‖ + ‖D j j‖ := by
    refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _))
    congr 1
    ring
  rw [norm_mul, Complex.norm_ofNat] at two
  linarith [diag i, diag j]

theorem Reduced.exists_half_le (h : Reduced Ω) (hM : siegelLevel g ≤ M) :
    ∃ b : ThetaIndex (Fin g) M, 1 / 2 ≤ ‖ThetaSeriesValue Ω (pt b)‖ := by
  by_contra! n
  have m5 := five_le hM
  obtain ⟨u, u1, hu⟩ := exists_isolate (N := M) (by omega) (0 : V (Fin g)) 0
  have one : IsWeight fun _ : Fin g → ℝ => 1 := isWeight_elim none
  have e := hu Ω _ _ h.above one
  have b := h.norm_cosetSum_sub_le hM (v := fun _ => 0) (fun _ => by rw [abs_zero]; positivity) one 0
  have G : gaussian Ω 0 (fun _ => 0) = 1 := by simp [gaussian, cx, dotProduct, ex_zero₂]
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero, zero_div, moment_one h.symm] at e
  rw [← e, G, mul_one, norm_one, mul_one] at b
  have s : ‖∑ b, u b * ThetaSeriesValue Ω (pt b)‖ ≤ (∑ b, ‖u b‖) * (1 / 2) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b _ => ?_
    rw [norm_mul]
    gcongr
    exact (n b).le
  have t := norm_sub_norm_le 1 (∑ b, u b * ThetaSeriesValue Ω (pt b))
  rw [norm_one, norm_sub_rev] at t
  linarith [exp_lt_half hM]

theorem Reduced.eq_zero_of_moment (h : Reduced Ω) (hM : siegelLevel g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ} (k : ∀ b : ThetaIndex (Fin g) M,
      moment Ω (pt b) (fun x => cx x ⬝ᵥ D *ᵥ cx x) = c * moment Ω (pt b) fun _ => 1) : D = 0 := by
  by_contra n
  obtain ⟨i₀, j₀, n⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! z
    exact n (Matrix.ext z)
  have : Nonempty (Fin g × Fin g) := ⟨(i₀, j₀)⟩
  obtain ⟨⟨i, j⟩, mx⟩ := Finite.exists_max fun p : Fin g × Fin g => ‖D p.1 p.2‖
  have r0 : 0 < ‖D i j‖ := (norm_pos_iff.2 n).trans_le (mx (i₀, j₀))
  have nm (s t) : ‖((D i j)⁻¹ • D) s t‖ = ‖D i j‖⁻¹ * ‖D s t‖ := by simp
  have := h.norm_lt_one hM (hD.smul (D i j)⁻¹) (c := (D i j)⁻¹ * c)
    (fun s t => by rw [nm, inv_mul_le_one₀ r0]; exact mx (s, t)) (fun b => by
      rw [mul_assoc, ← k]
      simp only [moment_eq, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc, tsum_mul_left]) i j
  rw [nm, inv_mul_cancel₀ r0.ne'] at this
  exact this.false

theorem Reduced.eq_zero_of_hasDerivAt (h : Reduced Ω) (hM : siegelLevel g ≤ M) {D : Matrix (Fin g) (Fin g) ℂ}
    (hD : D.IsSymm) {c : ℂ}
    (k : ∀ b : ThetaIndex (Fin g) M, HasDerivAt (fun t : ℂ => ThetaSeriesValue (Ω + t • D) (pt b)) (c * ThetaSeriesValue Ω (pt b)) 0) : D = 0 := by
  have π0 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  refine h.eq_zero_of_moment hM hD (c := (Real.pi * I)⁻¹ * c) fun b => ?_
  have d := hasDerivAt_jet h.siegel.2 D (pt b)
  simp only [fun t : ℂ => jet_none (h.symm.add (hD.smul t)) (pt b)] at d
  have e (l : Fin g → ℤ) : (cx fun i => (l i : ℝ) + (pt b).1 i) = shifted (pt b) l := by
    funext i
    simp [cx, shifted]
  rw [moment_one h.symm, mul_assoc, ← d.unique (k b), inv_mul_cancel_left₀ π0, moment_eq]
  simp only [e]

end ThetaBound
