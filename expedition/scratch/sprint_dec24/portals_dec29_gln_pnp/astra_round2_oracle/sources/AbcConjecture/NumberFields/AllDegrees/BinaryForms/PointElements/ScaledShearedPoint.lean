import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree

variable {F : Type} [Field F] [NumberField F]

private theorem eval_smul_of_isHomogeneous {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hne
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero hne)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem eval_ne_zero_of_scale {R : Type} [CommRing R] [IsDomain R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a) (hv : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have hvec : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [hvec]
  rw [eval_smul_of_isHomogeneous hG, eval_smul_of_isHomogeneous hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) hv h1.symm

private theorem logHouse_le_log_of_places {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    lh x ≤ Real.log B := by
  unfold lh
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem logHouse_le_of_house_le_exp {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) : lh x ≤ H := by
  unfold lh
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem pointStep (hB : BalancedPoint) (hC : CoverFacts) (hSC : AbcNumberFields.BinaryForm.ShearChoice)
    (hSA : AbcNumberFields.BinaryForm.ShearAlgebra) (hSK : AbcNumberFields.BinaryForm.ShearCoeff) (hV : AbcNumberFields.BinaryForm.FormValueSize)
    (hR : AbcNumberFields.BinaryForm.RadicalTruncated) (hTS : AbcNumberFields.BinaryForm.TruncatedScale)
    (hTH : AbcNumberFields.BinaryForm.TruncatedShear) : PointStep := by
  intro F _ _ q G H a b hG hH hcoeff hb hv hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, hplace, hnorm⟩ := hB F a b hb
  set h := AbcVojtaHyperbolicity.ht ((a : F) / b)
  set μ := coverRadius F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have hG0 : G ≠ 0 := by rintro rfl; simp at hv
  have hμpos : 0 < μ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogμ : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have hL0 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have hh0 : 0 ≤ h := by linarith
  have hlogB : Real.log (3 * μ * Real.exp h) = coverLog F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp hh0]
  have hHpl : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul hμpos.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (hplace w).1
  obtain ⟨j, hj, hGj, hwx⟩ := hSC F q G hG0 hG a₁ b₁ _ hHpl
  obtain ⟨-, hSAval, hyp284, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have hval : eval ![a₁ + j * b₁, b₁] (shearForm j G) = eval ![a₁, b₁] G := hSAval a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := eval_ne_zero_of_scale hG hb₁ hab hv
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have hspan : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have hjR : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have hdpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hlhc : ∀ i, lh (G.coeff i) ≤ H := fun i => logHouse_le_of_house_le_exp hH (hcoeff i)
  have hsmall : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → lh c ≤ h + coverLog F :=
    fun c hc => (logHouse_le_log_of_places hB1 hc).trans hlogB.le |>.trans (by linarith)
  have ha₁ : lh a₁ ≤ h + coverLog F := hsmall a₁ fun w => (le_max_left _ _).trans (hplace w).2
  have hb₁' : lh b₁ ≤ h + coverLog F := hsmall b₁ fun w => (le_max_right _ _).trans (hplace w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, hb₁', ?_, ?_, ?_, ?_⟩
  · show AbcNumberFields.BinaryForm.formEval (AbcNumberFields.BinaryForm.shear (j : 𝓞 F) G) 0 1 ≠ 0
    rw [hyp284]
    exact hGj
  · rw [hval]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤ ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (hplace w).2
      have hBb := (le_max_right _ _).trans (hplace w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (logHouse_le_log_of_places (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), hlogB]
    linarith [Real.log_le_log (by positivity) hjR]
  · rw [hspan]; exact hnorm
  · rw [hval]
    refine (hV F q G H a₁ b₁ hG hH hlhc).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ hb₁']
  · have hrad := hR F q (AbcNumberFields.BinaryForm.shear (j : 𝓞 F) G) _ _ hb₁
      (show AbcNumberFields.BinaryForm.formEval _ _ _ ≠ 0 by rw [hSAval]; exact hv₁)
    rw [hTH, hTS F q G a b a₁ b₁ hG hb hb₁ hab, hspan] at hrad
    rw [div_le_iff₀ hdpos]
    have : formRadical q G a b = AbcNumberFields.BinaryForm.truncatedRadical q G a b := rfl
    rw [this]
    exact hrad.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH hlhc i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hjR (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end AbcNumberFields.DegreeFree.Form.Data
