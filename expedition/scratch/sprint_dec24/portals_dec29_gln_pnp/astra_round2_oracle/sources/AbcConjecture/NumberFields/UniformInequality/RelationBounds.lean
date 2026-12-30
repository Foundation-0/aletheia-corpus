module
public import AbcConjecture.NumberFields.Foundations.UniformReduction

@[expose] public section

noncomputable section
namespace AbcNumberFields.UniformInequality
open MvPolynomial NumberField
open AbcFoundations.WittJets.PrimeClasses (ex ex_mem)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def IsMon (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def Bd (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem isMon_X (x : σ) : IsMon (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
theorem isMon_one : IsMon (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem IsMon.mono (hf : IsMon f n) (h : n ≤ n') : IsMon f n' := ⟨hf.1, hf.2.trans h⟩
theorem IsMon.mul (hf : IsMon f n) (hg : IsMon g n') : IsMon (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem IsMon.pow (hf : IsMon f n) (e : ℕ) : IsMon (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact isMon_one
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem isMon_prod {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, IsMon (F i) n) :
    IsMon (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact isMon_one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem IsMon.bd (hf : IsMon f n) (h : n ≤ n') : Bd f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem Bd.sub (hf : Bd f n c) (hg : Bd g n c') : Bd (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem Bd.mono (hf : Bd f n c) (h : c ≤ c') : Bd f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

theorem isMon_power {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : IsMon (pw r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := isMon_prod (n := r ^ 2) Finset.univ (F := fun j => (X (FieldLetter.u v j) : MvPolynomial (FieldLetter r) ℤ) ^ ex r j)
    fun j _ => ((isMon_X _).pow _).mono (by rw [mul_one]; exact (ex_mem hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem isMon_gain {r : ℕ} (hr : 1 ≤ r) : IsMon (gain r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := isMon_prod (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (FieldLetter.u v j) : MvPolynomial (FieldLetter r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := isMon_prod (n := r ^ 2) Finset.univ
        (F := fun j => (X (FieldLetter.u v j) : MvPolynomial (FieldLetter r) ℤ) ^ (ex r j - 1))
        fun j _ => ((isMon_X _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (ex_mem hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem rel_bd {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : Bd (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have pw := fun v => hP ▸ isMon_power hr1 v
  have gn := hP ▸ isMon_gain hr1
  have x := fun y : FieldLetter r => isMon_X y
  have xb := fun y : FieldLetter r => (x y).bd (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((xb FieldLetter.a0).sub (((pw 0).mul ((pw 2).mul (x (FieldLetter.q 1)))).bd (by omega))).sub
      (((pw 0).mul ((((x FieldLetter.be).pow r).mul (pw 1)).mul (x (FieldLetter.q 2)))).bd (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (xb FieldLetter.b0).sub ((((pw 1).mul ((pw 2).mul (x (FieldLetter.q 0)))).bd (n' := 6 * r ^ 4) (by omega)).sub
      (((pw 1).mul ((((x FieldLetter.al).pow r).mul (pw 0)).mul (x (FieldLetter.q 2)))).bd (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((xb FieldLetter.a).sub ((((x FieldLetter.al).pow r).mul (x FieldLetter.a0)).bd (by omega))).mono (by norm_num)
  · exact ((xb FieldLetter.b).sub ((((x FieldLetter.be).pow r).mul (x FieldLetter.b0)).bd (by omega))).mono (by norm_num)
  · have := ((xb FieldLetter.c).sub (xb FieldLetter.a)).sub (xb FieldLetter.b)
    rw [sub_sub] at this
    exact this
  · have := ((xb FieldLetter.m).sub (((x FieldLetter.s).mul (x FieldLetter.b)).bd (by omega))).sub (((x FieldLetter.t).mul (x FieldLetter.a)).bd (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((xb FieldLetter.psi).sub (gn.bd (by omega))).mono (by norm_num)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_nonneg₆ (x : 𝓞 F) : 0 ≤ lh x := Real.log_nonneg (le_max_left _ _)
theorem lp_nonneg (x : ℤ) : 0 ≤ lp x := Real.log_nonneg (le_max_left _ _)
theorem one_le_logDiscriminantSize (F : Type) [Field F] [NumberField F] : 1 ≤ lD F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold lD
  linarith

theorem lp_mul_le (x y : ℤ) : lp (x * y) ≤ lp x + lp y := by
  unfold lp
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem abs_norm_le (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem lp_norm_le (x : 𝓞 F) : lp (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * lh x := by
  unfold lp lh
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((abs_norm_le x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem logHouse_intCast_le_two {c : ℤ} (hc : |c| ≤ 3) : lh (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold lh
  linarith
end Field

end AbcNumberFields.UniformInequality
