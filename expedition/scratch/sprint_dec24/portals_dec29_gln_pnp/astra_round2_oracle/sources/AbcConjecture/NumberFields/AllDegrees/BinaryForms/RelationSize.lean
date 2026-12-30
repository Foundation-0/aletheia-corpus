import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Statement
import AbcConjecture.NumberFields.BinaryForm.RelationDegree
import AbcConjecture.NumberFields.BinaryForm.RelationCoefficients

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open AbcFoundations MvPolynomial NumberField AbcNumberFields.UniformInequality
open AbcNumberFields.BinaryForm.RelationCoeff (logHouse_mul_le₂ logHouse_neg logHouse_one₃ logHouse_zero₂ logHouse_pow_le₂)
open AbcFoundations.WittJets.PrimeClasses (ex)

namespace RelationSize

section Degree
variable {R : Type} [CommRing R]

abbrev pointLetters (r : ℕ) : Fin 2 → FormLetter r := ![.inl 0, .inl 1]

theorem isHomogeneous_prod_parts (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (FormLetter r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem totalDegree_X_mul_X_le {σ : Type} (x y : σ) : (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

theorem totalDegree_formRelation_le {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (formRelation r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (pointLetters r) G).totalDegree ≤ q := (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := BinaryForm.RelationDegree.sum_ex_le hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have hr4 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [formRelation, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (pointLetters r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (FormLetter r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [formRelation, Matrix.cons_val_one]
    have hC : (C n₀ * rename (pointLetters r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) : MvPolynomial (FormLetter r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((isHomogeneous_prod_parts r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [formRelation, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (totalDegree_X_mul_X_le _ _).trans (by omega)
    · exact (totalDegree_X_mul_X_le _ _).trans (by omega)
  · simp only [formRelation, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (FormLetter r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) : MvPolynomial (FormLetter r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (isHomogeneous_prod_parts r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [formRelation, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (totalDegree_X_mul_X_le _ _).trans (by omega)
    · exact (totalDegree_X_mul_X_le _ _).trans (by omega)

end Degree

section Monomials
variable {R : Type} [CommRing R] {r : ℕ}

theorem pointLetters_injective : Function.Injective (pointLetters r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem coeff_rename_point (G : MvPolynomial (Fin 2) R) (c : FormLetter r →₀ ℕ) :
    (rename (pointLetters r) G).coeff c = 0 ∨ ∃ u, (rename (pointLetters r) G).coeff c = G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (pointLetters r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ pointLetters_injective G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coeff_rename_point_eq_zero (G : MvPolynomial (Fin 2) R) (c : FormLetter r →₀ ℕ) (x : FormLetter r)
    (hx : x ∉ Set.range (pointLetters r)) (hc : c x ≠ 0) : (rename (pointLetters r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem inl_notMem_range {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : FormLetter r) ∉ Set.range (pointLetters r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all

theorem X_eq_monomial {σ : Type} (x : σ) : (X x : MvPolynomial σ R) = monomial (Finsupp.single x 1) 1 := rfl

theorem prod_X_pow_eq_monomial_sum {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) = monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end Monomials

section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem logHouse_coeff_form_sub_monomial_le (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, lh (G.coeff c) ≤ o) (α : 𝓞 F) (m : FormLetter r →₀ ℕ) (x : FormLetter r)
    (hx : x ∉ Set.range (pointLetters r)) (hm : m x ≠ 0) (c : FormLetter r →₀ ℕ) :
    lh ((C α * rename (pointLetters r) G - monomial m 1).coeff c) ≤ lh α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coeff_rename_point_eq_zero G m x hx hm, mul_zero, zero_sub, logHouse_neg, logHouse_one₃]
    linarith [logHouse_nonneg₆ α]
  · rw [sub_zero]
    refine (logHouse_mul_le₂ _ _).trans (add_le_add le_rfl ?_)
    rcases coeff_rename_point G c with h | ⟨u, h⟩
    · rw [h, logHouse_zero₂]
      exact ho
    · rw [h]
      exact hG u

theorem logHouse_coeff_monomial_sub_nonpos (m₁ m₂ c : FormLetter r →₀ ℕ) :
    lh ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (FormLetter r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [logHouse_one₃, logHouse_zero₂, logHouse_neg]

theorem logHouse_coeff_monomial_add_sub_le {m₁ m₂ : FormLetter r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : FormLetter r →₀ ℕ) :
    lh ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (FormLetter r) (𝓞 F)).coeff c) ≤ lh k := by
  have hk := logHouse_nonneg₆ k
  have hadd (p p' : MvPolynomial (FormLetter r) (𝓞 F)) : (p + p').coeff c = p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, hadd, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [logHouse_one₃, logHouse_zero₂, logHouse_neg]

theorem logHouse_coeff_mul_add_mul_sub_le {x y z w : FormLetter r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F) (c : FormLetter r →₀ ℕ) :
    lh ((X x * X y + X z * X w - C k : MvPolynomial (FormLetter r) (𝓞 F)).coeff c) ≤ lh k := by
  simp only [X_eq_monomial, monomial_mul_monomial, one_mul]
  refine logHouse_coeff_monomial_add_sub_le (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this

end Coeff

end RelationSize

open RelationSize in
theorem relationSize : RelationSize := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨totalDegree_formRelation_le hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : lh s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [logHouse_nonneg₆ s₀]
  have hsr : lh (s₀ ^ r) ≤ o := (logHouse_pow_le₂ s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [formRelation, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : FormLetter r)), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (logHouse_coeff_form_sub_monomial_le G ho hG' _ _ (Sum.inl 3) (inl_notMem_range (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [formRelation, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [prod_X_pow_eq_monomial_sum, ← pow_one (X (Sum.inl 6 : FormLetter r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (logHouse_coeff_form_sub_monomial_le G ho hG' _ _ (Sum.inl 6) (inl_notMem_range (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [formRelation, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (logHouse_coeff_mul_add_mul_sub_le (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [formRelation, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [prod_X_pow_eq_monomial_sum, X_pow_eq_monomial, monomial_mul_monomial, one_mul, X_eq_monomial]
    exact (logHouse_coeff_monomial_sub_nonpos _ _ c).trans (by linarith)
  · simp only [formRelation, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (logHouse_coeff_mul_add_mul_sub_le (by simp) (by simp) M c).trans ?_
    linarith

end AbcNumberFields.DegreeFree.Form
