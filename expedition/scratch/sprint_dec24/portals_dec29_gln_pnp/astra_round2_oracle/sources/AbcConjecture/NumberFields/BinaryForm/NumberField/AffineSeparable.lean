import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial

private lemma aeval_rename_swap {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = affinePart G := by
  rw [affinePart, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma rename_swap_rename_swap {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have hid : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [hid, rename_id_apply]

private lemma homogenize_affinePart {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (affinePart G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (aeval_rename_swap G)

private lemma eval_one_zero_homogenize {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ hkl hne
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem affineSeparable : AffineSeparable := by
  intro K _ _ q G hG hsq h01
  have hH := homogenize_affinePart hG
  have hc : (affinePart G).coeff q ≠ 0 := by
    rw [← eval_one_zero_homogenize, hH]
    rw [formEval, ← rename_swap_rename_swap G, eval_rename] at h01
    convert h01 using 3
    funext i
    fin_cases i <;> simp
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp [formEval] at h01
  have hle : (affinePart G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree hG0).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [affinePart] using h
  have hdeg : (affinePart G).natDegree = q := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨hdeg, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have hf0 : affinePart G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← hdeg, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0, Polynomial.natDegree_mul hp0 hp0]
  have hprod : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      rename_swap_rename_swap]
  have hunit := (hsq _ ⟨_, hprod⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [rename_swap_rename_swap] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map (aeval ![Polynomial.X, (1 : Polynomial K)])

end AbcNumberFields.BinaryForm
