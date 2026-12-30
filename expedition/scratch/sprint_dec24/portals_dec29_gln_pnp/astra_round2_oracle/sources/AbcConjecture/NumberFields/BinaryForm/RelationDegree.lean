module
public import AbcConjecture.NumberFields.BinaryForm.ConstantsStatement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open AbcFoundations MvPolynomial
open AbcFoundations.WittJets.PrimeClasses (ex)

namespace RelationDegree

variable {R : Type} [CommRing R]

theorem formValue_eq_rename (r : ℕ) (G : MvPolynomial (Fin 2) R) :
    formValue R r G = rename ![Letter.numer, Letter.denom] G := by
  rw [formValue, rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem totalDegree_formValue_le {q : ℕ} (r : ℕ) {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (formValue R r G).totalDegree ≤ q := by
  rw [formValue_eq_rename]
  exact (totalDegree_rename_le _ G).trans hG.totalDegree_le

theorem sum_ex_le {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem isHomogeneous_partPower (r : ℕ) : (partPower R r).IsHomogeneous (∑ j, ex r j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem isHomogeneous_partGain (r : ℕ) : (partGain R r).IsHomogeneous (∑ j, (ex r j - 1)) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem totalDegree_X_mul_X_le {σ : Type} (x y : σ) : (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

end RelationDegree

open RelationDegree in
theorem relationDegree : RelationDegree := by
  intro R _ q r K' G s₀ n₀ M hr hG i
  have hF := totalDegree_formValue_le r hG
  have hS := sum_ex_le hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have hr4 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  fin_cases i
  ·
    have hC : (C s₀ ^ r * formValue R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [← C_pow, totalDegree_C]
        omega)
    have hB : (X Letter.beta ^ r * X Letter.core : MvPolynomial (Letter r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow Letter.beta r).mul (isHomogeneous_X R Letter.core)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    have hC : (C n₀ * formValue R r G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by
        rw [totalDegree_C]
        omega)
    have hP : (partPower R r * X Letter.rest).totalDegree ≤ ∑ j, ex r j + 1 :=
      ((isHomogeneous_partPower r).mul (isHomogeneous_X R Letter.rest)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    exact (totalDegree_sub_C_le _ _).trans ((totalDegree_X_mul_X_le _ _).trans (by omega))
  ·
    have hL : (X Letter.lead : MvPolynomial (Letter r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R Letter.lead).totalDegree_le
    have hP : (X Letter.numer ^ K' * partGain R r).totalDegree ≤ K' + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow Letter.numer K').mul (isHomogeneous_partGain r)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  ·
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (totalDegree_X_mul_X_le _ _).trans (by omega)
    · exact (totalDegree_X_mul_X_le _ _).trans (by omega)

end AbcNumberFields.BinaryForm
