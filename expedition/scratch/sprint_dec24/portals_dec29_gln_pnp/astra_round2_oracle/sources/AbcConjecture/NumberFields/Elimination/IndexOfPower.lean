import AbcConjecture.NumberFields.Elimination.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.GradedIdeal

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (O K (constDepth r n))}

private theorem indexGt_add {θ : ℝ} {A B : O K (constDepth r n)} (hA : IndexGt p q θ A) (hB : IndexGt p q θ B) :
    IndexGt p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem indexGt_mul {s t : ℝ} {A B : O K (constDepth r n)} (hA : IndexGt p q s A) (hB : IndexGt p q t B) :
    IndexGt p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [D_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hdeg : deg p 1 x.1 + deg p 1 x.2 = deg p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, deg_add]
  by_cases h₁ : deg p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem indexOfPower : IndexOfPower := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ DerivativeIdeal₂ p c Q, IndexGt p q δ A := fun A hA I hI =>
    hq (Elimination.DI_le_DI_of_le (by linarith) Q (Elimination.D_mem_of_mem hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : IndexGt p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => indexGt_mul (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => indexGt_add hx hy
    convert h using 2
    push_cast
    ring

end AbcNumberFields.Elimination
