import AbcConjecture.NumberFields.Calculus.RelativeDimensionStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

namespace MirrorAnnihilator

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem fr_modular (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem fr_mono {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem relativeDim_nonneg (A B : Submodule K W) : 0 ≤ relativeFinrank A B := by
  have := fr_mono (le_sup_right : B ≤ A ⊔ B)
  unfold AbcFoundations.WittJets.relativeFinrank; linarith

theorem relativeDim_le_finrank_top (A B : Submodule K W) : relativeFinrank A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold AbcFoundations.WittJets.relativeFinrank; linarith

theorem relativeDim_eq_zero_of_le {A B : Submodule K W} (h : A ≤ B) : relativeFinrank A B = 0 := by
  unfold AbcFoundations.WittJets.relativeFinrank; rw [sup_eq_right.2 h, sub_self]

theorem relativeDim_le_add (A B C : Submodule K W) : relativeFinrank A C ≤ relativeFinrank A B + relativeFinrank B C := by
  have h1 := fr_modular (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    fr_mono (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    fr_mono (le_inf le_sup_right le_sup_left)
  unfold AbcFoundations.WittJets.relativeFinrank; linarith

theorem relativeDim_inf_le (A B C : Submodule K W) : relativeFinrank A (B ⊓ C) ≤ relativeFinrank A B + relativeFinrank A C := by
  have h1 := fr_modular (A ⊔ B) (A ⊔ C)
  have h2 := fr_modular B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    fr_mono (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    fr_mono (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold AbcFoundations.WittJets.relativeFinrank; linarith

theorem relativeDim_sup_le (A A' C : Submodule K W) : relativeFinrank (A ⊔ A') C ≤ relativeFinrank A C + relativeFinrank A' C := by
  have h1 := fr_modular (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    fr_mono (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    fr_mono (le_inf le_sup_right le_sup_right)
  unfold AbcFoundations.WittJets.relativeFinrank; linarith

theorem relativeDim_dualAnnihilator_eq_sub (A A' : Submodule K W) :
    relativeFinrank A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have e1' : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have e2' : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold AbcFoundations.WittJets.relativeFinrank
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem div_le_add {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one' {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

end MirrorAnnihilator

open MirrorAnnihilator in
theorem eval_mirror_eq_dualAnnihilator {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x : LatticeWord (Letter ι V)) :
    x.eval (mir p dep N y) = (WordSpace₂ p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (mir p dep N y) ⊔ x'.eval (mir p dep N y) = (WordSpace₂ p dep N y x ⊓ WordSpace₂ p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (mir p dep N y) ⊓ x'.eval (mir p dep N y) = (WordSpace₂ p dep N y x ⊔ WordSpace₂ p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

open MirrorAnnihilator in
theorem c1 : C1 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N) := Nat.cast_nonneg _
  have ev : ∀ w : LatticeWord (Letter ι V), w.eval (mir p dep N y) = (WordSpace₂ p dep N y w).dualAnnihilator :=
    eval_mirror_eq_dualAnnihilator p dep N y
  refine ⟨ev x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dr wordRelativeCodimension; rw [ev, ev, relativeDim_dualAnnihilator_eq_sub]
  · exact div_nonneg (relativeDim_nonneg _ _) hd
  · exact div_le_one' (relativeDim_le_finrank_top _ _) hd
  · intro h
    unfold dr
    rw [ev, ev, relativeDim_eq_zero_of_le (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold dr; exact div_le_add (relativeDim_le_add _ _ _) hd
  · unfold dr
    exact div_le_add (by
      show relativeFinrank _ (x'.eval (mir p dep N y) ⊓ x''.eval (mir p dep N y)) ≤ _
      exact relativeDim_inf_le _ _ _) hd
  · unfold dr
    exact div_le_add (by
      show relativeFinrank (x.eval (mir p dep N y) ⊔ x'.eval (mir p dep N y)) _ ≤ _
      exact relativeDim_sup_le _ _ _) hd

end AbcNumberFields.BlockC
