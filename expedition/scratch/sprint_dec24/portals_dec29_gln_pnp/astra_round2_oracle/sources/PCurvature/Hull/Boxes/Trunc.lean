import PCurvature.Hull.Boxes.Defs

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F] {σ γ α : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [NumberField F] in
theorem rem_zero (n : ℕ) : rem M (0 : F) n = .diagonal fun k => if k.1 < n then 1 else 0 := by
  ext q p
  simp only [rem, map_zero, sub_zero, Matrix.of_apply, Matrix.diagonal_apply]
  obtain h | h := lt_or_ge p.1 n
  · rw [(modByMonic_eq_self_iff (monic_X_pow n)).2 (by simpa using h), coeff_X_pow]
    grind
  · rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow n)).2 (pow_dvd_pow _ h), coeff_zero]
    grind

omit [NumberField F] in
theorem onLeg_diagonal (s : σ) (d : Fin M → F) : onLeg s (.diagonal d) = .diagonal fun k => d (k s) := by
  ext q p
  obtain rfl | h := eq_or_ne q p
  · rw [onLeg, Matrix.of_apply, Fintype.prod_eq_single s fun l h => by simp [h]]
    simp
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by split_ifs <;> simp [hl])

def trunc (c : σ → γ) : Word F σ γ α := (Finset.univ.toList.map fun s => FreeRing.of (.rem s 0 (c s))).prod

theorem eval_trunc (e : Env F γ α) (c : σ → γ) :
    Word.eval e M (trunc c) = .diagonal fun k => if ∀ s, (k s : ℕ) < e.cut (c s) then 1 else 0 := by
  have (l : List σ) : Word.eval e M (l.map fun s => FreeRing.of (.rem s 0 (c s))).prod =
      .diagonal fun k => if ∀ s ∈ l, (k s : ℕ) < e.cut (c s) then 1 else 0 := by
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, Word.eval, FreeRing.lift_of, Letter.eval, map_zero, rem_zero, onLeg_diagonal]
      simp only [Matrix.diagonal_mul_diagonal, ite_zero_mul_ite_zero, List.forall_mem_cons, mul_one]
  simp [trunc, this]

end PCurvatureTheory.Hull.Boxes
