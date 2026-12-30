import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.LawsStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

private theorem rowVec_one {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    rowVec ((1 : Matrix σ σ (Witt p)) α) = liftVec (eA (nameOf σ α) : AA p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold rowVec liftVec
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, eA, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem basisVector_nameOf_apply_zero {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (eA (nameOf σ α) : AA p m) 0 = 0 := by
  simp [nameOf]

private theorem isUnimodularVector_basisVector_nameOf {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    IsUnimodularVector (eA (nameOf σ α) : AA p m) :=
  isUnimodularVector_of_coord_eq_one (l := nameOf σ α) (by simp)

private theorem smul_modelZeta_line_refl {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} [W.IsDense] (S : Sys D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : Ok p (gam U) lam) {m : ℕ} (g : GG) {a : AA p m} (ha : IsUnimodularVector a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.zM (gam U) lam (Function.Embedding.refl ℕ) (ln a i) =
      S.G (gam U) (m + 1) i (variableMap₂ g (fm (Function.Embedding.refl ℕ) a)) := by
  rw [S.moduleZeta_eq_frameZeta_of_fg (fg_line a i), S.frameZeta_lineModule ok.pf ha hi, (S.isNormalPoint_exactJet ok.pf hi).eqv g _ (unif_form_of_unimodular ha)]

theorem ruleBase : RuleBase := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold ruleOf Sys.comb
  rw [JetTheory.renaming_smul_finsetBoxSum]
  refine JetTheory.finsetBoxSum_congr₃ fun α _ => ?_
  rw [JetTheory.renaming_smul_finsetBoxSum]
  refine JetTheory.finsetBoxSum_congr₃ fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, rowVec_one m, R.Λ.int _ _ (basisVector_nameOf_apply_zero m α) (isUnimodularVector_basisVector_nameOf m α) hj,
    R.val _ (.inl (fg_line _ _)), smul_modelZeta_line_refl S ok _ (isUnimodularVector_basisVector_nameOf m α) hj, hC p m E hE α]

end AbcNumberFields.DegreeFree.Continued
