import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

variable {A : Host} {k : ℕ} (E : A.B.IntegerNodeData₂ k)

private theorem word_lam : A.B.toLeveledPartitionPartyModel.Word (SectionHeight.lam E.z E.R) := by
  rw [SectionHeight.lam, directSumSub, ← Finset.inf_univ_eq_iInf]
  exact PP.Word.finsetInf _ fun i _ => ((E.fin i.1).2 _).comap _

private theorem abs_nodeMatrix_entry_le (v : Fin k) (i j : Fin 2) : |E.gz v i j| ≤ E.H := by
  have le : (E.gz v i j).natAbs ≤ supNorm (E.gz v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.gz v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

private theorem one_le_H (hR : 1 ≤ E.RR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.gz v = 0 := by
    ext i j
    simpa [h] using abs_nodeMatrix_entry_le E v i j
  simpa [zero] using E.one v

private theorem supNorm_co_le (e : ℕ) : supNorm (SectionHeight.co E.gz E.R e) ≤ (2 * E.H) ^ (e - 1) := by
  refine Finset.sup_le fun ⟨⟨v, i⟩, j⟩ _ => ?_
  have adj : ∀ a b, |(E.gz v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using abs_nodeMatrix_entry_le E v _ _
  have int : |SectionHeight.co E.gz E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [SectionHeight.co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using SectionHeight.abs_formMat_le adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  zify
  simpa using int

theorem gamLower (comap : DegComap) (lam : DegLam) : GamLower := by
  intro A k E e s hR he
  have hH := one_le_H E hR
  have hN : 1 ≤ (2 * E.H) ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have law := comap A (SectionHeight.co E.gz E.R e) (SectionHeight.lam E.z E.R) ((2 * E.H) ^ (e - 1)) s
    (word_lam E) hN (supNorm_co_le E e)
  rw [lam A E, ← SectionHeight.Gam_eq E.toData E.cast E.one e, Fintype.card_fin, SectionHeight.card_Rows,
    ← HarderNarasimhan.Data.RR] at law
  have img := A.dg.nonpos _ (PP.Word.map (intCastMatrix₂ A.F (SectionHeight.gate (SectionHeight.co E.gz E.R e)))
    (PP.Word.oplus (PP.Word.top _) (word_lam E)))
  have marg := SectionHeight.margin_le (e := e) (R := E.RR) (H := E.H) (m := E.RR) (by omega) le_rfl hR hH
  rw [SectionHeight.margin, Real.log_pow] at marg
  push_cast at law marg
  rw [Real.log_pow] at law
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveA
