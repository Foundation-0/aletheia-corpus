import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan Polynomial

namespace TelescopeStep

variable {K : Type} [Field K]

def splitFirst (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem permMatrix_symm_mul_splitFirst (e : ℕ) : bijectionMatrix K (splitFirst e).symm * bijectionMatrix K (splitFirst e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, bijectionMatrix, Matrix.one_apply, eq_comm]

theorem permMatrix_splitFirst_mul_symm (e : ℕ) : bijectionMatrix K (splitFirst e) * bijectionMatrix K (splitFirst e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, bijectionMatrix, Matrix.one_apply, eq_comm]

theorem projLeft_mul_permMatrix_splitFirst (e : ℕ) :
    intCastMatrix₂ K (fstProjMatrix Unit (Fin e)) * bijectionMatrix K (splitFirst e) = evRow ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, fstProjMatrix, bijectionMatrix, splitFirst, evRow, intCastMatrix₂]

theorem permMatrix_symm_mul_inclRight (e : ℕ) :
    bijectionMatrix K (splitFirst e).symm * intCastMatrix₂ K (inrMatrix Unit (Fin e)) = mulLin (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, inrMatrix, bijectionMatrix, splitFirst, mulLin, intCastMatrix₂, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem formMat_shiftMat_apply (a : K) (n : ℕ) (i j : Fin n) :
    formMat (shiftMat a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [formMat, rowLinearForm, shiftMat]

theorem formMat_shiftMat_mul_neg (a : K) (n : ℕ) :
    formMat (shiftMat a) n * formMat (shiftMat (-a)) n = 1 := by
  rw [← formMat_mul, ← formMat_one n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shiftMat]

theorem formMat_shiftMat_neg_mul (a : K) (n : ℕ) :
    formMat (shiftMat (-a)) n * formMat (shiftMat a) n = 1 := by
  simpa using formMat_shiftMat_mul_neg (-a) n

theorem formMat_mul_mulLin (a : K) (e : ℕ) :
    formMat (shiftMat a) (e + 1) * mulLin (1 : K) 0 e = mulLin 1 a e * formMat (shiftMat a) e := by
  ext i j
  have hdeg : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (formMat (shiftMat a) (e + 1) * mulLin (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [formMat_shiftMat_apply, mulLin]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [mulLin, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) hdeg, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [formMat_shiftMat_apply, mulLin_eq, mulBy, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end TelescopeStep

open TelescopeStep

theorem telescopeStep : TelescopeStep := by
  intro A k E s hs e
  have hσ : ∀ n, toField (formMat (shiftMat s) n) = formMat (shiftMat (s : A.F)) n := by
    intro n
    rw [toField, formMat_map]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shiftMat]
  have wordG : ∀ n, A.B.toLeveledPartitionPartyModel.Word (E.Gam n) := fun n => (E.word_hFam (fun v => (E.fin v).2) n n).2
  have wordX : A.B.toLeveledPartitionPartyModel.Word (shiftGam E s (e + 1)) := PP.Word.map _ (wordG _)
  have wordY : A.B.toLeveledPartitionPartyModel.Word ((shiftGam E s (e + 1)).map (bijectionMatrix A.F (splitFirst e))) :=
    PP.Word.map _ wordX
  have hcut := A.dg.cut _ wordY
  have hre := A.dg.reindex (splitFirst e) _ wordX
  have htau : 0 ≤ A.B.tau (fstProjMatrix Unit (Fin e)) ((shiftGam E s (e + 1)).map (bijectionMatrix A.F (splitFirst e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hsharp : ((shiftGam E s (e + 1)).map (bijectionMatrix A.F (splitFirst e))).map (intCastMatrix₂ A.F (fstProjMatrix Unit (Fin e))) =
      (E.Gam (e + 1)).map (evRow ((s : A.F), 1) (e + 1)) := by
    rw [shiftGam, hσ, PP.Sub.map_map, PP.Sub.map_map, projLeft_mul_permMatrix_splitFirst, evRow_mul_formMat]
    simp [shiftMat]
  have hoff : E.Off (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [HarderNarasimhan.Data.lin] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have hflat : ((shiftGam E s (e + 1)).map (bijectionMatrix A.F (splitFirst e))).comap (intCastMatrix₂ A.F (inrMatrix Unit (Fin e))) =
      shiftGam E s e := by
    rw [PP.Sub.map_eq_comap (permMatrix_splitFirst_mul_symm e) (permMatrix_symm_mul_splitFirst e), PP.Sub.comap_comap,
      permMatrix_symm_mul_inclRight, shiftGam, shiftGam, hσ, hσ,
      PP.Sub.map_eq_comap (formMat_shiftMat_mul_neg _ _) (formMat_shiftMat_neg_mul _ _),
      PP.Sub.map_eq_comap (formMat_shiftMat_mul_neg _ _) (formMat_shiftMat_neg_mul _ _),
      PP.Sub.comap_comap, formMat_mul_mulLin, ← PP.Sub.comap_comap, HarderNarasimhan.Data.Gam_comap _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [hre, hsharp, hflat, hcard] at hcut
  unfold Host.deg
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveA
