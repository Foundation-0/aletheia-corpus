import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace VolMul

variable {A : Host} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem intMatrixCast_mul_field (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ A.F (s * t) = intCastMatrix₂ A.F s * intCastMatrix₂ A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

theorem ker_ker_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S ⊓ PP.Sub.comap (intCastMatrix₂ A.F (s * t)) (⊥ : A.M.Sub μ) ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ) =
      S ⊓ PP.Sub.comap (intCastMatrix₂ A.F t) (⊥ : A.M.Sub κ) := by
  rw [intMatrixCast_mul_field, ← PP.Sub.comap_comap, inf_assoc, ← PP.Sub.comap_inf, inf_bot_eq]

theorem map_ker_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F (s * t)) (⊥ : A.M.Sub μ)).map (intCastMatrix₂ A.F t) =
      S.map (intCastMatrix₂ A.F t) ⊓ PP.Sub.comap (intCastMatrix₂ A.F s) (⊥ : A.M.Sub μ) := by
  rw [intMatrixCast_mul_field, ← PP.Sub.comap_comap, PP.Sub.map_inf_comap]

theorem map_mul (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    S.map (intCastMatrix₂ A.F (s * t)) = (S.map (intCastMatrix₂ A.F t)).map (intCastMatrix₂ A.F s) := by
  rw [intMatrixCast_mul_field, PP.Sub.map_map]

theorem tau_eq_toReal {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.B.extendedTorsion t S ≠ ∞) :
    A.B.tau t S = (A.B.extendedTorsion t S).toReal := by
  rw [ArithOver.extendedTorsion, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h), ArithOver.tau]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem tau_add {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.B.toLeveledPartitionPartyModel.Word S) (hS' : A.B.toLeveledPartitionPartyModel.Word S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.B.tau t S + A.B.tau t' S' =
      (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * (A.B.tauAtE ℓ t S + A.B.tauAtE ℓ t' S')).toReal := by
  have h := A.dg.summable t S hS
  have h' := A.dg.summable t' S' hS'
  rw [tau_eq_toReal h, tau_eq_toReal h', ← ENNReal.toReal_add h h', ArithOver.extendedTorsion, ArithOver.extendedTorsion,
    ← ENNReal.tsum_add]
  simp only [mul_add]

theorem tau_mul (mul : TauAtMul) {S : A.M.Sub ι} (hS : A.B.toLeveledPartitionPartyModel.Word S) (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) :
    A.B.tau (s * t) S + A.B.tau t (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.tau s (S.map (intCastMatrix₂ A.F t)) + A.B.tau t S := by
  have hK : A.B.toLeveledPartitionPartyModel.Word (S ⊓ PP.Sub.comap (intCastMatrix₂ A.F (s * t)) (⊥ : A.M.Sub μ)) :=
    PP.Word.inf hS (PP.Word.comap _ (PP.Word.bot μ))
  rw [tau_add hS hK, tau_add (PP.Word.map _ hS) hS]
  exact congrArg (fun f : Nat.Primes → ℝ≥0∞ => (∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ).toReal)
    (funext fun ℓ => mul A ℓ s t S)

end VolMul

theorem volMul (mul : TauAtMul) : VolMul := by
  intro A ι κ μ _ _ _ s t S hS
  have := VolMul.tau_mul mul hS s t
  simp only [volume, VolMul.ker_ker_mul, VolMul.map_ker_mul, VolMul.map_mul]
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
