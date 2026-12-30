import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

variable {A : Host} {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
private theorem act_inclRight_eq_sum_elim (x : ι → A.M.W) :
    act A.M.W (intCastMatrix₂ A.F (inrMatrix κ ι)) x = Sum.elim (0 : κ → A.M.W) x := by
  classical
  ext (k | i) <;> simp [act_apply, inrMatrix]

private theorem map_inclRight_eq_bot_oplus (K : A.M.Sub ι) : K.map (intCastMatrix₂ A.F (inrMatrix κ ι)) = (⊥ : A.M.Sub κ).oplus K :=
  PP.Sub.ext_mem fun y => by
    simp only [PP.Sub.mem_map, PP.Sub.mem_oplus, PP.Sub.mem_bot, act_inclRight_eq_sum_elim]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
    · rintro ⟨e, h⟩
      refine ⟨_, h, funext fun j => ?_⟩
      rcases j with k | i
      · exact (congrFun e k).symm
      · rfl

omit [Fintype ι] [Fintype κ] in
private theorem castMatrix_smul (q : ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ A.F (q • t) = (q : A.F) • intCastMatrix₂ A.F t := by
  ext
  simp

private theorem fromCols_zero_one_mul_inclRight [DecidableEq ι] :
    Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * inrMatrix κ ι = 1 := by
  ext i j
  simp [Matrix.mul_apply, inrMatrix, Matrix.one_apply]

private theorem inf_ker_smul_inclRight_eq_bot {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    K ⊓ PP.Sub.comap (intCastMatrix₂ A.F (q • inrMatrix κ ι)) (⊥ : A.M.Sub (κ ⊕ ι)) = ⊥ := by
  refine le_bot_iff.1 fun x hx => PP.Sub.mem_bot.2 ?_
  have h := PP.Sub.mem_bot.1 (PP.Sub.mem_comap.1 hx.2)
  rw [castMatrix_smul, act_smul, act_inclRight_eq_sum_elim] at h
  funext i
  simpa [Int.cast_ne_zero.2 hq] using congrFun h (.inr i)

private theorem torsion_smul_inclRight (smul : TauAtSmul) (split : TauAtSplit) {q : ℤ} (hq : q ≠ 0) (K : A.M.Sub ι) :
    A.B.tau (q • inrMatrix κ ι) K = FiniteLengthSystem.lg K * Real.log |(q : ℝ)| := by
  classical
  have hlg : FiniteLengthSystem.lg (K.map (intCastMatrix₂ A.F (inrMatrix κ ι))) = FiniteLengthSystem.lg K := by
    rw [map_inclRight_eq_bot_oplus, FiniteLengthSystem.length_oplus, FiniteLengthSystem.length_bot₂, zero_add]
  have term : ∀ ℓ : Nat.Primes, Real.log ℓ * (A.B.tauAtE ℓ (q • inrMatrix κ ι) K).toReal =
      Real.log ℓ * padicValInt ℓ q * FiniteLengthSystem.lg K := fun ℓ => by
    rw [smul A ℓ q _ K hq, split A ℓ _ _ K fromCols_zero_one_mul_inclRight, zero_add, hlg,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteLengthSystem.length_nonneg₃ _)), mul_assoc]
  rw [ArithOver.tau, funext term, ((hasSum_log_padicValInt q).mul_right (FiniteLengthSystem.lg K)).tsum_eq, mul_comm]

theorem volSmulIncl (smul : TauAtSmul) (split : TauAtSplit) (zero : DegBotTop) : VolSmulIncl := by
  intro A ι κ _ _ K q hK hq
  rw [volume, inf_ker_smul_inclRight_eq_bot hq, castMatrix_smul, PP.Sub.map_smul_of_isUnit (Int.cast_ne_zero.2 hq).isUnit,
    torsion_smul_inclRight smul split hq, map_inclRight_eq_bot_oplus, A.dg.oplus _ _ (PP.Word.bot κ) hK, (zero A).1,
    (zero A).1]
  ring

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
