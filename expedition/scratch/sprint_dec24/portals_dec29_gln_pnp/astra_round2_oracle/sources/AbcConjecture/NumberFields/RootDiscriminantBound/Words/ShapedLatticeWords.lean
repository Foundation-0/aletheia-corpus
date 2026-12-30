import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.GradingLaws.LayerCake
import AbcConjecture.Foundations.Places.VariableFiltrationPartyModel

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

namespace WordShaped

theorem mv_ind_eq_of_app_eq {F' : Type} [Field F'] (B : LeveledPartitionPartyModel F') (g : GG)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.mv g (Fil.ind S) = Fil.ind S := by
  refine Fil.ext (funext fun c => ?_)
  rw [LeveledPartitionPartyModel.mv_step, Fil.ind_step]
  split_ifs
  · simp
  · exact hS
  · simp

theorem wordSize_mul_le_sq {A : Host} {n : ℕ} {K : Ctx A n} (hK : K.Nums) {α : Type} (x : LatticeWord α)
    (hsz : wordSize₂ x ≤ K.Q) :
    (wordSize₂ x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (wordSize₂ x : ℝ) ≤ K.Q := by exact_mod_cast hsz
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.pow_pos' 32) (hK.pow_le_pow (by norm_num))
  have e₂ : (wordSize₂ x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤
      (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (wordSize₂ x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)
        ≤ (wordSize₂ x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.pow_mul_div 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 :=
    hK.mul_div_le zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  have p₃₁ : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.pow_pos' 31)
  rw [e₅]
  linarith

end WordShaped

open WordShaped in
theorem wordShapedOf : WordShapedOf := by
  intro _ fix trackWords trackVal A n ι _ _ K dep τ a hK hS V x hx hsz
  have hat : x.All fun i => a.WordReducesWithin (V.val i) (V.fine i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    LatticeWord.All.mono (fun i hi => ((trackVal a hK hS V).2 i hi).1) hx
  have hc : wordSize₂ x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.nat_mul_pow_le (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((wordSize₂ x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨hword, hdeg, B, hB, hmost⟩ := (trackWords a hK hS).1 V.val V.fine _ _ x hat hc
  have hfix : IsFixedByStabiliser (K := K) (dep := dep) fun P E => x.eval fun i => V.fine i P E :=
    (fix K dep).2 V.fine x fun i => (fix K dep).1 _ _ _ _
  have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
  refine ⟨hword, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' hK.mu_nonneg) hdim), fun P hP hPB E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.D₀_pos.le
    linarith
  have hd := hmost P hP hPB
  refine ⟨(N : ℝ≥0) • Fil.ind (x.eval fun i => V.fine i P E), fun h hh => ?_, ?_⟩
  · change (A.res P).mv h _ = _
    rw [LeveledPartitionPartyModel.mv_smul, mv_ind_eq_of_app_eq _ h (hfix P hP E hE.1 h hh)]
  · rw [Host.reduceFiltration_smul, AbcFoundations.HCone.dist_smul, Host.reduceFiltration_indicator, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (Fil.ind (A.red P (x.eval V.val))) (Fil.ind (x.eval fun i => V.fine i P E)) ^ 2
        ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [AbcFoundations.Fil.GradingLaws.dist_ind_sq]
      exact (hd E hE).trans (wordSize_mul_le_sq hK x hsz)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.pow_pos' 15)).le
    have h₁ := dist_nonneg (x := Fil.ind (A.red P (x.eval V.val)))
      (y := Fil.ind (x.eval fun i => V.fine i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (Fil.ind (A.red P (x.eval V.val)))
      (Fil.ind (x.eval fun i => V.fine i P E)) = δ at key h₁ ⊢
    nlinarith

end AbcNumberFields.DegreeFree.Layer.Bounded
