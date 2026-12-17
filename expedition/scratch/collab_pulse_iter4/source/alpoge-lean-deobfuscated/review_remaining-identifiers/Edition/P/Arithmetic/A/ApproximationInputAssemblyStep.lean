/- Reading edition
Combines transport, approximation input, final estimate and related hypotheses to derive a
further approximation consequence for given weights and coefficient families.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem approximation_assembly_step_holds : LeadValuationStep := by
  intro cl hm hT hL hE hK L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ a a' i N ha ha' s hs c y hy hc hgm hgmAux hLast
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hgmAux (by simpa [GaussianRayAgreement.reduceQuotientByDerivPow] using hM.toIsReductionModel.reduce_zero5 β.1)
  have main : ∀ η > (0 : ℝ), (i - N : ℝ) * M.branchLengthPairSum β / 2 ≤ size2 (b.1 c) + (i + N) * η / 2 := by
    intro η hη
    obtain ⟨m, x, y', c₀, A, h⟩ := hT L Ω F t ht hg X b S M hM hB β hβ η hη
    have hc₀ : algebraMap Ω F c₀ ≠ 0 := by simpa using h.size.1
    have hξ : m (x / algebraMap Ω F c₀) = 1 := by simpa using (h.taylorGaussNorm 0).2
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hξ
    have hDNeZero : X.D x ≠ 0 := by
      obtain ⟨D, hD⟩ := cl.valMul2 Ω F x fun e he => by
        have := (h.taylorGaussNorm (e / c₀)).2
        rw [he, map_div₀, sub_self, map_zero] at this
        exact absurd (this ▸ le_max_left _ _) (by simp)
      intro h0
      rw [cl.valInv Ω F X.D D X.x X.hD] at hD
      simp [h0] at hD
    set u := x / X.D x with hu
    have hu0 : u ≠ 0 := div_ne_zero hx0 hDNeZero
    have hE2 := hE Ω F b.1 m (x / algebraMap Ω F c₀) c₀ A (fun e => (h.taylorGaussNorm e).1) hξ h.size.2.1.le h.le
      (fun f hf => by
        obtain ⟨e, he, f', hf', f'', hf'', rfl⟩ := h.split f hf
        refine ⟨e, he, f', hf', f'', hf'', ?_⟩
        have e' : y' = algebraMap Ω F c₀ ^ 2 / x := by rw [eq_div_iff hx0, mul_comm, h.mul, map_pow]
        rw [e', Algebra.smul_def, Algebra.smul_def]
        field_simp) i
    obtain ⟨leadCoeff, hlead⟩ := hL Ω F X.D u (u ^ a) (u ^ a') i s hs.2
    have small := hK Ω F b.1 m (x / algebraMap Ω F c₀) (b.1 c₀) (u • X.D) i h.size.2.1.le
      (by
        rw [Derivation.smul_apply, div_eq_inv_mul x (algebraMap Ω F c₀), ← map_inv₀, ← Algebra.smul_def,
          Derivation.map_smul, smul_comm, smul_eq_mul, hu, div_mul_cancel₀ _ hDNeZero])
      (fun f => by
        have := h.exists_dualising_nodal_derivation2 f
        rwa [Derivation.smul_apply, smul_eq_mul, hu, div_mul_eq_mul_div])
      (hm.gaussSum L Ω F t ht X b m _ h.taylorGaussNorm) _
      (tmul_mul_mem_sums (fun f hf => hE2 (mul_comm f _ ▸ (h.form a ha f hf.1 hf.2).1))
        (fun f hf => hE2 (mul_comm f _ ▸ (h.form a' ha' f hf.1 hf.2).1)) hs.1) leadCoeff
    have e : u ^ a * u ^ a' * u ^ i * jetMap X.D i s = algebraMap Ω F c * (y * u ^ (a + a' + i)) := by
      rw [hgm, Algebra.smul_def, zpow_add₀ hu0, zpow_add₀ hu0, zpow_natCast]
      ring
    have h1 : b.1 c ≠ 0 := by simpa using hc
    have h2 : m (y * u ^ (a + a' + i)) ≠ 0 := by simpa using ⟨hy0, zpow_ne_zero _ (by simpa using hu0)⟩
    rw [hlead, e, map_mul, (h.taylorGaussNorm c).1] at small
    have h3 := neg_log_antitone_of_ne_zero (mul_ne_zero h1 h2) small
    rw [neg_log_mul h1 h2, neg_log_pow] at h3
    have h4 := (h.form (a + a' + i) (by omega) y hy.1 hy.2).2 hgmAux
    have h5 : 0 ≤ size2 (b.1 c₀) := neg_log_nonneg_of_le_one h.size.2.1.le
    have hSizePart := h.size.2.2.1
    have h7 := h.size.2.2.2
    have hValLeBound : (β.2.order3 (M.reduceQuotientByDerivPow X (a + a' + i) y β.1 * S.gen β ^ (a + a' + i)) : ℝ) ≤ N := by exact_mod_cast hLast
    have hMulBound := mul_le_mul_of_nonneg_right hValLeBound (by linarith : 0 ≤ (M.branchLengthPairSum β + η) / 2)
    have hScaledBound := mul_le_mul_of_nonneg_left hSizePart (by positivity : (0 : ℝ) ≤ i)
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : (0 : ℝ) < i + N + 1 := by positivity
  refine (main (ε / (i + N + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ two_pos, mul_div_assoc', div_le_iff₀ hp]
  have : (0 : ℝ) ≤ i + N := by positivity
  nlinarith

end ArithmeticCore.ValuedFunctionFields.riemannRoch
