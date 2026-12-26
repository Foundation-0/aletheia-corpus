/- Reading edition
Transforms homogeneous theta polynomials into holomorphic functions with prescribed
lattice translation laws to bound their span dimension by (kN²)ᵍ.
-/

import P.Periods.T.ThetaSeriesRatiosSeparatePoints
import P.AdditionalResults.N.NineModuleCoreAggregatorPart2

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

variable {g N k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (LayeredIndex (Fin g) N) ℂ}

private theorem eval_smul_of_isHomogeneous12 (hG : G.IsHomogeneous k) (c : ℂ) (x : LayeredIndex (Fin g) N → ℂ) :
    eval (fun b => c * x b) G = c ^ k * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ b, d b = k := by
    rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem translated_theta_eq_phase_mul_series (h : CellAssignment Ω) (a : V (Fin g)) (b : LayeredIndex (Fin g) N) :
    thetaCharacteristicPhase b * translateWitt 1 (point2 b) (thetaChar Ω) a = ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a) * thetaSeries N Ω (remaining_condition Ω a) b := by
  have e := congrFun (right_jet_eq_weighted_theta_sum (P := (Ω, remaining_condition Ω a)) h b) (.inl (.inl true))
  simp only [thetaJetEntry, combinedThetaValue, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, weightedThetaSeries4,
    thetaJetWeight, one_mul] at e
  rw [e, translate_theta_char_eq_tsum h.1, ← mul_assoc, ← mul_assoc, mul_comm (ex _) (thetaCharacteristicPhase b)]

private noncomputable def scaledThetaPullback (N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a : V (Fin g)) : ℂ :=
  ex (((k * N ^ 2 : ℕ) : ℝ) * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)) * f ((N : ℂ) • remaining_condition Ω a)

private theorem scaled_pullback_eq_translated_eval (h : CellAssignment Ω) (hG : G.IsHomogeneous k) (a : V (Fin g)) :
    scaledThetaPullback N k Ω (fun z => eval (thetaVector N Ω z) G) a =
      eval (fun b => thetaCharacteristicPhase b * translateWitt 1 (point2 b) (thetaChar Ω) ((N : ℝ) • a)) G := by
  simp only [translated_theta_eq_phase_mul_series h]
  rw [eval_smul_of_isHomogeneous12 hG, scaledThetaPullback, ex, ex, ← Complex.exp_nat_mul]
  simp only [periodMap_smul, Prod.smul_fst, complexify_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  congr 2
  ring

private theorem scaled_pullback_holomorphic (h : CellAssignment Ω) (G : MvPolynomial (LayeredIndex (Fin g) N) ℂ) :
    IsHolomorphicAtIdentity Ω (k * N ^ 2 : ℕ) (scaledThetaPullback N k Ω fun z => eval (thetaVector N Ω z) G) := by
  refine ⟨fun z => eval (thetaVector N Ω ((N : ℂ) • z)) G, ?_, fun a => rfl⟩
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p b hp =>
    simp only [map_mul, eval_X]
    exact hp.fun_mul ((differentiable_theta_series h b).comp (differentiable_id.const_smul (N : ℂ)))

private theorem scaled_pullback_lattice_translation (h : CellAssignment Ω) (hG : G.IsHomogeneous k) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    translateWitt (k * N ^ 2 : ℕ) (localShiftPoint l) (scaledThetaPullback N k Ω fun z => eval (thetaVector N Ω z) G) =
      (-1 : ℂ) ^ ((k * N ^ 2 : ℕ) * (l.1 ⬝ᵥ l.2)) •
        scaledThetaPullback N k Ω fun z => eval (thetaVector N Ω z) G := by
  funext a
  have shift (b : LayeredIndex (Fin g) N) : thetaCharacteristicPhase b * translateWitt 1 (point2 b) (thetaChar Ω) ((N : ℝ) • (a + localShiftPoint l)) =
      ex ((N ^ 2 * (l.1 ⬝ᵥ l.2) : ℤ) - N ^ 2 * (sym (localShiftPoint l) a : ℝ)) *
        (thetaCharacteristicPhase b * translateWitt 1 (point2 b) (thetaChar Ω) ((N : ℝ) • a)) := by
    obtain ⟨u, hu⟩ := PiIExponential.equivariant b
    have e := translateTheta_add_lattice h (point2 b) ((N : ℝ) • a) ((N : ℤ) • l)
    rw [PiIExponential.latticePoint_zsmul, Int.cast_natCast, PiIExponential.sym_smul_right (point2 b), ← PiIExponential.sym_smul_left (point2 b), hu, PiIExponential.sym_latticePoint,
      ← PiIExponential.ex_intCast] at e
    rw [smul_add, e, ← PiIExponential.ex_add, ← PiIExponential.ex_add, mul_left_comm]
    congr 1
    refine PiIExponential.ex_eq_of_sub_even (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1) ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, PiIExponential.sym_smul_left,
      PiIExponential.sym_smul_right]
    push_cast
    ring
  rw [translateWitt, Pi.smul_apply, scaled_pullback_eq_translated_eval h hG, scaled_pullback_eq_translated_eval h hG, funext shift, eval_smul_of_isHomogeneous12 hG, ← mul_assoc,
    ← PiIExponential.ex_intCast, smul_eq_mul, ex, ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem theta_polynomial_finrank_le : ThetaSectionDimensionBound := by
  intro g N k τ hN hk h
  refine Module.finrank_le_of_rank_le (rank_le fun s hs => ?_)
  have form (f : s) : ∃ G : MvPolynomial (LayeredIndex (Fin g) N) ℂ, G.IsHomogeneous k ∧
      f.1.1 = fun z => eval (thetaVector N τ z) G := by
    refine Submodule.span_induction (fun _ hf => hf) ⟨0, isHomogeneous_zero _ _ _, by ext; simp⟩ ?_ ?_ f.1.2
    · rintro _ _ - - ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
      exact ⟨G + G', hG.add hG', by ext; simp⟩
    · rintro c _ - ⟨G, hG, rfl⟩
      exact ⟨C c * G, by simpa using (isHomogeneous_C _ c).mul hG, by ext; simp⟩
  choose G hG e using form
  have bound := CellAssignment.ring_krull_dim_le_of_trdeg_le h (k := k * N ^ 2) (by positivity) (F := fun f : s => scaledThetaPullback N k τ f.1.1)
    (fun f => by rw [e]; exact scaled_pullback_holomorphic h _) (fun f l => by rw [e]; exact scaled_pullback_lattice_translation h (hG f) l) ?_
  · simpa using bound
  rw [Fintype.linearIndependent_iff] at hs ⊢
  refine fun c hc => hs c (Subtype.ext (funext fun z => ?_))
  obtain ⟨P, hP⟩ := CellAssignment.exists_differential_equiv_rat h
  obtain ⟨a, ha⟩ := P.surjective ((N : ℂ)⁻¹ • z)
  have e₁ := congrFun hc a
  rw [hP] at ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, scaledThetaPullback, ha, Pi.zero_apply,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 hN.ne' : (N : ℂ) ≠ 0), mul_left_comm (c _), ← Finset.mul_sum] at e₁
  simpa using (mul_eq_zero.1 e₁).resolve_left (ex_ne_zero2 _)

end PeriodLatticeRealization
