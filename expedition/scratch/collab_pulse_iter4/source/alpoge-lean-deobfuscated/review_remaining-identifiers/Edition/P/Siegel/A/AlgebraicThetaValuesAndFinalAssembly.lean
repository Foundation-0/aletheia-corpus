/- Reading edition
Shows exponential values at rational points are algebraic and algebraic numbers are
countable and algebraically closed, then combines several structural inputs into the final
numerical bound.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

namespace Siegel2

open Complex Matrix

variable {g : ℕ}

private lemma exp_int_eq_one (n : ℤ) : ex (n : ℂ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma int_congruence_of_exp_eq {M : ℕ} (hM : 0 < M) {k : ℤ}
    (h : ex (1 / (2 * M ^ 2)) = ex (k / (2 * M ^ 2))) : ∃ n : ℤ, k = 1 + 2 * M ^ 2 * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (k : ℂ) = 1 + 2 * M ^ 2 * (-n : ℤ) := by
    field_simp at hn
    push_cast
    linear_combination -hn
  exact_mod_cast hk

private lemma theta_value_algebraic {M : ℕ} (hM : 0 < M) : seq2 M ∈ F.AlgNumbers := by
  show seq2 M ∈ algebraicClosure ℚ ℂ
  rw [mem_algebraicClosure_iff']
  have hn : 0 < 2 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : seq2 M ^ (2 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold seq2 ex
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  rw [h1]
  exact isIntegral_one

private lemma algebraic_numbers_countable2 : Countable F.AlgNumbers := by
  have : (F.AlgNumbers : Set ℂ) = {x : ℂ | IsAlgebraic ℚ x} := by
    ext x
    exact mem_algebraicClosure_iff
  exact Set.Countable.to_subtype (this ▸ Algebraic.countable ℚ ℂ)

private lemma mem_of_isAlgebraic_over_algebraic {x : ℂ} (hx : IsAlgebraic F.AlgNumbers x) : x ∈ F.AlgNumbers := by
  have hx' : x ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 hx
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact y.2

end Siegel2

theorem Siegel2.AnalyticInputs2.main_bound_of_component_statements : Siegel2.SpecialPointsCountableRigid → Siegel2.ThetaTranslationAndLevelMonotonicity → Siegel2.InertiaFiniteness → Siegel2.F.GaloisTransitivity → Siegel2.ThetaGaloisTransportAndAlgebraicity := by
  intro hLogSixteenPos hDegree hInertia hDomainAut g M hM exists_point_lift
  have key : ∀ σ : ℂ ≃+* ℂ, σ (Siegel2.seq2 M) = Siegel2.seq2 M → ∀ p ∈ Siegel2.siegelProof g, ∃ p' u, Siegel2.GaloisCompatibleData σ p p' u ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c, σ (Siegel2.thetaConstantAtLevel M p c) = κ * Siegel2.thetaConstantAtLevel M p' c := by
    intro σ hσ p hp
    obtain ⟨p', u, hNewPrime, k, hu, hk⟩ := exists_point_lift σ p hp
    refine ⟨p', u, hNewPrime, ?_⟩
    obtain ⟨n, rfl⟩ := Siegel2.int_congruence_of_exp_eq hM (hσ.symm.trans hk)
    obtain ⟨κ, hκ, hWitness⟩ := hNewPrime.val
    refine ⟨κ, hκ, fun c => ?_⟩
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    let y : Siegel2.SymplecticIndex g → ℤ := fun i => ((c i : ℕ) : ℤ)
    let m : Siegel2.SymplecticIndex g → ℤ := Sum.elim (fun j => 2 * (M : ℤ) * n * y (.inl j)) fun _ => 0
    have h1 := hWitness M (2 * M ^ 2) (by positivity) dvd_rfl y
    have hy : (fun i => ((y i : ℤ) : ℚ) / M) = fun i => ((c i : ℕ) : ℚ) / M := by
      funext i; simp [y]
    have hw : (fun i => ((Matrix.mulVec (u (2 * M ^ 2)) y i : ℤ) : ℚ) / M) =
        fun i => ((c i : ℕ) : ℚ) / M + m i := by
      funext i
      rw [hu]
      rcases i with j | j
      · simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, m, y, Function.comp_apply]
        push_cast
        field_simp
      · simp [m, y, Matrix.fromBlocks_mulVec]
    have h2 := (hDegree g).1 p' (fun i => ((c i : ℕ) : ℚ) / M) m
    have h3 : ((∑ j : Fin g, (((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inr j) : ℂ) -
        ((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inl j) : ℂ) +
        (m (.inl j) : ℂ) * (m (.inr j) : ℂ))) / 2) =
        ((-∑ j : Fin g, n * y (.inr j) * y (.inl j) : ℤ) : ℂ) := by
      have hMNeZero : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [m, y, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      ring
    rw [h3, Siegel2.exp_int_eq_one, one_mul] at h2
    rw [hy, hw] at h1
    unfold Siegel2.thetaConstantAtLevel
    rw [h1, h2]
  refine ⟨fun σ hσ p hp => ?_, fun p hp c₀ c => ?_⟩
  · obtain ⟨p', u, hNewPrime, κ, hκ, hWitness⟩ := key σ hσ p hp
    refine ⟨p', u, hNewPrime, hp, hNewPrime.tgt, κ⁻¹, inv_ne_zero hκ, ?_⟩
    funext c
    simp [hWitness c, hκ]
  · have hE := Siegel2.algebraic_numbers_countable2
    refine Siegel2.mem_of_isAlgebraic_over_algebraic ((hDomainAut Siegel2.F.AlgNumbers hE).2.1 _ ?_)
    refine ((hLogSixteenPos g).1.image fun q => Siegel2.valueRatio M c₀ q c).mono ?_
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨p', u, hNewPrime, κ, hκ, hWitness⟩ := key σ (hσ _ (Siegel2.theta_value_algebraic hM)) p hp.1
    refine ⟨p', hInertia g σ p p' u hNewPrime hp, ?_⟩
    simp only [Siegel2.valueRatio, map_div₀, hWitness]
    rw [mul_div_mul_left _ _ hκ]
