/- Reading edition
Constructs an arithmetic theta system of dimension eight times that of A with Galois
subgroup of bounded index, whose fixed classes outnumber the rational torsion points of A.
-/

import P.Periods.I.IteratedTorsionBoundSpecification
import P.Periods.R.RationalTorsionReductionToThetaSystems

namespace PeriodLatticeRealization

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber FieldOfDefinitionBounds

open private exists_uniform_residues exists_theta_system from P.Periods.R.RationalTorsionReductionToThetaSystems

theorem exists_thetaSystem_torsion_bound {t : ℕ} {K : AbelianVarietyGalois.ComplexSubfield} [NumberField K] (A : AbelianVarietyGalois.AbelianVariety3 K)
    (ht : AbelianVarietyGalois.dim A + finrank ℚ K ≤ t) : ∃ (Γ : _) (X : ArithmeticThetaSystem (8 * AbelianVarietyGalois.dim A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ levelEightFactorialBound t ∧
        {P : AbelianVarietyGalois.GeometricPoint2 A | IsOfFinAddOrder P ∧ ∀ s : AbelianVarietyGalois.absoluteGaloisGroup K, s • P = P}.encard ≤ X.fix_target_keys.encard := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, π, k⟩ := exists_ab_presentation (g := AbelianVarietyGalois.dim A) (model5 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_uniform_residues (n := Fin (8 * AbelianVarietyGalois.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, hK1Spec, -⟩ := exists_root_of_unity_field (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have hEightNe : (8 : ℕ) ≠ 0 := by norm_num
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion (model5 A) hEightNe
  obtain ⟨L, _, le₂, hL2Spec, fix⟩ := exists_torsion_field_degree_bound
    ((DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 (model5 A))).comp (AbelianVarietyArithmetic.upper_companion le₁)) fin
    ((Torsion5.geometric_divisibility_and_torsion _ (model5 A) _ hEightNe).2.le.trans (Nat.pow_le_pow_right hEightNe.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((GeometricPointStabilizers.exists_common_finite_support fin).imp fun S k γ => k (AbelianVarietyArithmetic.upper_companion le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.exists_extension3 (le₁.trans le₂) fun γ => lift _ ⟨(fix (AbelianVarietyArithmetic.upper_companion le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, hZSpec, fibreInterpInt⟩ := exists_theta_system Y
  choose! a ha using k.jet_block_map_eq_top
  refine ⟨_, Z, stabilizer_index_le_finrank.1, stabilizer_index_le_finrank.2.trans (hL2Spec.trans (Nat.mul_le_mul_left _ (hK1Spec.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => fibreInterpInt _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, hZSpec, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end PeriodLatticeRealization
