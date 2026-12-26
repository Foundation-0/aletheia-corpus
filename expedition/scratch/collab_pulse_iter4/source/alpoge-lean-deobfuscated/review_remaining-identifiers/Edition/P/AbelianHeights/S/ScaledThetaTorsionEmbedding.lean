/- Reading edition
Evaluates theta functions at period points and scaled arguments, shows projective lattice
embeddings survive linear changes and rescaling, and characterizes the scaled period
lattice used for torsion statements.
-/

import P.AbelianHeights.M.ModularHypothesisChainStatements
import P.Periods.E.EvenThetaLevelProjectiveImmersion
import P.Periods.T.ThetaSeriesRatiosSeparatePoints
import P.AdditionalResults.C.ComplexTorusEmbeddingProperties

namespace ArithmeticCore.AbelianHeights2.Dual.ThetaAnalyticFacts

open PeriodLatticeRealization Transcendence.K Transcendence.K.PiIExponential Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem theta_at_period_point {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (a : V (Fin g))
    (b : LayeredIndex (Fin g) M) :
    thetaSeries M Ω (Transcendence.K.remaining_condition Ω a) b = ex (-(hcLe2 a.1 ⬝ᵥ Transcendence.K.remaining_condition Ω a)) * thetaCharacteristicPhase b * translateWitt 1 (point2 b) (thetaChar Ω) a := by
  have e := congrFun (right_jet_eq_weighted_theta_sum (P := (Ω, Transcendence.K.remaining_condition Ω a)) h b) (.inl (.inl true))
  simp only [thetaJetEntry, combinedThetaValue, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, weightedThetaSeries4,
    thetaJetWeight, one_mul] at e
  rw [e, translate_theta_char_eq_tsum h.1, mul_mul_mul_comm, ← ex_add2, neg_add_cancel, ex_zero2, one_mul]

theorem theta_scaled_eq_phase_level {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (w : Fin g → ℂ) (b : LayeredIndex (Fin g) M) :
    thetaSeries M Ω ((M : ℂ) • w) b = thetaCharacteristicPhase b * thetaLevel M Ω w b := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ := P.surjective w
  rw [hP]
  have e₁ : (M : ℂ) • Transcendence.K.remaining_condition Ω a = Transcendence.K.remaining_condition Ω ((M : ℝ) • a) := by
    rw [periodMap_smul, Complex.ofReal_natCast]
  have e₂ : translateWitt 1 (point2 b) (thetaChar Ω) ((M : ℝ) • a) = scaledTranslatedThetaChar M Ω a b := rfl
  rw [e₁, theta_at_period_point h, e₂, CellAssignment.shifted_eq_exp_smul h, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, complexify_smul,
    periodMap_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.ofReal_natCast]
  have e₃ : ex (-((M : ℂ) * ((M : ℂ) * (hcLe2 a.1 ⬝ᵥ Transcendence.K.remaining_condition Ω a)))) * ex ((M : ℂ) ^ 2 * (hcLe2 a.1 ⬝ᵥ Transcendence.K.remaining_condition Ω a)) = 1 := by
    rw [← ex_add2, show -((M : ℂ) * ((M : ℂ) * (hcLe2 a.1 ⬝ᵥ Transcendence.K.remaining_condition Ω a))) + (M : ℂ) ^ 2 * (hcLe2 a.1 ⬝ᵥ Transcendence.K.remaining_condition Ω a) = 0 by ring,
      ex_zero2]
  linear_combination (thetaCharacteristicPhase b * thetaLevel M Ω (Transcendence.K.remaining_condition Ω a) b) * e₃

private theorem embedding_comp_linear_equiv (h : IsProjectiveLatticeEmbedding f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : IsProjectiveLatticeEmbedding (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.hNondegenerate16 z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem mem_scaled_lattice_iff2 {c : ℂ} (hc : c ≠ 0) (z : Fin g → ℂ) :
    z ∈ Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c) ↔ c⁻¹ • z ∈ Λ := by
  simp only [AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [inv_smul_smul₀ hc]
  · exact fun hz => ⟨_, hz, smul_inv_smul₀ hc z⟩

private theorem embedding_rescale (h : IsProjectiveLatticeEmbedding f Λ) {c : ℂ} (hc : c ≠ 0) :
    IsProjectiveLatticeEmbedding (fun z => f (c⁻¹ • z)) (Λ.map (DistribSMul.toAddMonoidHom (Fin g → ℂ) c)) := by
  refine ⟨h.differentiable.comp (by fun_prop), fun z => h.ne_zero _, fun z t a k => ?_,
    fun z w => ?_, ?_⟩
  · have d : fderiv ℂ (fun z => f (c⁻¹ • z)) z t = fderiv ℂ f (c⁻¹ • z) (c⁻¹ • t) := by
      have hd : HasFDerivAt (fun z => f (c⁻¹ • z))
          ((fderiv ℂ f (c⁻¹ • z)).comp (c⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ))) z :=
        (h.differentiable _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c⁻¹)
      rw [hd.fderiv]
      rfl
    have := h.hNondegenerate16 _ _ a (d.symm.trans k)
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hc)
  · rw [h.fibre, mem_scaled_lattice_iff2 hc, smul_sub]
  · obtain ⟨K, hK, hK'⟩ := h.compact
    refine ⟨(c • ·) '' K, hK.image (continuous_const_smul c), fun z => ?_⟩
    obtain ⟨w, hw, hzw⟩ := hK' (c⁻¹ • z)
    exact ⟨c • w, ⟨w, hw, rfl⟩, (mem_scaled_lattice_iff2 hc _).2 (by rwa [smul_sub, inv_smul_smul₀ hc])⟩

def scaledPeriodLattice (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) : AddSubgroup (Fin g → ℂ) :=
  (periodLattice3 τ).map (DistribSMul.toAddMonoidHom (Fin g → ℂ) (M : ℂ))

theorem mem_scaled_period_pair_iff {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) :
    z ∈ scaledPeriodLattice τ M ↔ IsComplexStructure τ M z := by
  simp only [scaledPeriodLattice, AddSubgroup.mem_map, DistribSMul.toAddMonoidHom_apply, periodLattice3,
    AddMonoidHom.mem_range, AddMonoidHom.coe_comp, Function.comp_apply, IsComplexStructure, Dual.remaining_condition]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    show (M : ℂ) • (fromCols τ 1 *ᵥ fun j => ((n j : ℤ) : ℂ)) = _
    rw [← mulVec_smul]
    congr 1
    funext j
    simp

variable [Algebra AlgebraicNumbers3 ℂ]

theorem tor {τ : Matrix (Fin g) (Fin g) ℂ} (hM : 0 < M) (hE : Even M) (hτ : IsAlgebraicPeriod τ) :
    Torsion5.ThetaCoordinateProperties (algebraMap AlgebraicNumbers3 ℂ) (scaledPeriodLattice τ M) (thetaSeries M τ) := by
  have s : CellAssignment τ := hτ.1
  have M₀ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let L : (LayeredIndex (Fin g) M → ℂ) ≃L[ℂ] (LayeredIndex (Fin g) M → ℂ) :=
    .piCongrRight fun b => .unitsEquivAut ℂ (Units.mk0 (thetaCharacteristicPhase b) (ex_ne_zero2 _))
  have hf : (fun z => (L ∘ thetaLevel M τ) ((M : ℂ)⁻¹ • z)) = thetaSeries M τ := by
    funext z b
    conv_rhs => rw [← smul_inv_smul₀ M₀ z]
    rw [theta_scaled_eq_phase_level s]
    exact mul_comm _ _
  have E : IsProjectiveLatticeEmbedding (thetaSeries M τ) (scaledPeriodLattice τ M) := by
    rw [← hf]
    exact embedding_rescale (embedding_comp_linear_equiv (theta_level_projective_immersion s hE hM.ne') L) M₀
  refine ⟨E.differentiable, E.ne_zero, E.fibre, E.hNondegenerate16, E.compact, fun z n n₀ hz => ?_⟩
  obtain ⟨m, hm⟩ := (mem_scaled_period_pair_iff _).1 hz
  obtain ⟨y, κ, hκ⟩ := hτ.2 M (fun j => (M * m j : ℚ) / n) hM
  refine ⟨κ, y, ?_⟩
  have hz' : z = Dual.remaining_condition τ (fun j => (M * m j : ℚ) / n) := by
    have n₀' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n₀
    rw [← inv_smul_smul₀ n₀' z, Nat.cast_smul_eq_nsmul ℂ, hm]
    simp only [Dual.remaining_condition, ← mulVec_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hz']
  exact hκ

end ArithmeticCore.AbelianHeights2.Dual.ThetaAnalyticFacts
