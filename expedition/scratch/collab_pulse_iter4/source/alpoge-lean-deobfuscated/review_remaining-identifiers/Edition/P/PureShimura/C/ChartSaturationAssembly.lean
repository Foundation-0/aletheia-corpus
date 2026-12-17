/- Reading edition
Combines many previously established hypotheses on lifting, étale maps, representatives
and spans to deduce the chart saturation statement used later in the argument.
-/

import P.PureShimura.C.ChartSaturationUnderTranslations
import P.PureShimura.A.AdelicUnitGroupMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.ChartSaturation
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)

theorem chart_saturation_assembled (output : boundedFiberWitnesses) (auxInput5 : ThetaTruncationEstimates) (hPt : ChartSectionDensityFacts) (el : liftingProperty) (eps : EtaleDiagonalIdempotent) (frobeniusLift_package_of_inputs : frobeniusLiftsExist) (chart_frobenius_lift_theorem : FrobeniusStructureExistence) (nb : RepSubgroupConjAndIndex) (span : ModPSpanWitness) (inc : GroupMembershipDescent)
    (estimates_of_frobenius_lift : SubmonoidGenerationCriterion) (conclusion_of_hypotheses : AdmissibleSetClosure) (graded_forms_assembly : AdmissibleEigenvectorWitness) (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) : MatchingSectionsDense :=
  forAllLargePrime_bind (toE (toP inc)) <| forAllLargePrime_bind (toE estimates_of_frobenius_lift) <| forAllLargePrime_bind conclusion_of_hypotheses <| forAllLargePrime_bind graded_forms_assembly <| forAllLargePrime_bind (codeBit_closed ⟨output, auxInput5, hPt, el, eps, frobeniusLift_package_of_inputs, chart_frobenius_lift_theorem, nb, span⟩) <|
    of_forall_large_prime fun D _ p _ e _ h3 _ κ _ graded_forms_assembly _ conclusion_of_hypotheses _ estimates_of_frobenius_lift _ inc k E₀ r M hM a ha U φ I ignoreExtra n g m f v => by
  obtain ⟨c1, c2, -⟩ := conclusion_of_hypotheses k E₀ r
  have hs : ∀ g ∈ frobeniusFixedGroup e.H e.μ e.frobeniusOnValuationRing, g ∈ diagonalEqualizer e k E₀ := fun g m => by
    rcases k.eq_zero_or_pos with rfl | hK6
    · exact c2 g m (.inl fun _ _ => by simp)
    exact (estimates_of_frobenius_lift k ⟨⟨diagonalEqualizer e k E₀, fun a b => c1 _ a _ b⟩, c2 1 ⟨one_mem _, map_one e.frobeniusOnValuationRing.mapMatrix⟩ (.inr (one_mem _))⟩ (fun _ h => h.1) c2
      (graded_forms_assembly k E₀ hK6 r)).ge m
  let J : LocalLiftData e k := ⟨M, hM, a, ha, U, φ, I, ignoreExtra, n⟩
  refine κ.relfinrank_bounds_of_orbit_card r J f fun z s ⟨α, E, al, on⟩ => ?_
  obtain ⟨ε, u, a1, a2, G, b, d1, d2⟩ := κ.mem_roots_map_of_eval_eq_zero r (translation_bound_of_uses_steps al) on
  have P := κ.hasThetaTransport.2.1
  have i : isFiberwiseGroupValued e.H ε := inc _ ε (by
    have := P.2
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)) a1 ℂ (e.w.V.subtype.comp e.ι) (by
    have γ : FiniteGrowthAlgebra.TaggedIndex e.H ℂ := e.hH.1.hRelation3 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨⟨j, h⟩, q, -⟩ := al
    obtain ⟨g₁, m₁, e₁⟩ := B.automorphism_acts_on_chart hkLe3 e (B.mem_localPreimage_iff.1 (B.mem_preimage_of_close h3 hAlgebra2 coordStepRel_spec (mem_gen_of_admissible h) (q := ⟨⟨3, Nat.prime_three⟩, h3.ne⟩) (j := 1)
      one_lt_two fun i j => by
        rw [pow_one, ← adelic_map_one]
        exact congruentMod_of_eqv e.local_spec_transfer.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.hPowLe45 (Eq.dvd (Eq.symm c))⟩)) on
    obtain ⟨g₀, m₀, e₀⟩ := f.inner_frame_apply_eq_matrix_sum _ a ha _ _ E on
    obtain ⟨h₀, n₀, -, f₀⟩ := γ.G_le_units m₀
    obtain ⟨h₁, n₁, f₁, -⟩ := γ.G_le_units m₁
    have : netParams e ε * g₁ = t * h₀ := left_cancel_of_onChart on (by
      rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, Matrix.mul_assoc, ← Matrix.mul_assoc h₀, f₀, Matrix.one_mul])
    change netParams e ε ∈ _
    rw [← mul_one (netParams e ε), ← f₁, ← mul_assoc, this]
    exact mul_mem (mul_mem (FiniteGrowthAlgebra.T_le_G ht) n₀) n₁)
  obtain ⟨V, I', π, t, -⟩ := κ.activeTorusProduct J
  obtain ⟨y, ⟨hyFirst, y2⟩, -⟩ := t.un _ _ z G _ _ P κ.ignoreExtra b i a2 contraction_weightScaling d1
  obtain ⟨x, ⟨x1, hxSecond⟩, -⟩ := t.un _ _ z G _ _ P κ.ignoreExtra b (map15 I.fr.1 z) (isWeightTriangular_map I.fr.2.1 z) (contraction_map z I.ok.2.2) d2
  obtain ⟨g', m', c⟩ := t.tr _ y x P κ.hasThetaTransport.2.2.1.isPrime (hyFirst.trans x1.symm)
  rw [← t.hm.1.comp_j_eq, hyFirst, show z.comp J.U.j = _ from s] at c
  refine κ.change_support_weight_bound (J := J) r m (hs _ (mul_mem_fixedMatrices (inv_mem_fixedMatrices κ.hRelation3 m) m')) ⟨s, α, E, ε, translation_bound_of_uses_steps al, on, u, ?_⟩ f v
  rw [mul_nonsing_inv_cancel_left _ _ (bounded_det2 (isLatticeAutomorphism_weightZero κ.hRelation3 m))]
  exact congrMod_trans (congrMod_symm hxSecond) (congrMod_trans c (congrMod_mul_left g' y2))

end PureShimura2.FrobeniusChartsAndTransfer.ChartSaturation
