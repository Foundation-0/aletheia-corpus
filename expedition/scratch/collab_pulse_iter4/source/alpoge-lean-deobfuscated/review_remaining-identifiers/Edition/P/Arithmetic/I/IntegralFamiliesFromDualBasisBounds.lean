/- Reading edition
When the index type is a subsingleton, use independence of parameter powers to construct integral
families. In the other case, apply valuation estimates for the coefficients of regular differentials.
-/

module
public import P.Arithmetic.R.RationalValueReductionStatements
public import P.Consequences.R.RegularDifferentialsFromTraceDuality
public import P.Arithmetic.U.UniformizerDifferentialSpan
public import P.Arithmetic.U.UniformizerDerivativeAtPolynomialPrime
public import P.Arithmetic.U.UniformizerExistenceProof

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField ArithmeticResults.Curves2 ArithmeticCore.HankelDeterminantsAndCurves

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem is_integral_of_mem_subalgebra2 {S : Subalgebra k K} {z : K} (hz : z ∈ S) : IsIntegral S z :=
  isIntegral_algebraMap (R := S) (x := (⟨z, hz⟩ : S))

theorem valuation_t_mul_deriv_lt_one (𝓑 : IntegralBasisData k K) {O : ValuationSubring K}
    (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) {u : K} (hu : u ∈ O) :
    O.valuation (𝓑.t * 𝓑.D u) < 1 := by
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hTrans := 𝓑.transcendental
  have htNeZero : 𝓑.t ≠ 0 := hTrans.ne_zero
  obtain ⟨π, hπ⟩ := uniformizer_exists k K 𝓑.t hTrans hfin O hO ⟨𝓑.t, ht⟩
  have hPiTranscendental : Transcendental k π := RegularDifferentialCriterion.uniformizer_transcendental3 hO hπ
  have hFinite : FiniteDimensional k⟮π⟯ K := UniformizerDifferentialGeneration.finite_dimensional_adjoin_transcendental2 hTrans hfin hPiTranscendental
  have hInvTrans : Transcendental k 𝓑.t⁻¹ := fun h => hTrans (IsAlgebraic.inv_iff.1 h)
  have hFiniteAdjoinInv : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [TraceToDifferentialBasis.adjoin_inv_eq_adjoin2]; exact hfin
  have hInvMem : 𝓑.t⁻¹ ∈ O := (O.mem_or_inv_mem 𝓑.t).resolve_left ht
  have hylt : O.valuation 𝓑.t⁻¹ < 1 := by
    have h1 : 1 < O.valuation 𝓑.t := by
      by_contra h
      exact ht ((O.valuation_le_one_iff _).1 (not_lt.1 h))
    exact (Valuation.one_lt_val_iff _ htNeZero).1 h1
  have hModel : TowerMatchesFrame k K 𝓑.t⁻¹ X O := ⟨hO, hInvMem, by rwa [aeval_X]⟩
  have hResult := (establish_uniformizer_derivative_bound d_mem_uniformizer_span k K 𝓑.t⁻¹ X O π hInvTrans hFiniteAdjoinInv irreducible_X hModel hπ).1
  have hDuEqSmul := UniformizerDerivativeBound.d_eq_directional_derivative_smul hTrans
    (UniformizerDerivativeBound.parameter_differential_ne_zero_spans hPiTranscendental).1 u
  have hDPiEqSmul := UniformizerDerivativeBound.d_eq_directional_derivative_smul hTrans
    (UniformizerDerivativeBound.parameter_differential_ne_zero_spans hInvTrans).1 π
  have hau := d_mem_uniformizer_span k K 𝓑.t hTrans hfin O π hO hπ u hu
  set a := differentialRatio k K π u
  set b := differentialRatio k K 𝓑.t⁻¹ π
  have e1 : 𝓑.D u = a * 𝓑.D π := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential hDuEqSmul
  have e2 : 𝓑.D π = b * 𝓑.D 𝓑.t⁻¹ := by
    simpa using congrArg 𝓑.D.liftKaehlerDifferential hDPiEqSmul
  have hDInv : 𝓑.D 𝓑.t⁻¹ = -(𝓑.t ^ 2)⁻¹ := by
    rw [Derivation.leibniz_inv, 𝓑.hTrans4, smul_eq_mul, mul_one, inv_pow]
  have hw : -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) ∈ O := O.neg_mem _ (O.mul_mem _ _ hau hResult)
  have heq : 𝓑.t * 𝓑.D u = π * -(a * (b * aeval 𝓑.t⁻¹ (X : k[X]) / π)) := by
    rw [e1, e2, hDInv, aeval_X]
    field_simp [hπ.2.1]
  have hmem : 𝓑.t * 𝓑.D u ∈ O := heq ▸ O.mul_mem _ _ hπ.1 hw
  exact (hπ.2.2 _ hmem).2 ⟨_, hw, heq⟩

theorem valuation_t_mul_regular_coeff_lt_one (𝓑 : IntegralBasisData k K) {s : K} (hs : IsRegularDifferentialCoeff k 𝓑.t s)
    {O : ValuationSubring K} (hO : ∀ c : k, algebraMap k K c ∈ O) (ht : 𝓑.t ∉ O) :
    O.valuation (𝓑.t * s) < 1 := by
  let lam : Ω[K⁄k] →ₗ[K] K := 𝓑.D.liftKaehlerDifferential
  have hLamEq : lam (s • KaehlerDifferential.D k K 𝓑.t) = s := by simp [lam, 𝓑.hTrans4]
  suffices h : ∀ w ∈ Submodule.span k
      {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}, O.valuation (𝓑.t * lam w) < 1 by
    have := h _ (TraceToDifferentialBasis.regular_differential_mem_local_span hs O hO)
    rwa [hLamEq] at this
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hz
    have e1 : lam (c • KaehlerDifferential.D k K u) = c * 𝓑.D u := by simp [lam]
    rw [e1, mul_left_comm, map_mul]
    have h1 := (O.valuation_le_one_iff _).2 hc
    calc _ ≤ 1 * O.valuation (𝓑.t * 𝓑.D u) := by gcongr
      _ < 1 := by simpa using valuation_t_mul_deriv_lt_one             𝓑 hO ht hu
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    rw [map_add, mul_add]
    exact Valuation.map_add_lt _ h₁ h₂
  | smul c z _ hz =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_left_comm, map_mul]
    have h1 : O.valuation (algebraMap k K c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
    calc _ ≤ 1 * O.valuation (𝓑.t * lam z) := by gcongr
      _ < 1 := by simpa using hz

theorem linearIndependent_pow_smul_basis (𝓑 : IntegralBasisData k K) :
    LinearIndependent k fun p : ℕ × Fin (𝓑.m + 1) => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2 :=
  linearIndependent_smul (R := k) (S := k⟮𝓑.t⟯) (A := K)
    (TraceToDifferentialBasis.gen_powers_linearIndependent 𝓑.transcendental) 𝓑.ω.linearIndependent

theorem eq_of_nonzero_degree_ne_one (𝓑 : IntegralBasisData k K) (hsub : Subsingleton 𝓑.Index2) {l l' : Fin (𝓑.m + 1)}
    (hl : l ≠ 0) (hl' : l' ≠ 0) (hd : 𝓑.d l ≠ 1) (hd' : 𝓑.d l' ≠ 1) : l = l' := by
  have h1 := 𝓑.d_pos l hl
  have h2 := 𝓑.d_pos l' hl'
  have := Subsingleton.elim (α := 𝓑.Index2) ⟨l, ⟨0, by omega⟩⟩ ⟨l', ⟨0, by omega⟩⟩
  exact congrArg Sigma.fst this

def integralFamilyIndex (𝓑 : IntegralBasisData k K) (l : Fin (𝓑.m + 1)) : ℕ × Fin (𝓑.m + 1) :=
  if l = 0 then (1, 0) else if 𝓑.d l = 1 then (0, l) else (0, 0)

theorem integralFamilyIndex_injective (𝓑 : IntegralBasisData k K) (hsub : Subsingleton 𝓑.Index2) : Function.Injective (integralFamilyIndex 𝓑) := by
  intro l l' h
  unfold integralFamilyIndex at h
  by_cases h0 : l = 0 <;> by_cases hZero10 : l' = 0 <;> by_cases h1 : 𝓑.d l = 1 <;> by_cases hDegOne3 : 𝓑.d l' = 1 <;>
    simp_all [Prod.ext_iff]
  all_goals first
    | exact eq_of_nonzero_degree_ne_one 𝓑 hsub h0 hZero10 h1 hDegOne3
    | exact (h0 h.symm).elim
    | exact (hZero10 h).elim
    | skip

theorem exists_independent_integral_family (𝓑 : IntegralBasisData k K) (hsub : Subsingleton 𝓑.Index2) :
    ∃ φ : Fin (Module.finrank k⟮𝓑.t⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = 𝓑.t) ∧ ∀ i,
      IsIntegral (Algebra.adjoin k {𝓑.t}) (φ i) ∧ IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) (φ i / 𝓑.t) := by
  have hr : Module.finrank k⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hScalarCondition : 𝓑.t ≠ 0 := 𝓑.transcendental.ne_zero
  let F : ℕ × Fin (𝓑.m + 1) → K := fun p => AdjoinSimple.gen k 𝓑.t ^ p.1 • 𝓑.ω p.2
  have hFEval : ∀ l, F (integralFamilyIndex 𝓑 l) = if l = 0 then 𝓑.t else if 𝓑.d l = 1 then 𝓑.ω l else 1 := by
    intro l
    unfold integralFamilyIndex
    split_ifs <;> simp [F, Algebra.smul_def, 𝓑.atZero]
  refine ⟨F ∘ integralFamilyIndex 𝓑 ∘ Fin.cast hr, ?_, ⟨Fin.cast hr.symm 0, ?_⟩, fun i => ?_⟩
  · exact ((linearIndependent_pow_smul_basis 𝓑).comp _ (integralFamilyIndex_injective 𝓑 hsub)).comp _ (Fin.cast_injective hr)
  · simp [hFEval]
  · simp only [Function.comp_apply, hFEval]
    set l := Fin.cast hr i
    split_ifs with h0 h1
    · exact ⟨is_integral_of_mem_subalgebra2 (Algebra.self_mem_adjoin_singleton k _), by rw [div_self hScalarCondition]; exact isIntegral_one⟩
    · refine ⟨TraceToDifferentialBasis.omega_is_integral 𝓑 l, ?_⟩
      have := TraceToDifferentialBasis.scaled_basis_isIntegral_inv 𝓑 l
      rwa [h1, pow_one] at this
    · exact ⟨isIntegral_one, by rw [one_div]; exact is_integral_of_mem_subalgebra2 (Algebra.self_mem_adjoin_singleton k _)⟩

theorem integral_dichotomy_from_basis_bounds : IntegralDichotomyFromDualBasisBounds := by
  intro _ hSE hInstance hConclusion k K _ _ _ _ x hx hfin hconst
  obtain ⟨𝓑, rfl, hBasisSpec⟩ := hSE k K ⟨⟨x, hx, hfin⟩, hconst⟩ x hx
  by_cases hsub : Subsingleton 𝓑.Index2
  · exact Or.inl (exists_independent_integral_family 𝓑 hsub)
  · obtain ⟨a, b, hab⟩ := (not_subsingleton_iff_nontrivial.1 hsub).exists_pair_ne
    have hinj : Function.Injective ![a, b] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    refine Or.inr ⟨𝓑.s ∘ ![a, b], (hConclusion k K 𝓑).1.comp _ hinj, fun i => ⟨?_, fun O hO ht => ?_⟩⟩
    · exact (hInstance k K 𝓑.t _ 𝓑.transcendental hfin).1
        fun O hO _ => TraceToDifferentialBasis.regular_differential_mem_local_span (hBasisSpec _) O hO
    · exact valuation_t_mul_regular_coeff_lt_one 𝓑 (hBasisSpec _) hO ht

end ArithmeticCore.Deduction2.RationalValues2
