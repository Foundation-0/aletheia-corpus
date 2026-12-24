/- Reading edition
Combines polynomial decomposition over the ground field, holomorphic extension by zero on
clopen sets and affine evaluation identities to establish the affine cover condition.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2

section Lemmas

variable {n : ℕ}

private lemma sum_norm_sq_nonneg28 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma sum_norm_sq_const_mul {ι : Type} [Fintype ι] (d : ℂ) (v : ι → ℂ) :
    normSq2 (fun i => d * v i) = ‖d‖ ^ 2 * normSq2 v := by
  simp only [normSq2, norm_mul, mul_pow, Finset.mul_sum]

private lemma differentiable_mv_polynomial_eval (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : ComplexVec n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (ComplexVec n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma exists_independent_coeff_expansion2 (k : Type) [Field k] [Algebra k ℂ]
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (F : Fin N → Polynomial (MvPolynomial (Fin n) k)), LinearIndependent k c ∧
      S = ∑ i, Polynomial.C (MvPolynomial.C (c i)) * complexifyPolynomial (F i) := by
  classical
  set T : Finset ℂ := S.support.biUnion fun r => (S.coeff r).support.image fun m => (S.coeff r).coeff m
  set V : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  set b := Module.finBasis k V
  set co : ℂ → Fin (Module.finrank k V) → k := fun z i => if hz : z ∈ V then b.repr ⟨z, hz⟩ i else 0
  have hBasisRepr : ∀ z ∈ V, ∑ i, (b i : ℂ) * algebraMap k ℂ (co z i) = z := by
    intro z hz
    have h2 := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    conv_rhs => rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [co, hz, ↓reduceDIte]
    rw [Algebra.smul_def, mul_comm]
  let W : AddSubmonoid (Polynomial (MvPolynomial (Fin n) ℂ)) :=
    { carrier := {P | ∃ F : Fin (Module.finrank k V) → Polynomial (MvPolynomial (Fin n) k),
        P = ∑ i, Polynomial.C (MvPolynomial.C (b i : ℂ)) * complexifyPolynomial (F i)}
      add_mem' := by
        rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
        exact ⟨F + G, by simp [complexifyPolynomial, Polynomial.map_add, mul_add, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp [complexifyPolynomial]⟩ }
  have hmono : ∀ (r : ℕ) (v : Fin n →₀ ℕ) (z : ℂ), z ∈ V →
      Polynomial.monomial r (MvPolynomial.monomial v z) ∈ W := by
    intro r v z hz
    refine ⟨fun i => Polynomial.monomial r (MvPolynomial.monomial v (co z i)), ?_⟩
    simp only [complexifyPolynomial, Polynomial.map_monomial, MvPolynomial.map_monomial, Polynomial.C_mul_monomial,
      MvPolynomial.C_mul_monomial]
    rw [← map_sum, ← map_sum, hBasisRepr z hz]
  have hS : S ∈ W := by
    rw [S.as_sum_support]
    refine AddSubmonoid.sum_mem _ fun r hr => ?_
    rw [(S.coeff r).as_sum, map_sum]
    refine AddSubmonoid.sum_mem _ fun v hvMem => hmono r v _ (Submodule.subset_span ?_)
    exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image.2 ⟨v, hvMem, rfl⟩⟩
  obtain ⟨F, hF⟩ := hS
  exact ⟨Module.finrank k V, fun i => (b i : ℂ), F, b.linearIndependent.map' V.subtype V.ker_subtype, hF⟩

private lemma holomorphic_indicator_of_embedding {X : Type} [TopologicalSpace X] [Nonempty X] (Z : PeriodRepresentation n)
    (e : X → ComplexVec n × ℂ) (he : Topology.IsEmbedding e) (hrange : range e = Z.periodPoints2) {Ω : Set X}
    (hPos22 : IsClopen Ω) (H : X → ℂ)
    (hH : ∀ (O : Set (ComplexVec n)) (σ : ComplexVec n → X), IsOpen O → ContinuousOn σ O →
      (∀ ζ ∈ O, σ ζ ∈ Ω ∧ (e (σ ζ)).1 = ζ) → DifferentiableOn ℂ (H ∘ σ) O) :
    Z.isHolomorphicOnBranches fun p => Ω.indicator H (Function.invFun e p) := by
  intro U' t' ⟨hU', ht', hEqOn⟩
  set σ : ComplexVec n → X := fun ζ => Function.invFun e (ζ, t' ζ) with hσ
  have hSectionEq : ∀ ζ ∈ U', e (σ ζ) = (ζ, t' ζ) := fun ζ hζ =>
    Function.invFun_eq (show (ζ, t' ζ) ∈ range e from hrange ▸ hEqOn ζ hζ)
  have hSigmaCont : ContinuousOn σ U' :=
    he.isInducing.continuousOn_iff.2 ((continuousOn_id.prodMk ht'.continuousOn).congr fun ζ hζ => hSectionEq ζ hζ)
  intro ζ hζ
  by_cases hSigmaMem3 : σ ζ ∈ Ω
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ω) := hSigmaCont.isOpen_inter_preimage hU' hPos22.isOpen
    have hd := hH _ σ hO (hSigmaCont.mono inter_subset_left) fun ζ' h' => ⟨h'.2, by rw [hSectionEq ζ' h'.1]⟩
    refine ((hd.differentiableAt (hO.mem_nhds ⟨hζ, hSigmaMem3⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, hSigmaMem3⟩) fun ζ' h' => Set.indicator_of_mem (show σ ζ' ∈ Ω from h'.2) H
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ωᶜ) := hSigmaCont.isOpen_inter_preimage hU' hPos22.isClosed.isOpen_compl
    refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, hSigmaMem3⟩) fun ζ' h' => Set.indicator_of_notMem (show σ ζ' ∉ Ω from h'.2) H

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma fraction_value_mul (ξ : Fin n → K) (t : K) (A B : Polynomial (MvPolynomial (Fin n) k)) :
    evalPolynomialAtParams ξ t (A * B) = evalPolynomialAtParams ξ t A * evalPolynomialAtParams ξ t B := by
  simp only [evalPolynomialAtParams, Polynomial.eval₂_mul]

private lemma fraction_value_const (ξ : Fin n → K) (t : K) (q : MvPolynomial (Fin n) k) :
    evalPolynomialAtParams ξ t (Polynomial.C q) = MvPolynomial.aeval ξ q := by
  simp only [evalPolynomialAtParams, Polynomial.eval₂_C]; rfl

variable [Algebra k ℂ]

private lemma val_zero11 {R : Subalgebra k K} (φ : ComplexPoint R) : φ.val (0 : K) = 0 := by
  unfold ComplexPoint.val
  simp only [R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma val_mul51 {R : Subalgebra k K} (φ : ComplexPoint R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  unfold ComplexPoint.val
  simp only [R.mul_mem hx hy, hx, hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_pow_mul {R : Subalgebra k K} (φ : ComplexPoint R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (m : ℕ) :
    φ.val (x ^ m * y) = φ.val x ^ m * φ.val y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, val_mul51 φ hx (R.mul_mem (R.pow_mem hx m) hy), ih, pow_succ', mul_assoc]

end Lemmas

theorem affine_cover_condition_reduction : AffineCoverConditionReduction := by
  intro hCardGrowth dominating_valuation_eq_local_ring points k K _ _ _ _ n ξ t Δ Z fibreInterpInt Ω hPos22 h minConjHeight hPairingNe
  obtain ⟨hEmbedding, hrange, hΔ, hPointsSpec, hEval⟩ := points k K n ξ t Δ Z fibreInterpInt
  obtain ⟨φ₀, hPhiMem8, hφ₀⟩ := hPairingNe
  have : Nonempty (ComplexPoint (primitiveAlgebra ξ t Δ)) := ⟨φ₀⟩
  set e : ComplexPoint (primitiveAlgebra ξ t Δ) → ComplexVec n × ℂ := fun φ => (φ.evalFamily ξ, φ.val t) with heDef2
  have hinj : Function.Injective e := hEmbedding.injective
  have hdisc : Z.additional_joint_input_proof = MvPolynomial.map (algebraMap k ℂ) Δ := fibreInterpInt.1
  have hEMem : ∀ φ, e φ ∈ Z.periodPoints2 := fun φ => hrange ▸ mem_range_self φ
  have hEvalNeZero : ∀ φ, MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ≠ 0 := fun φ => (hEMem φ).2
  have hDeltaMem : MvPolynomial.aeval ξ Δ ∈ primitiveAlgebra ξ t Δ := by
    simpa [fraction_value_const] using (hPointsSpec (Polynomial.C Δ)).1
  have hδ : ∀ φ : ComplexPoint (primitiveAlgebra ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof := by
    intro φ
    have h1 := (hPointsSpec (Polynomial.C Δ)).2 φ
    rw [fraction_value_const] at h1
    rw [h1, hdisc]
    simp [evalAt4, complexifyPolynomial, e]
  obtain ⟨e₀, he₀⟩ := hCardGrowth n Z
  obtain ⟨baseExp, a, C, hC⟩ := minConjHeight
  set H₀ : ComplexPoint (primitiveAlgebra ξ t Δ) → ℂ := fun φ => MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ^ a * h φ with hInitialHeightNonneg
  set H : ComplexVec n × ℂ → ℂ := fun p => Ω.indicator H₀ (Function.invFun e p) with hH
  have hHIndicator : ∀ φ, H (e φ) = Ω.indicator H₀ φ := fun φ => by
    simp only [H, Function.leftInverse_invFun hinj φ]
  have hHSpec10 : Z.isHolomorphicOnBranches H := by
    refine holomorphic_indicator_of_embedding Z e hEmbedding hrange hPos22 H₀ fun O σ hO hσ hSigmaSpec => ?_
    have hs : DifferentiableOn ℂ (h ∘ σ) O :=
      baseExp O σ ⟨hO, hσ, fun ζ hζ => ⟨(hSigmaSpec ζ hζ).1, (hSigmaSpec ζ hζ).2⟩⟩
    refine (((differentiable_mv_polynomial_eval Z.additional_joint_input_proof).pow a).differentiableOn.mul hs).congr fun ζ hζ => ?_
    simp only [Function.comp_apply, H₀, (hSigmaSpec ζ hζ).2]
    rfl
  have hPolynomialGrowth : ∃ (B : ℝ) (b : ℕ), ∀ p ∈ Z.periodPoints2, ‖H p‖ ≤ B * (1 + normSq2 p.1) ^ b := by
    refine ⟨max C 0, a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1), ?_⟩
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hpos : 0 ≤ (1 + normSq2 (e φ).1) ^ (a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1)) := by
      have := sum_norm_sq_nonneg28 (e φ).1
      positivity
    rw [hHIndicator]
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ]
      have h1 := hC φ hφ
      simp only [H₀, norm_mul, norm_pow, hdisc]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact mul_nonneg (le_max_right _ _) hpos
  obtain ⟨S, -, hS⟩ := he₀ H hHSpec10 hPolynomialGrowth
  obtain ⟨N, c, F, hc, hFSpec⟩ := exists_independent_coeff_expansion2 k S
  have hsum : ∀ φ : ComplexPoint (primitiveAlgebra ξ t Δ), ∑ i, c i * φ.val (evalPolynomialAtParams ξ t (F i)) =
      MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ^ e₀ * Ω.indicator H₀ φ := by
    intro φ
    have h1 := hS (e φ) (hEMem φ)
    rw [hHIndicator] at h1
    rw [← h1, hFSpec]
    simp only [evalAt4, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hPointsSpec (F i)).2 φ]
    rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, evalPolynomialAtParams ξ t (F i) ≠ 0 := by
    by_contra! imported_bound_spec
    have h1 := hsum φ₀
    have hPhiOmega : φ₀ ∈ Ω := hPhiMem8
    rw [Set.indicator_of_mem hPhiOmega, show H₀ φ₀ = MvPolynomial.eval (e φ₀).1 Z.additional_joint_input_proof ^ a * h φ₀ from rfl] at h1
    simp only [imported_bound_spec, val_zero11, mul_zero, Finset.sum_const_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (hEvalNeZero φ₀)) (mul_ne_zero (pow_ne_zero _ (hEvalNeZero φ₀)) hφ₀) h1.symm
  refine ⟨evalPolynomialAtParams ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a), div_ne_zero hi₀ (pow_ne_zero _ hΔ), ?_⟩
  intro ι _ _ g s B hg hs hB
  obtain ⟨m, ⟨hEvalS, hEvalG⟩, hG⟩ := ((hEval s hs).and (eventually_all.2 fun j => hEval (g j) (hg j))).exists
  choose G hG using hG
  have hFracMul : ∀ i, evalPolynomialAtParams ξ t (F i * hEvalS) = evalPolynomialAtParams ξ t (F i) * (MvPolynomial.aeval ξ Δ ^ m * s) := fun i => by
    rw [fraction_value_mul, hEvalG]
  have hFracG : ∀ j, evalPolynomialAtParams ξ t (Polynomial.C (Δ ^ (e₀ + a)) * G j) =
      MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) * g j := fun j => by
    rw [fraction_value_mul, fraction_value_const, hG j, map_pow, pow_add _ (e₀ + a) m, mul_assoc]
  have hbound : ∀ p ∈ Z.periodPoints2, ‖∑ i, c i * evalAt4 (complexifyPolynomial (F i * hEvalS)) p‖ ^ 2 ≤
      max B 0 * normSq2 fun j => evalAt4 (complexifyPolynomial (Polynomial.C (Δ ^ (e₀ + a)) * G j)) p := by
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hL : ∑ i, c i * evalAt4 (complexifyPolynomial (F i * hEvalS)) (e φ) =
        MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ^ e₀ * Ω.indicator H₀ φ *
          (MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ^ m * φ.val s) := by
      rw [← hsum φ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (hPointsSpec (F i * hEvalS)).2 φ, hFracMul, val_mul51 φ (hPointsSpec (F i)).1 (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hDeltaMem m) hs),
        val_pow_mul φ hDeltaMem hs, hδ, mul_assoc]
    have hR : (fun j => evalAt4 (complexifyPolynomial (Polynomial.C (Δ ^ (e₀ + a)) * G j)) (e φ)) =
        fun j => MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ^ (e₀ + a + m) * φ.val (g j) := by
      funext j
      rw [← (hPointsSpec _).2 φ, hFracG, val_pow_mul φ hDeltaMem (hg j), hδ]
    rw [hL, hR, sum_norm_sq_const_mul]
    have hpos : 0 ≤ ‖MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ^ (e₀ + a + m)‖ ^ 2 := by positivity
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ, show H₀ φ = MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ^ a * h φ from rfl]
      have h1 : ∀ δ : ℂ, δ ^ e₀ * (δ ^ a * h φ) * (δ ^ m * φ.val s) = δ ^ (e₀ + a + m) * (h φ * φ.val s) :=
        fun δ => by ring
      rw [h1, norm_mul, mul_pow]
      calc ‖MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ^ (e₀ + a + m)‖ ^ 2 * ‖h φ * φ.val s‖ ^ 2
          ≤ ‖MvPolynomial.eval (e φ).1 Z.additional_joint_input_proof ^ (e₀ + a + m)‖ ^ 2 * (max B 0 * normSq2 (φ.evalFamily g)) :=
            mul_le_mul_of_nonneg_left ((hB φ hφ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sum_norm_sq_nonneg28 _))) hpos
        _ = _ := by rw [show normSq2 (φ.evalFamily g) = normSq2 fun j => φ.val (g j) from rfl]; ring
    · rw [Set.indicator_of_notMem hφ, mul_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg hpos (sum_norm_sq_nonneg28 _))
  have hD := dominating_valuation_eq_local_ring k K ι (Fin N) n ξ t Δ Z c (fun i => F i * hEvalS)
    (fun j => Polynomial.C (Δ ^ (e₀ + a)) * G j) (max B 0) fibreInterpInt hc hbound i₀
  intro O hO
  obtain ⟨j, hj⟩ := hD O hO
  refine ⟨j, ?_⟩
  simp only [hFracMul, hFracG] at hj
  have hx : O.valuation (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) ≠ 0 := by
    exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hΔ)
  have e1 : evalPolynomialAtParams ξ t (F i₀) * (MvPolynomial.aeval ξ Δ ^ m * s) =
      evalPolynomialAtParams ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a) * s * MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) := by
    field_simp
    ring
  rw [e1, mul_comm (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) (g j), map_mul, map_mul] at hj
  exact le_of_mul_le_mul_right hj (zero_lt_iff.2 hx)

end ArithmeticCore.MilnorWood2.ArithmeticModel
