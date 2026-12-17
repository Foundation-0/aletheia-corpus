/- Reading edition
Constructs primitive polynomial models from regular differential coefficients and bounds
their degrees by 12g³ using characteristic polynomials and differential bases.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Arithmetic.D.DegreeBoundFromRegularDifferentials
public import P.Arithmetic.T.TraceDualityAndFieldGeneration
public import P.Arithmetic.P.PrimitiveElementBySpecialization
public import P.Arithmetic.T.TraceMatrixAndBivariateDegreeBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial IntermediateField Module ArithmeticCore.HankelDeterminantsAndCurves.BivariateAnnihilatorDegreeBound

private theorem scaled_charpoly_coeff_degree_le {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (c : R[X]) {b : ℕ} (h : ∀ i j, (M i j).natDegree ≤ b)
    (hc : c.natDegree ≤ b) :
    CoeffDegLe (M.charpoly.comp (C c * X)) (Fintype.card n * b) := by
  have he : M.charpoly.comp (C c * X) =
      ((compRingHom (C c * X)).mapMatrix (Matrix.charmatrix M)).det := by
    rw [← RingHom.map_det]
    rfl
  rw [he]
  refine coeff_deg_le_det _ fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    map_sub]
  have hC : compRingHom (C c * X) (C (M i j)) = C (M i j) := by simp
  rw [hC]
  refine CoeffDegLe.sub2 ?_ ((coeff_deg_le_C _).mono (h i j))
  split_ifs
  · have hX : compRingHom (C c * X) X = C c * X := by simp
    rw [hX]
    simpa using ((coeff_deg_le_C c).mul coeff_deg_le_X).mono         hc
  · simpa using coeff_deg_le_zero (R := R) b

private theorem exists_primitive_model_degree_le (hS : RegularDualBasisExistence) (hF : DifferentialBasisProperties) (g m : ℕ) (k K : Type)
    [Field k] [CharZero k] [Field K] [Algebra k K] (hK : IsCurveFunctionField k K) (hg : genus2 k K = g) (t y : K)
    (ht : Transcendental k t) (hm : finrank k⟮t⟯ K = m) (hy : IsRegularDifferentialCoeff k t y)
    (hadj : k⟮t, y⟯ = ⊤) :
    ∃ G : k[X][X], importedIsModel G t y ∧ DegreeLe2 G (m * (g + m * (2 * (g + 1)) + 2 * (g + 1))) ∧
      G.IsPrimitive := by
  classical
  obtain ⟨𝓑, rfl, hSpec⟩ := hS k K hK t ht
  obtain ⟨-, hGen, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.Index2 = g := by rw [← hg, hgen hSpec]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ hSuccDegreeLePow 𝓑 l
  have hj : ∀ a : 𝓑.Index2, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hGen y hy)
  set Δ := traceDet 𝓑 with hDeltaDef2
  set M := mulMatrix 𝓑 (traceAdjugateCombination 𝓑 c) with hMDef
  set G₀ := M.charpoly.comp (C Δ * X) with hDef11
  have hΔ : Δ ≠ 0 := traceDet_ne_zero 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, traceDet_mul_linComb_eq_sum, linComb_mul_basis_eq_sum_mulMatrix]
  have hχ := eval2_charpoly_eq_zero_of_eigenvector (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _
    (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.atZero] using congrFun h 0) hz
  have hEvalZero : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [hDef11, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have hNatDegree : G₀.natDegree = 𝓑.m + 1 := by
    rw [hDef11, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_C_mul_X Δ hΔ,
      mul_one]
  have hG0Ne : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hNatDegree
    omega
  have hcont : G₀.content ≠ 0 := fun h => hG0Ne (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [hEvalZero] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, hNatDegree]
    omega
  · rw [natDegree_primPart, hNatDegree, hm]
  · rw [natDegree_primPart, hNatDegree]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have hCoeffEq : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at hCoeffEq
        exact (mul_eq_zero.1 hCoeffEq.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [hCoeffEq, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      natDegree_mulMatrix_le 𝓑 hd _ (nat_degree_trace_adjugate_combination_le 𝓑 hd hj c) a b
    have hDeltaDeg : Δ.natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) :=
      (natDegree_traceDet_le 𝓑 hd).trans ((Nat.le_add_left _ g).trans (Nat.le_add_right _ _))
    have hG := scaled_charpoly_coeff_degree_le M Δ hM hDeltaDeg i
    rwa [Fintype.card_fin] at hG

private theorem regular_coeff_weighted_sum {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} {g : ℕ}
    (σ : Fin g → K) (e : ℕ) (h : ∀ a, IsRegularDifferentialCoeff k t (σ a)) :
    IsRegularDifferentialCoeff k t (∑ a : Fin g, σ a * (e : K) ^ a.val) := by
  unfold IsRegularDifferentialCoeff
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hSmulEq : (σ a * (e : K) ^ a.val) • KaehlerDifferential.D k K t =
      ((e : k) ^ a.val) • (σ a • KaehlerDifferential.D k K t) := by
    rw [← algebraMap_smul K ((e : k) ^ a.val), smul_smul, map_pow, map_natCast, mul_comm]
  rw [hSmulEq]
  exact Submodule.smul_mem _ _ (h a)

private theorem degreeLe_of_le3 {k : Type} [Field k] {G : k[X][X]} {n n' : ℕ} (h : DegreeLe2 G n)
    (hn : n ≤ n') : DegreeLe2 G n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem genus_mul_sq_le_model_bound {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    g * m ^ 2 ≤ modelDegreeBound g := by
  unfold modelDegreeBound
  nlinarith [Nat.mul_le_mul hm hm, Nat.zero_le (g * m)]

private theorem model_degree_estimate_le_bound {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) ≤ modelDegreeBound g := by
  unfold modelDegreeBound
  nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm, Nat.zero_le (g * m),
    Nat.zero_le (m * m * g)]

theorem bounded_model_of_differential_basis : BoundedDifferentialModelAssembly := by
  intro hS hF k K _ _ _ _ hC t s ht hs hsr hTCond σ hσ hSigmaCond
  obtain ⟨𝓑, rfl, -⟩ := hS k K hC t ht
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hm := ArithmeticCore.HankelDeterminantsAndCurves.modelDegreeBound hS hF k K hC 𝓑.t s ht hs hsr hTCond
  have htop := ArithmeticCore.HankelDeterminantsAndCurves.regular_coeffs_generate_field hS hF k K hC 𝓑.t s ht hs hsr hTCond σ hσ hSigmaCond
  obtain ⟨e, he, hy⟩ := ArithmeticCore.HankelDeterminantsAndCurves.primitive_element_bound k K 𝓑.t _ σ ht inferInstance htop
  obtain ⟨G, hG, hGDeg, hGHeight⟩ := exists_primitive_model_degree_le hS hF _ _ k K hC rfl 𝓑.t _ ht rfl
    (regular_coeff_weighted_sum σ e hSigmaCond) hy
  exact ⟨e, G, he.trans (genus_mul_sq_le_model_bound hm), hG,
    degreeLe_of_le3 hGDeg (model_degree_estimate_le_bound hm), hGHeight⟩

end ArithmeticResults.Curves2
