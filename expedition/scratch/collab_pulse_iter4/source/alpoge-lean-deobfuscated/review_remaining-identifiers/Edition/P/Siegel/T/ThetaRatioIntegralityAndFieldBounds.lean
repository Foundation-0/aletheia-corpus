/- Reading edition
Proves analyticity of block projections, integrality of theta ratios along analytic
families, transfer of theta schemes through embeddings, equalizer bounds, field membership
of roots, and polynomial size exponents.
-/

import P.Siegel.T.ThetaCharacteristicsAndCuspLimits
set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace.R
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords heightSubmodule ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5 imagPartMatrix)
open Siegel2.FrobeniusProjectiveFiltration (IC integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion)
variable {g M m n : ℕ}

theorem analyticAt_block_projection (j : Bool) (v : Point3 (g + g)) : AnalyticAt ℂ (blockComponent3 j) v := by
  refine analyticAt_pi_iff.2 fun p => ?_
  simp only [blockComponent3, upperTriangularCoords, sym, submatrix_apply, of_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) _).analyticAt v
theorem isIntegralAnalytic_thetaRatio (H : AdaptedProfileScheme) (canonical_height_bound_proof : jacobianIdentity) (hM : 0 < M) (h4 : 4 ∣ M) {r : ℝ} {y : Fin n → ℂ} {β : ℂ → Point3 g} {c₀ : LayeredIndex g M}
    (hβ : AnalyticOnNhd ℂ β upperHalf) (h : ∀ u ∈ upperHalf, sym (β u) ∈ siegelProof g ∧ thetaConstantAtLevel M (sym (β u)) c₀ ≠ 0 ∧
      ∀ c, valueRatio M c₀ (sym (β u)) c ∈ integralClosureSubring (upperRay r y u)) {l : ℕ} (hl : 0 < l) (a : AuxVar2 g) :
    isAlgebraicAlongCurve r y fun u => modular_uniform_below_budget l c₀ (sym (β u)) a := by
  refine iff_analytic_mem_closure.2 ⟨fun u hu => ((canonical_height_bound_proof g _ _ (h u hu).1).comp (hβ u hu)).div ((canonical_height_bound_proof g _ _ (h u hu).1).comp (hβ u hu))
    (h u hu).2.1, fun u hu => ?_⟩
  have h1 := (roots_integral_of_char_values hM h4 (by omega) (thetaRatio_scheme H hl c₀ (h u hu).1) _ fun b c hc => by
    rw [thetaRatio_scaled_eq hM hl hc]; exact (h u hu).2.2 c).2 a
  have h2 := mul_mem (FrobeniusProjectiveFiltration.rat_mem_rational_hull (upperRay r y u) ((2 : ℚ) ^ g)⁻¹) h1
  push_cast at h2
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h2
theorem modularDerivation_holds (H : AdaptedProfileScheme) (canonical_height_bound_proof : jacobianIdentity) : ModularDerivationStatement := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, h4, -⟩, -⟩, -⟩ L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ r y β - hξ C B
  have h1 : ∀ u ∈ upperHalf, ∀ i, (β u).2 i ∈ integralClosureSubring (upperRay r y u) := fun u hu i => by
    obtain ⟨-, φ, a, b⟩ := C.periodPoints2 _ (B.2 u hu)
    have a' : upperRay r y u = _ := a
    rw [a', show (β u).2 i = _ from b i]
    exact FrobeniusProjectiveFiltration.mem_rational_hull_iff.2 fun O h h' => FrobeniusProjectiveFiltration.mem_rational_hull_iff.1 (ringHom_mem_integralClosure φ (hξ i)) O (fun k => by simpa only [reindex_finSuccEquiv_apply] using h (finSuccEquiv n k)) h'
  have h2 : ∀ j, AnalyticOnNhd ℂ (fun u => blockComponent3 j (β u).1) upperHalf := fun j u hu =>
    (analyticAt_block_projection j _).comp (analyticAt_fst.comp (B.1 u hu))
  refine ⟨fun i => iff_analytic_mem_closure.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => h1 u hu i⟩,
    fun l hl a => ⟨isIntegralAnalytic_thetaRatio H canonical_height_bound_proof hM h4 (h2 false) (fun u hu => ?_) hl a, isIntegralAnalytic_thetaRatio H canonical_height_bound_proof hM h4 (h2 true) (fun u hu => ?_) hl a⟩⟩
  · obtain ⟨a1, -, a2, -, -, a3⟩ := (C.periodPoints2 _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).1 ▸ h1 u hu _⟩
  · obtain ⟨-, a1, -, a2, -, a3⟩ := (C.periodPoints2 _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).2 ▸ h1 u hu _⟩

section
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {l : ℕ} {ζ : ℤ → L} {U : AuxVar2 g → L}
theorem scheme_and_char_of_embedding (H : AdaptedProfileScheme) (hM : 0 < M) (hl : 0 < l) (j : L →+* ℂ) {c₀ : LayeredIndex g M} {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g)
    (h1 : ∀ k, j (ζ k) = intToComplex (2 * l) k) (h2 : ∀ a, j (U a) = modular_uniform_below_budget l c₀ τ a) {x : LayeredIndex g M → L}
    (h3 : ∀ c, j (x c) = valueRatio M c₀ τ c) : Scheme2 (2 * (l : ℤ)) ζ U ∧
      ∀ (b : AuxVar2 g) (c : LayeredIndex g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → U ((l : ℤ) • b) = x c :=
  ⟨ValuationGaloisDescent.scheme_of_injective_map j j.injective (by simp only [h1, h2]; exact thetaRatio_scheme H hl c₀ hτ),
    fun b c hc => j.injective (by rw [h2, h3, thetaRatio_scaled_eq hM hl hc])⟩
theorem equalizer_bounds_roots_and_scaled (hM : 0 < M) (h4 : 4 ∣ M) (hl : 0 < l) (S : Scheme2 (2 * (l : ℤ)) ζ U) {D : ℕ} {B : ℝ}
    (h : ∀ (b : AuxVar2 g) (c : LayeredIndex g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → diagonalEqualizer T (U ((l : ℤ) • b)) D B) :
    (∀ k, diagonalEqualizer T (ζ k) 0 1) ∧ ∀ a, diagonalEqualizer T (2 ^ g * U a) D (2 ^ g * 2 ^ g * B) := by
  obtain ⟨a1, a2⟩ := roots_integral_of_char_values hM h4 (by omega) S _ fun b c hc => (h b c hc).1
  have a3 : ∀ a, U a ∈ integralClosureSubring T := fun a => mem_closure_of_nat_mul_mem (N := 2 ^ g) (by positivity) (by exact_mod_cast a2 a)
  have h0 : 2 * (l : ℤ) ≠ 0 := by omega
  have S' : ∀ φ : integralClosureSubring T →+* ℂ, Scheme2 (2 * (l : ℤ)) (fun k => val φ (ζ k)) fun a => val φ (U a) := fun φ => by
    simp only [FrobeniusProjectiveFiltration.val_of_cleared_denominator φ (a3 _), FrobeniusProjectiveFiltration.val_of_cleared_denominator φ (FrobeniusProjectiveFiltration.rational_hull_of_integral (a1 _))]
    exact ValuationGaloisDescent.scheme_map_ringHom (ValuationGaloisDescent.scheme_of_injective_map (integralClosureSubring T).subtype Subtype.val_injective S) φ
  have z : ∀ (φ : integralClosureSubring T →+* ℂ) k, ‖val φ (ζ k)‖ = 1 := fun φ k =>
    norm_eq_one_of_pow_eq_one (ValuationGaloisDescent.char_pow_eq_one (S' φ) k) (by have := Int.natAbs_pos.2 h0; positivity)
  refine ⟨fun k => ⟨a1 k, fun φ ρ _ _ => by simp [z]⟩, fun a => ⟨a2 a, fun φ ρ h1 h2 => ?_⟩⟩
  have b := ValuationGaloisDescent.norm_le_of_scaled_bound2 (S' φ) h0 (B := B * ρ ^ D) (fun x => by
    obtain ⟨c, b, k, e, hc⟩ := exists_char_decomposition hM h4 ((2 : ℤ) • x)
    obtain ⟨j, hj⟩ := scheme_shift_by_four (S' φ) b k
    rw [mul_comm 2, mul_smul, e]
    refine (congrArg norm hj).trans_le ?_
    rw [norm_mul, z, one_mul]; exact (h b c hc).2 φ ρ h1 h2) a
  have e : (2 : L) ^ g = ((2 ^ g : ℕ) : L) := by push_cast; rfl
  rw [e, FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ _) (a3 a), FrobeniusProjectiveFiltration.val_natCast2, norm_mul, mul_assoc, mul_assoc]
  simpa using b
theorem mem_intermediateField_of_generators {K : Type} [Field K] [Algebra K L] (hl : 0 < l) (S : Scheme2 (2 * (l : ℤ)) ζ U) (E : IntermediateField K L)
    (h1 : ζ 1 ∈ E) (h2 : ∀ a : SymplecticIndex g → Fin (4 * l), U (fun i => (a i : ℕ)) ∈ E) : (∀ k, ζ k ∈ E) ∧ ∀ a, U a ∈ E := by
  have a1 : ∀ k : ℕ, ζ k ∈ E := fun k => by rw [← mul_one (k : ℤ), ValuationGaloisDescent.char_natMul_eq_pow S]; exact pow_mem h1 k
  have a2 : ∀ k, ζ k ∈ E := fun k => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact a1 k
    · rw [eq_inv_of_mul_eq_one_right (ValuationGaloisDescent.zeta_mul_zeta_neg S k)]; exact inv_mem (a1 k)
  refine ⟨a2, fun a => ?_⟩
  have h0 : (0 : ℤ) < 4 * l := by omega
  have : ∀ i, ∃ (b : Fin (4 * l)) (k : ℤ), a i = (b : ℕ) + 2 * (2 * l) * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    refine ⟨⟨(a i % (4 * l)).toNat, by omega⟩, a i / (4 * l), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (a i) (4 * l)
  choose b k e using this
  rw [show a = (fun i => ((b i : ℕ) : ℤ)) + (2 * (2 * (l : ℤ))) • k from funext e, S.remaining_condition]
  exact mul_mem (a2 _) (h2 b)
end
theorem exists_polynomial_size_exponent (g m : ℕ) : ∃ c : ℕ, ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := GaloisActionOnDomainPoints.pow_le_pow_mul4 (by positivity) (GaloisActionOnDomainPoints.mul_le_pow_add6 hW (Nat.cast_nonneg l) (GaloisActionOnDomainPoints.natCast_le_pow hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast GaloisActionOnDomainPoints.le_pow_of_le_pow2 hW (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW (GaloisActionOnDomainPoints.natCast_le_pow hW (m + 1)) (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast GaloisActionOnDomainPoints.le_pow_of_le_pow2 hW (GaloisActionOnDomainPoints.add_le_pow_add_add_one hW (GaloisActionOnDomainPoints.natCast_le_pow hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem hsu (H : AdaptedProfileScheme) : BoundedGeneratorsOfTorsionField := by
  intro g M m n hNCondition hM
  obtain ⟨c, hc⟩ := exists_polynomial_size_exponent g m
  refine ⟨c, fun L _ _ _ I c₀ S X Z T ξ ev N l G hGCondition hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ hNCondition
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := scheme_and_char_of_embedding H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := scheme_and_char_of_embedding H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := equalizer_bounds_roots_and_scaled hM h4 hl (ValuationGaloisDescent.scheme_const_mul s1 N) fun b c hc => by rw [s2 b c hc]; exact hGCondition.hs _
  obtain ⟨-, p'⟩ := equalizer_bounds_roots_and_scaled hM h4 hl (ValuationGaloisDescent.scheme_const_mul t1 N) fun b c hc => by rw [t2 b c hc]; exact hGCondition.hs _
  obtain ⟨n1, hExponentBound⟩ := hc X l hX
  have hPowProductLe : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two hExponentBound
  let x : (Fin m ⊕ Unit) ⊕ ((SymplecticIndex g → Fin (4 * l)) ⊕ (SymplecticIndex g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (baseKernel T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (baseKernel T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a hGCondition.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨hSCondition, hSConclusion⟩ := mem_intermediateField_of_generators hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, hTConclusion⟩ := mem_intermediateField_of_generators hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ hGCondition.pos (hx (.inl (.inl i))), hSCondition k, hSConclusion a, hTConclusion a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (hGCondition.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) hPowProductLe
    · exact (p' _).mono (by omega) hPowProductLe

end Siegel2.uniformHeightOrSubspace.R
