/- Reading edition
Shows truncated theta agreement persists under group action, and bounds the proportion of
conjugate embeddings lying in a set when each orbit meets it with small quotient density.
-/

import P.MixedShimura.P.PackedStagesAndCenteredEmbeddings
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}

theorem truncated_power_eq_after_action (hA : ModularThetaTransformStatement) (lw : Lw g M) {c₀ : LayeredIndex g M} {γ : SubFamily (g + r)} (hγ : HasLocalProductExpansion M γ) {l : ℕ} (hl : 0 < l)
    {T T' : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) (h0 : MixedShimura2.co M T (none, c₀) ≠ 0) (h' : T' ∈ siegelBlockMatrices g r)
    (hCoeffNe14 : MixedShimura2.co M T' (none, c₀) ≠ 0) (e : ∀ a, BoundedWittIndex l a → hom_isSaturated_mono l c₀ T a = hom_isSaturated_mono l c₀ T' a) (b : AuxVar2 (g + r)) (hb : BoundedWittIndex l b) :
    hom_isSaturated_mono l c₀ (act2 γ.1 T) b = hom_isSaturated_mono l c₀ (act2 γ.1 T') b := by
  obtain ⟨-, -, k, hk⟩ := hA g r M lw c₀ γ hγ.1 fun a b => dvd_trans (by norm_num) (hγ.2 a b)
  have e0 : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := (hk T h h0 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := (hk T' h' hCoeffNe14 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [e _ ((bounded_index_mulVec_iff hA lw hγ).1 (by rwa [e0])), a2, e0] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : RefinementWitness g r M m} {c₀ : LayeredIndex g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {poly9 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (SubFamily (augmentedCoordinates g r))}
  {ρ : Bool → Γ →* SubFamily (g + r)} {G : PairedEvaluationData g r 𝕃} {l k : ℕ} {w : Option (Fin n) → ℂ} {q : Fin k → StepFiber (augmentedCoordinates g r) (Fin m)}
  {σ : Fin k → Γ → 𝕃 ≃ₐ[baseKernel T] 𝕃}
theorem ncard_inter_bound_small_quotient (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities) (hAux49 : ProductCompatibilityStatement) (hA : ModularThetaTransformStatement) (hUniformHeight2 : Siegel2.uniformHeightOrSubspace.QuotientDensityBound) (hUniformSub : Siegel2.uniformHeightOrSubspace.UnionDensityBound) (lw : Lw g M)
    (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (hl : 0 < l) [FiniteDimensional (baseKernel T) (G.K l T ξ)] (hq : ∀ i, (w, q i) ∈ 𝒮)
    (thetaFourierTerm : ∀ i γ, MatchesGaloisData G c₀ ξ l (σ i γ) (actFiber γ.1 (q i))) (B : Set (G.K l T ξ →ₐ[baseKernel T] 𝕃)) {K c' : ℕ}
    (hB : ∀ i, IsSpanQuotient K c' fun γ => upper_companion (G.K l T ξ) (σ i γ) ∈ B) :
    (B ∩ ⋃ i, Set.range fun γ => upper_companion (G.K l T ξ) (σ i γ)).ncard * K ≤
      c' * (⋃ i, Set.range fun γ => upper_companion (G.K l T ξ) (σ i γ)).ncard := by
  have M0 := pos_of_level_witness lw
  have mem : ∀ i (γ : Γ), (w, actFiber γ.1 (q i)) ∈ 𝒮 := fun i γ => C.intCast_mulVec_eq.cast_val_of_dvd.exists_stabilize_of_monotone _ γ.2 _ (hq i)
  have mul : ∀ i (x a : Γ) j, principalSymmetricBlock j (actFiber (x * a).1 (q i)).1 = act2 (ρ j x).1 (principalSymmetricBlock j (actFiber a.1 (q i)).1) := fun i x a j =>
    (congrArg (fun y : StepFiber (augmentedCoordinates g r) (Fin m) => principalSymmetricBlock j y.1) (action_mul_apply hUniformization8 C x a (hq i))).trans (covariant_matrix_action_eq hUniformization8 hAux49 C x (mem i a) j)
  have eqv : ∀ i i' (a b x : Γ), upper_companion (G.K l T ξ) (σ i a) = upper_companion (G.K l T ξ) (σ i' b) →
      upper_companion (G.K l T ξ) (σ i (x * a)) = upper_companion (G.K l T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [restriction_eq_iff_coordinates_eq (thetaFourierTerm _ _) (thetaFourierTerm _ _)] at e ⊢
    refine ⟨e.1, fun j y hy => ?_⟩
    rw [mul, mul]
    exact truncated_power_eq_after_action hA lw (C.st j x) hl (counting_criterion_coordinates C j (mem i a)).1 (counting_criterion_coordinates C j (mem i a)).2.1 (counting_criterion_coordinates C j (mem i' b)).1
      (counting_criterion_coordinates C j (mem i' b)).2.1 (e.2 j) y hy
  obtain ⟨H, H1, H2, hHSpec⟩ := Siegel2.uniformHeightOrSubspace.exists_normal_finiteIndex_congruence ρ (32 * l ^ 2 * M ^ 2) (by positivity)
  refine hUniformSub _ k K c' (fun i => Set.range fun γ => upper_companion (G.K l T ξ) (σ i γ)) B (fun i i' => ?_) fun i =>
    hUniformHeight2 Γ _ (fun γ => upper_companion (G.K l T ξ) (σ i γ)) _ B K c' H (eqv i i) (fun a h hh => ?_) (fun _ h => h) (hB i)
  · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨_, ⟨a, rfl⟩, b, e⟩
    ext ι
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
  · refine (restriction_eq_iff_coordinates_eq (thetaFourierTerm _ _) (thetaFourierTerm _ _)).2 ⟨rfl, fun j y _ => ?_⟩
    obtain ⟨-, -, _, a1⟩ := hA g r M lw c₀ _ (C.st j h).1 (counting_rho_low_block_congr C j h)
    rw [mul]
    exact congrFun ((a1 _ (counting_criterion_coordinates C j (mem i a)).1 (counting_criterion_coordinates C j (mem i a)).2.1 l hl).2 (hHSpec h hh j)) y
end

set_option maxHeartbeats 800000 in
theorem statement_of_auxiliary_inputs (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities) (hAux49 : ProductCompatibilityStatement) (recursiveBound2 : AnalyticUniformization.recursive_bound_spec) : SegmentOrPolynomialAssembly := by
  intro exists_remaining_witness hPeriodChart hHeightBound16 hHeightAux hHeightComparison hOptimalInput hOptimalBound hA hBinaryField hSmallSol hUnitLift hUniformHeight2 hUniformSub g r M m n lw
  classical
  have M0 := pos_of_level_witness lw
  obtain ⟨C', c1, hPeriodChart⟩ := hPeriodChart g r M m n lw
  obtain ⟨cRemain, exists_remaining_witness⟩ := exists_remaining_witness g r M c1 (Fin n)
  obtain ⟨cH, hHeightBound16⟩ := hHeightBound16 g r M m n lw
  refine ⟨C', (c1 + 1) * cRemain + 1 + (c1 + 1) + M + cRemain + 1, fun X => ?_⟩
  by_cases hTwoLeX2 : 2 ≤ X
  swap
  · exact ⟨0, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (hTwoLeX2 hD.two).elim⟩
  have hPowMono : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hXLePow : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, exists_remaining_witness⟩ := exists_remaining_witness (X ^ (c1 + 1)) (hTwoLeX2.trans hXLePow)
  refine ⟨B₀, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD hKBound hNBound hu hrk => ?_⟩
  obtain ⟨poly9, 𝒮, Γ, ρ, hC, s, hs, s1, rfl, rfl, hDegBound⟩ :=
    hPeriodChart 𝕃 I c₀ t T₁ T₂ S X Z T ξ ev N hD hKBound ((hPowMono (by omega)).trans hNBound)
  replace hC := counting_criterion_mono hC (hPowMono (Nat.le_add_right c1 1))
  obtain ⟨s₀, y, k, β, hBetaSpec, R, hP, hG⟩ := exists_remaining_witness (Fin m) (shiftedRenamedPoly poly9) 𝒮 Γ ρ
    ⟨MvPolynomial.rename (finSuccEquiv n) poly9, by simp [shiftedRenamedPoly]⟩ hC.intCast_mulVec_eq
  have hL := hOptimalInput g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ poly9 𝒮 Γ ρ s₀ y k β hBetaSpec R hD hC hP
  have hκ : ∀ i, ∃ κ, (∃ q, 0 < q ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) q) → hBound6 ρ (fun u => (β i u).1) κ (R i) t := fun i => by
    by_cases h : ∃ q, 0 < q ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) q
    · exact ((hL i).2 h).imp fun _ h _ => h
    · exact ⟨1, fun a => (h a).elim⟩
  choose κ hκ using hκ
  obtain ⟨fieldData, hLevelPow, hGAux2, hG⟩ := hG K κ t
  rcases hG s hs 𝔲 hu hrk with ho | hl
  · refine .inl (segment_outputs_mono ho ?_)
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  have hTotalDeg : poly9.totalDegree ≤ X ^ (c1 + 1) := (totalDegree_le_shifted hC.nd).trans (by exact_mod_cast hC.intCast_mulVec_eq.size.1)
  refine .inr ⟨poly9, fieldData, hC.nd, hTotalDeg.trans (hPowMono (by omega)), hLevelPow, (Siegel2.uniformHeightOrSubspace.exp_bound_to_pow_two hTwoLeX2 hGAux2).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp hlLarge hlPrime => ?_⟩
  obtain ⟨n₀, n0, hF⟩ := hl l lp hlLarge
  have hMXLtL : M + X ^ (c1 + 1) < l := by
    have a := (Nat.lt_pow_self (n := M) (by omega : 1 < X)).le.trans (hPowMono (Nat.le_add_right M (c1 + 1)))
    have b := hPowMono (Nat.le_add_left (c1 + 1) M)
    have d := hPowMono (show M + (c1 + 1) + 1 ≤ (c1 + 1) * cRemain + 1 + (c1 + 1) + M + cRemain + 1 by omega)
    rw [pow_succ] at d
    nlinarith
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lw.1; omega)
  have hOddPow : Odd (l ^ n₀) := lo.pow
  have hb := hD.mod.basis
  have hT0NeZero : T 0 ≠ 0 := hb.1.linearIndependent.ne_zero 0
  obtain ⟨u₀, hApproxTransl, place, hValuationCriterion, hOrderBound⟩ := hUnitLift n s₀ y hP.pos hP.ind
  have uH := hOrderBound.1
  obtain ⟨q₀, hq₀⟩ := recursiveBound2 _ _ _ _ 𝒮 Γ hC.intCast_mulVec_eq.cast_val_of_dvd hC.intCast_mulVec_eq.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, e₀, ok, -, -, hGBound, hGAux⟩ := hHeightComparison g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ poly9 𝒮 Γ ρ hD hC _ hq₀ hApproxTransl
  obtain ⟨hφ, hσ, hst⟩ := hGAux _ hOddPow (e₀ + X ^ cH) (Nat.le_add_right _ _)
  obtain ⟨evAlt, e1⟩ := hφ s hs
  have eT : (fun j => val evAlt (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_finSuccEquiv_apply (fun j => val evAlt (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_finSuccEquiv_apply])
  obtain ⟨-, iU, fL, -, sub, -⟩ := hHeightBound16 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD hOddPow ok
  obtain ⟨-, -, fl, -⟩ := hHeightBound16 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD lo ok
  replace sub := sub l (dvd_pow_self l n0.ne')
  have hOver : FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) (place.comap G.j) := fun x => by
    have e : G.j (intPolyEval T x) = intPolyEval (fun i => upperRay s₀ y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (intPolyEval T) = intPolyEval fun i => upperRay s₀ y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun hGBound (finSuccEquiv n i)
        rw [reindex_finSuccEquiv_apply] at this
        simpa [intPolyEval] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hValuationCriterion x).1), ?_⟩
    rw [← (hValuationCriterion x).2, ← e]
    exact (comap_valuation_isEquiv6 (RingHom.id 𝕃) G.j (O := place.comap G.j) fun _ => Iff.rfl).lt_one_iff_lt_one
  have hq : ∀ i, (upperRay s₀ y u₀, β i u₀) ∈ 𝒮 := fun i => (hP.monoElt i).2 u₀ uH
  choose σ σa hComp13 using fun i (γ : Γ) => hσ _ (hC.intCast_mulVec_eq.cast_val_of_dvd.exists_stabilize_of_monotone _ γ.2 _ (hq i)) rfl
  have down : ∀ {s' : 𝕃 ≃ₐ[baseKernel T] 𝕃} {q}, MatchesGaloisData G c₀ ξ (l ^ n₀) s' q → MatchesGaloisData G c₀ ξ l s' q := fun h =>
    isCenteredAt_of_odd_mul (k := l ^ (n₀ - 1)) ok lo lo.pow (by rwa [← pow_succ', Nat.sub_add_cancel n0])
  have hSigmaProp : ∀ i γ, MatchesGaloisData G c₀ ξ (l ^ n₀) (σ i γ) (actFiber γ.1 (β i u₀)) := fun i γ => isCenteredAt_of_uniform_residues hT0NeZero (hComp13 i γ)
  have hFixAlgebraic : ∀ s' : 𝕃 ≃ₐ[baseKernel T] 𝕃, (∀ a, IsAlgebraic ℚ a → s' a = a) →
      ∃ i, ∃ γ : Γ, MatchesGaloisData G c₀ ξ (l ^ n₀) s' (actFiber γ.1 (β i u₀)) := fun s' h1 => by
    obtain ⟨⟨w, q⟩, hp, up⟩ := hst s' h1
    obtain rfl : upperRay s₀ y u₀ = w := hGBound.trans (by simpa only [FrobeniusProjectiveFiltration.alg_equiv_fixes_var] using up.1.symm)
    obtain ⟨β', hBetaMem, rfl⟩ := hP.existsUnique_lift2 u₀ uH q hp
    obtain ⟨i, γ, hγ, e⟩ := hP.all β' hBetaMem
    exact ⟨i, ⟨γ, hγ⟩, e u₀ uH ▸ isCenteredAt_of_uniform_residues hT0NeZero up⟩
  have monoElt : ∀ i, place.valuation ((β i u₀).2 I.z) < 1 → hBound6 ρ (fun u => (β i u).1) (κ i) (R i) t := fun i h => hκ i (by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have hLz := (hL i).1 I.z
    obtain ⟨s, -, h2⟩ := hSmallSol _ s₀ y _ hLz ⟨u₀, uH, fun e => counting_point_base_ne_zero hC (hq i) (by
      rw [(counting_point_properties hD hC (hq i)).2.2 Q hQ]; exact mul_eq_zero_of_left e _)⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hOrderBound.2.2 _ _ _ _ (Siegel2.uniformHeightOrSubspace.constant_one_admissible s₀ y).1 hLz (Siegel2.uniformHeightOrSubspace.constant_one_admissible s₀ y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this))
  have hValLtCase := fun i (γ : Γ) n₁ 𝓗 (h : place.valuation ((β i u₀).2 I.z) < 1) =>
    hOptimalBound g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ poly9 𝒮 Γ ρ s₀ y k β hBetaSpec R i γ (κ i) u₀ place l n₁ 𝓗 hD hC hP hOrderBound h
      (monoElt i h) lp hMXLtL
  have hValLtOne := fun i γ => hValLtCase i γ 1
  simp only [pow_one] at hValLtOne
  let 𝓗 : Fin k → MatrixFamily (g + r) ℤ → Prop := fun i a => place.valuation ((β i u₀).2 I.z) < 1 ∧ ∃ γ', IsCongruentUpToUnit l t.isLeft a
    (transformedAction ρ (κ i) (R i) γ' t) ∧ CaseMatrixCondition (l ^ n₀) 𝔲 (principalSymmetricBlock false s.2.1) (principalSymmetricBlock true s.2.1) t (transformedAction ρ (κ i) (R i) γ' t)
  have hMono : ∀ i a b, IsCongruentUpToUnit l t.isLeft a b → 𝓗 i b → 𝓗 i a := fun i a b h ⟨h1, γ', h2, h3⟩ => ⟨h1, γ', packed_stages_trans h h2, h3⟩
  choose 𝓑 hIff6 using fun i => Siegel2.uniformHeightOrSubspace.exists_finset_iff fun ι : G.K l T ξ →ₐ[baseKernel T] 𝕃 => ∃ s' : 𝕃 ≃ₐ[baseKernel T] 𝕃,
    (∀ a : G.K l T ξ, s' a ∈ place.comap G.j ↔ ι a ∈ place.comap G.j) ∧ (place.comap G.j).valuation (s' (ξ I.z)) < 1 ∧
      SubmoduleModel l (𝓗 i) (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (Siegel2.uniformHeightOrSubspace.bracket2 (place.comap G.j) s') t
  have sat : ∀ i, IsSaturated2 (place.comap G.j) (𝓑 i) := fun i ι h ι' h2 => by
    obtain ⟨s', a1, a2⟩ := (hIff6 i ι).1 h
    exact (hIff6 i ι').2 ⟨s', fun a => (a1 a).trans (h2 a), a2⟩
  obtain ⟨I₀, hI⟩ := Siegel2.uniformHeightOrSubspace.exists_finset_iff fun ι : G.K l T ξ →ₐ[baseKernel T] 𝕃 =>
    ∃ σ : 𝕃 ≃ₐ[baseKernel T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = upper_companion _ σ
  have hI' : (⋃ i, Set.range fun γ => upper_companion (G.K l T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨i, γ, v⟩ := hFixAlgebraic s' h1
      exact ⟨i, γ, (restriction_eq_iff_coordinates_eq (down (hSigmaProp i γ)) (down v)).2 ⟨rfl, fun _ _ _ => rfl⟩⟩
  have hCardBound : ∀ i, (𝓑 i).card * K ≤ cRemain * Module.finrank (baseKernel T) (G.K l T ξ) := fun i => by
    have hMemH : ∀ i' γ, upper_companion (G.K l T ξ) (σ i' γ) ∈ (𝓑 i : Set _) → 𝓗 i (transformedAction ρ (κ i') (R i') γ t) := fun i' γ h => by
      obtain ⟨s', a1, a2, a3⟩ := (hIff6 i _).1 h
      have b := valuation_transfer_centered hA lw I (down (hSigmaProp i' γ)) a1
      exact (hValLtOne i' γ _ (b.1.1 a2) (hMono i)).1 ((b.2 _ _).1 a3)
    have u := ncard_inter_bound_small_quotient (K := K) (c' := cRemain) hUniformization8 hAux49 hA hUniformHeight2 hUniformSub lw hC lp.pos hq (fun i γ => down (hSigmaProp i γ)) (𝓑 i) fun i' => by
      by_cases h : ∃ a, upper_companion (G.K l T ξ) (σ i' a) ∈ (𝓑 i : Set _)
      · obtain ⟨a, ha⟩ := h
        obtain ⟨a1, b, a2, -⟩ := hMemH i' a ha
        refine small_quotient_of_translate (hF i (monoElt i a1)) (a⁻¹ * b) fun γ hγ => ?_
        obtain ⟨-, γ', hTagCapacity, hFirstIndexCard⟩ := hMemH i' γ hγ
        obtain ⟨A₁, A₂, e⟩ := mollify_mul_left_eq ρ t (γ * a⁻¹)
        have := packed_stages_mul_left_right a2 A₁ A₂
        rw [← e, ← e, inv_mul_cancel_right, mul_assoc] at this
        exact ⟨γ', packed_stages_trans (packed_stages_symm this) hTagCapacity, hFirstIndexCard⟩
      · exact ⟨fun _ => 1, fun γ => (Set.ncard_le_ncard (t := ∅) fun j hj => h ⟨_, hj⟩).trans (by simp)⟩
    rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
    have f := (hBinaryField n 𝕃 T hb (G.K l T ξ) _ I₀ hOver hI).2 _ (sat i)
    have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (𝓑 i).card * K * I₀.card = (𝓑 i).card * I₀.card * K := by ring
      _ = (𝓑 i ∩ I₀).card * K * Module.finrank (baseKernel T) (G.K l T ξ) := by rw [f]; ring
      _ ≤ cRemain * I₀.card * Module.finrank (baseKernel T) (G.K l T ξ) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨n₀, _, G, evAlt, place.comap G.j, Finset.univ.biUnion 𝓑, n0, { hD with mod := { hD.mod with
      ev_eq_matrix_expression := fun i => by rw [← e1.2.1 i, hDegBound]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2, fun a ha => ?_,
    hHeightAux g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ poly9 𝒮 Γ ρ G l hD hC lo ok, hOver, ?_, fun ι h ι' h2 => ?_,
    fun s' h => ?_⟩
  · have := iU a ha _ (.inr (Nat.le_add_left _ e₀))
    have p0 : 0 < (2 * N) ^ X ^ cH := pow_pos (mul_pos two_pos hD.mod.pos) _
    exact ⟨mem_closure_of_nat_mul_mem p0 (by push_cast; rw [← mul_assoc]; exact this.1),
      mem_closure_of_nat_mul_mem p0 (by push_cast; rw [← mul_assoc]; exact this.2)⟩
  · have kY : k ≤ X ^ (c1 + 1) := by exact_mod_cast hP.card
    refine (Nat.mul_le_mul_right K Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hCardBound i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul kY (Nat.lt_pow_self (by omega : 1 < X)).le).trans ?_)
    rw [← pow_add]; exact hPowMono (by omega)
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, sat i ι hi ι' h2⟩
  · obtain ⟨I₁, hI₁⟩ := Siegel2.uniformHeightOrSubspace.exists_finset_iff fun ι : G.K (l ^ n₀) T ξ →ₐ[baseKernel T] 𝕃 =>
      ∃ σ : 𝕃 ≃ₐ[baseKernel T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = upper_companion _ σ
    obtain ⟨ι, h1, h2⟩ := (hBinaryField n 𝕃 T hb (G.K (l ^ n₀) T ξ) _ I₁ hOver hI₁).1 (upper_companion _ s')
    obtain ⟨s₁, h3, rfl⟩ := (hI₁ _).1 h1
    obtain ⟨i, γ, v⟩ := hFixAlgebraic s₁ h3
    have b := valuation_transfer_centered hA lw I v h2
    have b' := valuation_transfer_centered (σ' := s') hA lw I (down v) fun a => h2 ⟨a, sub a.2⟩
    have ac := b.1.1 h
    refine ⟨fun hMem => ?_, fun p => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hIff6 i _).2 ⟨s', fun _ => Iff.rfl, h,
      (b'.2 _ _).2 ((hValLtOne i γ _ ac (hMono i)).2 ⟨ac, γ, packed_stages_refl, (hValLtCase i γ n₀ _ ac height_comparison_of_packed).1 ((b.2 _ _).1 p)⟩)⟩⟩⟩
    have := (b.2 _ _).2 ((hValLtCase i γ n₀ (fun _ => True) ac fun _ _ _ _ => trivial).2 trivial)
    obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 hMem
    exact this.imp fun _ h => ⟨h.1, h.2.1⟩
end MixedShimura2.Special2.OrbitCountingAndSpecialization
