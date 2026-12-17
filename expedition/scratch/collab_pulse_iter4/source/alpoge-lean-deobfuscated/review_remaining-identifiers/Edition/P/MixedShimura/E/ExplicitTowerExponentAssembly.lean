/- Reading edition
Bounds an iterated parameter expression by X^c with c controlled by an explicit tower
function, and combines many intermediate hypotheses to derive the number field place
statement.
-/

import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.Siegel.M.ModelSpecializationTransferStatements
import P.Siegel.P.PrimeAvoidanceAndDiscriminantBounds
import P.Siegel.E.ExplicitBoundVersionsOfModelHypotheses
import P.MixedShimura.O.OrbitCountingWithSmallQuotients
import P.MixedShimura.U.UniformLevelAssembly
set_option autoImplicit false
noncomputable section

section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
set_option maxHeartbeats 800000 in
theorem assemble_secondary_height_bound (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities) (hAux49 : ProductCompatibilityStatement) (recursiveBound2 : AnalyticUniformization.recursive_bound_spec) : CongruenceOrbitStatement → ThetaFieldIntegralityStatement → ThetaFieldSeparationStatement → SpecializationGaloisStatement → CurveAlgebraicityStatement → MonodromyTransportStatement → ModularThetaTransformStatement → Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution → Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder → Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation →
  Siegel2.uniformHeightOrSubspace.QuotientDensityBound → Siegel2.uniformHeightOrSubspace.UnionDensityBound → GaloisFrobeniusStatement := by
  intro exists_remaining_witness hHeightBound16 hHeightAux hHeightComparison hOptimalInput hOptimalBound hA hExistsBinaryField hExistsSmallSol hExistsUnitLift hApproxOf hLogLe g r M m n lw R₀ hB₀ hg₀ hr₀ hMLe19 hm₀ hn₀ hPeriodChart
  classical
  have M0 := pos_of_level_witness lw
  obtain ⟨C', c1, hCLeE, hCOneLe3, hPeriodChart⟩ := hPeriodChart m n R₀ hB₀ le_rfl hm₀ hn₀
  obtain ⟨finiteness_branch_of_auxiliary_results, hWidthLe6, exists_remaining_witness⟩ := exists_remaining_witness g r M c1 (Fin n) _ (hB₀.E 10) (GrowthBounds.le_E_of_le 10 hg₀) (GrowthBounds.le_E_of_le 10 hr₀) (GrowthBounds.le_E_of_le 10 hMLe19) hCOneLe3
    (GrowthBounds.le_E_of_le 10 ((Fintype.card_fin n).trans_le hn₀))
  rw [GrowthBounds.E_comp] at hWidthLe6 exists_remaining_witness
  obtain ⟨cH, hHeightBound16⟩ := hHeightBound16 g r M m n lw
  refine ⟨C', (c1 + 1) * finiteness_branch_of_auxiliary_results + 1 + (c1 + 1) + M + finiteness_branch_of_auxiliary_results + 1, hCLeE, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 52) hB₀ ?_) (by norm_num); repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun X => ?_⟩
  by_cases hTwoLeX2 : 2 ≤ X
  swap
  · exact ⟨0, Nat.zero_le _, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (hTwoLeX2 hD.two).elim⟩
  have hPowMono : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hXLePow : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, hBLe7, exists_remaining_witness⟩ := exists_remaining_witness (X ^ (c1 + 1)) (hTwoLeX2.trans hXLePow)
  refine ⟨B₀, ZilberPink3.R.shift (c := c1 + 1) (hB₀.E 54) (GrowthBounds.E_mono_index (by norm_num) _) (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 10) hB₀ ?_) (by norm_num); repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
    Nat.lt_two_pow_self.le hBLe7, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD hKSpec hDataZ hu hrk => ?_⟩
  clear hBLe7 hCLeE hCOneLe3 hWidthLe6
  obtain ⟨baseData, 𝒮, Γ, ρ, hC, s, hs, s1, rfl, rfl, hSumLe48⟩ :=
    hPeriodChart 𝕃 I c₀ t T₁ T₂ S X Z T ξ ev N hD hKSpec ((hPowMono (by omega)).trans hDataZ)
  replace hC := counting_criterion_mono hC (hPowMono (Nat.le_add_right c1 1))
  obtain ⟨s₀, y, k, β, hBetaSpec, R, hP, hG⟩ := exists_remaining_witness (Fin m) (shiftedRenamedPoly baseData) 𝒮 Γ ρ
    ⟨MvPolynomial.rename (finSuccEquiv n) baseData, by simp [shiftedRenamedPoly]⟩ hC.intCast_mulVec_eq
  have hL := hOptimalInput g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ baseData 𝒮 Γ ρ s₀ y k β hBetaSpec R hD hC hP
  have hκ : ∀ i, ∃ κ, (∃ q, 0 < q ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) q) → hBound6 ρ (fun u => (β i u).1) κ (R i) t := fun i => by
    by_cases h : ∃ q, 0 < q ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) q
    · exact ((hL i).2 h).imp fun _ h _ => h
    · exact ⟨1, fun a => (h a).elim⟩
  choose κ hκ using hκ
  obtain ⟨levelPowerOperator, hLevelPow, hGAux2, hG⟩ := hG K κ t
  rcases hG s hs 𝔲 hu hrk with ho | hl
  · refine .inl (segment_outputs_mono ho ?_)
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  have hTotalDeg : baseData.totalDegree ≤ X ^ (c1 + 1) := (totalDegree_le_shifted hC.nd).trans (by exact_mod_cast hC.intCast_mulVec_eq.size.1)
  refine .inr ⟨baseData, levelPowerOperator, hC.nd, hTotalDeg.trans (hPowMono (by omega)), hLevelPow, (Siegel2.uniformHeightOrSubspace.exp_bound_to_pow_two hTwoLeX2 hGAux2).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp hDegLe40 hlPrime => ?_⟩
  obtain ⟨n₀, n0, hF⟩ := hl l lp hDegLe40
  have hMXLtL : M + X ^ (c1 + 1) < l := by
    have a := (Nat.lt_pow_self (n := M) (by omega : 1 < X)).le.trans (hPowMono (Nat.le_add_right M (c1 + 1)))
    have b := hPowMono (Nat.le_add_left (c1 + 1) M)
    have d := hPowMono (show M + (c1 + 1) + 1 ≤ (c1 + 1) * finiteness_branch_of_auxiliary_results + 1 + (c1 + 1) + M + finiteness_branch_of_auxiliary_results + 1 by omega)
    rw [pow_succ] at d
    nlinarith
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lw.1; omega)
  have hOddPow : Odd (l ^ n₀) := lo.pow
  have hb := hD.mod.basis
  have hT0NeZero : T 0 ≠ 0 := hb.1.linearIndependent.ne_zero 0
  obtain ⟨u₀, hApproxTransl, place, hValuationCriterion, hOrderBound⟩ := hExistsUnitLift n s₀ y hP.pos hP.ind
  have uH := hOrderBound.1
  obtain ⟨q₀, hq₀⟩ := recursiveBound2 _ _ _ _ 𝒮 Γ hC.intCast_mulVec_eq.cast_val_of_dvd hC.intCast_mulVec_eq.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, e₀, ok, -, -, hGBound, hGAux⟩ := hHeightComparison g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ baseData 𝒮 Γ ρ hD hC _ hq₀ hApproxTransl
  obtain ⟨hφ, hσ, hst⟩ := hGAux _ hOddPow (e₀ + X ^ cH) (Nat.le_add_right _ _)
  obtain ⟨altEval, e1⟩ := hφ s hs
  have eT : (fun j => val altEval (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_finSuccEquiv_apply (fun j => val altEval (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_finSuccEquiv_apply])
  obtain ⟨-, iU, fL, -, sub, -⟩ := hHeightBound16 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD hOddPow ok
  obtain ⟨-, -, fl, -⟩ := hHeightBound16 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD lo ok
  replace sub := sub l (dvd_pow_self l n0.ne')
  have valuation_condition_algebraic_iff : FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) (place.comap G.j) := fun x => by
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
    obtain ⟨s, -, h2⟩ := hExistsSmallSol _ s₀ y _ hLz ⟨u₀, uH, fun e => counting_point_base_ne_zero hC (hq i) (by
      rw [(counting_point_properties hD hC (hq i)).2.2 Q hQ]; exact mul_eq_zero_of_left e _)⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hOrderBound.2.2 _ _ _ _ (Siegel2.uniformHeightOrSubspace.constant_one_admissible s₀ y).1 hLz (Siegel2.uniformHeightOrSubspace.constant_one_admissible s₀ y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this))
  have hValLtCase := fun i (γ : Γ) n₁ 𝓗 (h : place.valuation ((β i u₀).2 I.z) < 1) =>
    hOptimalBound g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ baseData 𝒮 Γ ρ s₀ y k β hBetaSpec R i γ (κ i) u₀ place l n₁ 𝓗 hD hC hP hOrderBound h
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
  have hCardBound : ∀ i, (𝓑 i).card * K ≤ finiteness_branch_of_auxiliary_results * Module.finrank (baseKernel T) (G.K l T ξ) := fun i => by
    have hMemH : ∀ i' γ, upper_companion (G.K l T ξ) (σ i' γ) ∈ (𝓑 i : Set _) → 𝓗 i (transformedAction ρ (κ i') (R i') γ t) := fun i' γ h => by
      obtain ⟨s', a1, a2, a3⟩ := (hIff6 i _).1 h
      have b := valuation_transfer_centered hA lw I (down (hSigmaProp i' γ)) a1
      exact (hValLtOne i' γ _ (b.1.1 a2) (hMono i)).1 ((b.2 _ _).1 a3)
    have u := ncard_inter_bound_small_quotient (K := K) (c' := finiteness_branch_of_auxiliary_results) hUniformization8 hAux49 hA hApproxOf hLogLe lw hC lp.pos hq (fun i γ => down (hSigmaProp i γ)) (𝓑 i) fun i' => by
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
    have f := (hExistsBinaryField n 𝕃 T hb (G.K l T ξ) _ I₀ valuation_condition_algebraic_iff hI).2 _ (sat i)
    have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (𝓑 i).card * K * I₀.card = (𝓑 i).card * I₀.card * K := by ring
      _ = (𝓑 i ∩ I₀).card * K * Module.finrank (baseKernel T) (G.K l T ξ) := by rw [f]; ring
      _ ≤ finiteness_branch_of_auxiliary_results * I₀.card * Module.finrank (baseKernel T) (G.K l T ξ) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨n₀, _, G, altEval, place.comap G.j, Finset.univ.biUnion 𝓑, n0, { hD with mod := { hD.mod with
      ev_eq_matrix_expression := fun i => by rw [← e1.2.1 i, hSumLe48]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2, fun a ha => ?_,
    hHeightAux g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ baseData 𝒮 Γ ρ G l hD hC lo ok, valuation_condition_algebraic_iff, ?_, fun ι h ι' h2 => ?_,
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
    obtain ⟨ι, h1, h2⟩ := (hExistsBinaryField n 𝕃 T hb (G.K (l ^ n₀) T ξ) _ I₁ valuation_condition_algebraic_iff hI₁).1 (upper_companion _ s')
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
end
section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2 Siegel2.uniformHeightOrSubspace.AnalyticRigidity MvPolynomial
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace.I (boundedPoly_prod)
variable {g r M m : ℕ}
theorem exists_bounded_exponent_for_model_transfer (h : Siegel2.uniformHeightOrSubspace.SmallRelationTransfer) (g r M m : ℕ) (R₀ : ℕ) (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hMLe19 : M ≤ R₀)
    (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧ ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : RefinementWitness g r M m) t, ImportedModel S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, hCLe22, H⟩ := h m R₀ hB₀ hm₀
  have hRBound := ZilberPink3.R.card_paired_coord_index_le hB₀ hg₀ hr₀ hMLe19
  obtain ⟨c', hcDef2, hc⟩ := GrowthBounds.PolyBoundedBy.ex <| ((GrowthBounds.PolyBoundedBy.id2.add (GrowthBounds.PolyBoundedBy.const (Fintype.card (PreservesUpper g r M) + 1))).pow c)
  refine ⟨c', (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hB₀ ?_) (by norm_num); rw [hcDef2]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun σ _ L _ _ _ S C X Z T ξ ev N I t h hEvSpec hDataZ => ?_⟩
  obtain ⟨Y, hYDef, hYPowLe⟩ : ∃ Y, Y = X + (Fintype.card (PreservesUpper g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X hEvSpec).trans hDataZ⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, HasPermutationExpansion f D B → HasPermutationExpansion f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) hYPowLe _ (((p.mono d le_rfl).sub2 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := HasPermutationExpansion.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (boundedPoly_prod T I.u)) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (boundedPoly_prod T I.u')) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).sub2 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).sub2 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨baseSet, baseParam, hBaseSpec, h1, h2, h3, h4, q⟩
    refine ⟨baseSet, baseParam, hBaseSpec, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (HasPermutationExpansion.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := hBaseSpec c
      have := hBaseSpec (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
theorem exists_exponent_bound_of_explicit_params (n c2 finiteness_branch_of_auxiliary_results widthFactor hPowerLower2 R₀ : ℕ) (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀) (b₀ : n ≤ R₀) (b₂ : c2 ≤ R₀) (b₃ : finiteness_branch_of_auxiliary_results ≤ R₀) (hWidthLe7 : widthFactor ≤ R₀)
    (b₆ : hPowerLower2 ≤ R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ augmentedPowerBound n c2 X ^ hPowerLower2 → N ≤ (X + l) ^ finiteness_branch_of_auxiliary_results →
    combinedArithmeticBound n c2 widthFactor X l ((X + l) ^ finiteness_branch_of_auxiliary_results) N ≤ X ^ c := by
  have hR : GrowthBounds.PolyBoundedBy _ (cubicFactor n) := ((GrowthBounds.PolyBoundedBy.const _).mul GrowthBounds.PolyBoundedBy.id2).mul GrowthBounds.PolyBoundedBy.id2
  have hK : GrowthBounds.PolyBoundedBy _ (powerProductBound n c2) := ((GrowthBounds.PolyBoundedBy.id2.pow c2).mul (hR.mul (((GrowthBounds.PolyBoundedBy.const (n + 4)).add
    (((GrowthBounds.PolyBoundedBy.id2.pow c2).add (GrowthBounds.PolyBoundedBy.const 1)).mul hR)).pow n))).add (GrowthBounds.PolyBoundedBy.const 1)
  have hY : GrowthBounds.PolyBoundedBy _ (augmentedPowerBound n c2) := (((GrowthBounds.PolyBoundedBy.id2.add hK).pow c2).add (GrowthBounds.PolyBoundedBy.id2.pow c2)).add GrowthBounds.PolyBoundedBy.id2
  have hl : GrowthBounds.PolyBoundedBy _ fun X => augmentedPowerBound n c2 X ^ hPowerLower2 := hY.pow hPowerLower2
  have hW := (GrowthBounds.PolyBoundedBy.id2.add hl).pow finiteness_branch_of_auxiliary_results
  obtain ⟨growthConst, hPolyExponentLe, hW⟩ : ∃ c, c ≤ GrowthBounds.E 1 R₀ ∧ GrowthBounds.PolyBoundedBy c fun X => (X + augmentedPowerBound n c2 X ^ hPowerLower2) ^ finiteness_branch_of_auxiliary_results := by
    refine ⟨_, ?_, hW⟩
    exact (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ ?_) (by norm_num); repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (GrowthBounds.PolyBoundedBy.const 2)).pow widthFactor
  have hD := (GrowthBounds.PolyBoundedBy.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, hcDef2, hc⟩ := GrowthBounds.PolyBoundedBy.ex <| (((hW.mul hD).add (hW.mul (hE.add (GrowthBounds.PolyBoundedBy.const 1)))).add
    (((hE.add (GrowthBounds.PolyBoundedBy.id2.mul hD)).add ((GrowthBounds.PolyBoundedBy.const 2).mul GrowthBounds.PolyBoundedBy.id2)).add hl)).add (GrowthBounds.PolyBoundedBy.id2.pow c2)
  refine ⟨c, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hB₀ ?_) (by norm_num); rw [hcDef2]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ finiteness_branch_of_auxiliary_results ≤ (X + augmentedPowerBound n c2 X ^ hPowerLower2) ^ finiteness_branch_of_auxiliary_results := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ finiteness_branch_of_auxiliary_results = W at h4
  unfold combinedArithmeticBound evenLinearForm
  beta_reduce
  gcongr
theorem relation_valuation_bound (hPrimary : FrobeniusProjectiveFiltration.ExplicitSmallValuationElement) (hST : FrobeniusProjectiveFiltration.vanishingCriterion) (hCanonical : GaloisFrobeniusStatement) (hH : FieldGenerationStatement) (hLocalLog : LocalValuationTransferStatement) (hSubspace : Siegel2.uniformHeightOrSubspace.valuationTransfer) (hDiscBounds : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds)
    (hBaseInput17 : ValuationDominationCountStatement) (hW : WeightedTensor) (hP : Siegel2.uniformHeightOrSubspace.ExistsSmallNondividingPrime) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M)
    (R₀ : ℕ) (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hMLe19 : M ≤ R₀) (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) (hParams20 : LambdaSystemBound g r M R₀) :
    ∃ C c : ℕ, C ≤ GrowthBounds.E 10 R₀ ∧ c ≤ GrowthBounds.E 56 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ GrowthBounds.E 22 (GrowthBounds.E 54 R₀ + X) ∧
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : RefinementWitness g r M m) (c₀ : LayeredIndex g M) (t : CaseIndex g r M)
    (T₁ T₂ : CoordinateFamily (g + r)) (𝔲 : Sub r) (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : integralClosureSubring T →+* ℂ) (N : ℕ), Datum2 I C t (fun i => y i) X Z T ξ ev N → FieldInequalityAt I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → depth4 𝔲 → Module.finrank ℚ (beta2 𝔲 T₁) = Module.finrank ℚ (beta2 𝔲 T₂) → SegmentOutputs 𝔲 (X ^ c) B T₁ T₂ t ∨
    LaurentPoly k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → relMatrix (l ^ n) (CaseMatrixCondition (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (hom_isSaturated_mono (l ^ n) c₀ T₁)
          (hom_isSaturated_mono (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, hCLeE, hCLower, hCanonical⟩ := hCanonical g r M m n lv R₀ hB₀ hg₀ hr₀ hMLe19 hm₀ hn₀ hParams20
  obtain ⟨finiteness_branch_of_auxiliary_results, hWidthLe6, hH⟩ := hH g r M m n lv R₀ hB₀ hg₀ hr₀ hMLe19 hm₀ hn₀
  obtain ⟨widthFactor, hWidthFactorLe, hPrimary⟩ := hPrimary n R₀ hB₀ hn₀
  obtain ⟨hPowerLower2, hPowerLe2, hP⟩ := hP R₀ hB₀
  obtain ⟨c, hCLe22, hc⟩ := exists_exponent_bound_of_explicit_params n c2 finiteness_branch_of_auxiliary_results widthFactor hPowerLower2 _ (hB₀.E 54) (GrowthBounds.le_E_of_le 54 hn₀) hCLower (GrowthBounds.up hWidthLe6) (GrowthBounds.up hWidthFactorLe) (GrowthBounds.up hPowerLe2)
  rw [GrowthBounds.E_comp] at hCLe22
  refine ⟨C, c, hCLeE, hCLe22, fun X => ?_⟩
  obtain ⟨B₀, hBLe7, hCanonical⟩ := hCanonical X
  refine ⟨B₀, hBLe7, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat hDataZ MX hyPolar rk => ?_⟩
  clear hBLe7 hCLeE hCLe22 hCLower hWidthLe6 hWidthFactorLe hPowerLe2
  have hTwoLeX2 := hd.two
  have hXPowLe : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X hTwoLeX2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hCanonical L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (powerProductBound n c2 X) hd hat (hXPowLe.trans hDataZ) hyPolar rk with h | ⟨J, levelPowerOperator, hIndexJ, hJBound12, hLevelPow, hJProp4, hl⟩
  · exact .inl (segment_outputs_mono h (by exact_mod_cast hXPowLe) le_rfl)
  right
  obtain ⟨l, lp, hlBound, hlMod, hDegLe40⟩ := hP (augmentedPowerBound n c2 X) levelPowerOperator (hTwoLeX2.trans (Nat.le_add_left _ _)) hLevelPow
    (hJProp4.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hXLtL : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) hlBound
  obtain ⟨n₀, e, G, altEval, O, B, n0, hd', ok, hto, hU, sep, valuation_condition_algebraic_iff, hBc, sat, hB⟩ := hl l lp hDegLe40
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) hlBound)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ altEval N G l hd' odd ok
  obtain ⟨-, -, hDeg, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ altEval N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X hTwoLeX2 l _ hlMod hN
  have hFinrankPos : 0 < Module.finrank (baseKernel T) (G.K l T ξ) := Module.finrank_pos
  have hSumPowPos : 0 < (X + l) ^ finiteness_branch_of_auxiliary_results := pow_pos (by omega) _
  have hXPowLeSumPow : X ^ finiteness_branch_of_auxiliary_results ≤ (X + l) ^ finiteness_branch_of_auxiliary_results := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, hPsiMem, hψ, hPsiBound⟩ := hPrimary L T hd'.mod.basis κ x ((X + l) ^ finiteness_branch_of_auxiliary_results) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono hXPowLeSumPow (pow_le_pow_right₀ one_le_two hXPowLeSumPow)) hIndexJ hJBound12 sep valuation_condition_algebraic_iff sat
    (weighted_count_lt_power hFinrankPos hSumPowPos hBc)
  have hDegLeFinrank : FrobeniusProjectiveFiltration.indexWeight T (ψ : L) ≤ Module.finrank (baseKernel T) (G.K l T ξ) := filtrationScore_le_genericInner _ ψ
  generalize Module.finrank (baseKernel T) (G.K l T ξ) = N₁ at hF hFinrankPos hψ hPsiBound hDegLeFinrank
  generalize (X + l) ^ finiteness_branch_of_auxiliary_results = W at hF hSumPowPos hψ hPsiBound
  have hWeightSumEq : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have hWeightProductEq : N₁ * W * cubicFactor n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubicFactor; ring
  rw [hWeightSumEq] at hψ
  change diagonalEqualizer T (ψ : L) _ (2 ^ evenLinearForm n widthFactor X W N₁) at hψ
  rw [hWeightProductEq] at hPsiBound
  unfold combinedArithmeticBound at hF
  have hDPos : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hPsiBound hDPos
  generalize evenLinearForm n widthFactor X W N₁ = E at hF hψ
  have x0 : val altEval (ψ : L) ≠ 0 := fun e => hPsiMem (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ altEval ψ D E N₁ Z hd'.mod.indep hψ hDegLeFinrank (by omega) (by omega) e))
  have z0 : val altEval (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((HasPermutationExpansion.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := hDiscBounds m _ L _ X Z T ξ altEval N ψ D _ hd'.mod hOneLeTwoPow hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hXDPos : 0 < X * D := Nat.mul_pos (by omega) hDPos
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine valuation_bound_mono (valuation_bound_add_of_cover hW ((hW k).2.1 _ p0) (hBaseInput17 k (Fin m) y (y I.z) (val altEval ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le hOneLeTwoPow (one_le_pow₀ one_le_two)) (Nat.mul_pos hXDPos (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro hMem2 ⟨hyMem11, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← valuation_comap_lt_one_iff, e, valuation_comap_lt_one_iff, map_natCast] at this
    have hyMemO : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ hyMem11 i)
    refine hSubspace m n L _ X Z T ξ altEval N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 valuation_condition_algebraic_iff
      (u N ((Dvd.intro_left _ rfl).mul_right _)) hyMemO fun σ h1 h2 => ?_
    exact hPsiBound _ ((hB σ h1).2 (hLocalLog g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ altEval N (l ^ n₀) _ G _ O' (Siegel2.uniformHeightOrSubspace.bracket2 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) hyMemO
      (hM O' e l n₀ lp hXLtL n0 (u l (Dvd.intro_left _ rfl))) (over_galois_translate valuation_condition_algebraic_iff σ) ((valuation_comap_lt_one_iff _ O _).2 h1) h2 (hB σ h1).1))
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogPowProductLe : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 hXDPos
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := le_div_add_of_mul_le (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have hBoundAux := log_le_of_le_two_pow2 (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have hSumLe48 : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem number_field_place_statement_of_inputs : FrobeniusProjectiveFiltration.ExplicitModelWithGenerator → FrobeniusProjectiveFiltration.ExplicitSmallValuationElement → FrobeniusProjectiveFiltration.vanishingCriterion → Siegel2.uniformHeightOrSubspace.SmallRelationTransfer → GaloisFrobeniusStatement → FieldGenerationStatement → LocalValuationTransferStatement → Siegel2.uniformHeightOrSubspace.valuationTransfer → Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds → ValuationDominationCountStatement → WeightedTensor →
  Siegel2.uniformHeightOrSubspace.ExistsSmallNondividingPrime → NumberFieldPlaceStatement := by
  intro h2 hPrimary hST hSTBound hCanonical hH hLocalLog hSubspace hDiscBounds hBaseInput17 hW hP g r M m lv R₀ hB₀ hg₀ hr₀ hMLe19 hm₀ hParams20
  obtain ⟨c1, hCOneLe3, hR⟩ := exists_bounded_exponent_for_model_transfer hSTBound g r M m R₀ hB₀ hg₀ hr₀ hMLe19 hm₀
  obtain ⟨C, hC1Le, hCLeE, hCGe⟩ : ∃ C, c1 ≤ C ∧ C ≤ GrowthBounds.E 56 R₀ ∧ GrowthBounds.E 56 R₀ ≤ C := ⟨_, GrowthBounds.up hCOneLe3, le_rfl, le_rfl⟩
  obtain ⟨C', hCPrimeLe2, h2⟩ := h2 m C _ (hB₀.E 56) (GrowthBounds.le_E_of_le 56 hm₀) hCLeE
  rw [GrowthBounds.E_comp] at hCPrimeLe2
  obtain ⟨c, hcDef2, hc⟩ := GrowthBounds.PolyBoundedBy.ex <| (((GrowthBounds.PolyBoundedBy.id2.add (GrowthBounds.PolyBoundedBy.const M)).add (GrowthBounds.PolyBoundedBy.const (2 * (g + r)))).pow C').pow (C + 1)
  have hCLe22 : c ≤ GrowthBounds.E 66 R₀ := (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 61) hB₀ ?_) (by norm_num); rw [hcDef2]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
  clear hcDef2
  refine ⟨GrowthBounds.E 10 R₀, c, GrowthBounds.E_mono_index (by norm_num) _, hCLe22, fun P hP2 => ⟨_, le_rfl, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz hyPolar rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P hP2
  have h0 := ht_nonneg y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, hG7, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, pulledComponent, DomainOrbitGeometry, mod, hUnitCancel⟩
  · have hGAbsPos : 0 < G.natAbs := Int.natAbs_pos.2 hG7
    refine .inr (valuation_bound_mono ((hW k).2.1 _ hGAbsPos) (fun O ⟨hyMem11, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (FrobeniusProjectiveFiltration.aeval_mem O hyMem11 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_of_le_two_pow2 (a := P ^ c) hGAbsPos (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have hTwoLeX2 : 2 ≤ X := by omega
  obtain ⟨cBound, cn, hConstantBound2, hCnBound, hCoverResult⟩ := relation_valuation_bound hPrimary hST hCanonical hH hLocalLog hSubspace hDiscBounds hBaseInput17 hW hP g r M m n lv (pos_of_level_witness lv) R₀ hB₀ hg₀ hr₀ hMLe19 hm₀
    (nm.le.trans hm₀) hParams20
  obtain ⟨extWitness, hWeightBound9, hCoverResult⟩ := hCoverResult X
  have hC := hCnBound.trans hCGe
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) (hC.trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left DomainOrbitGeometry _)).trans hc
  rcases hCoverResult L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨hTwoLeX2, mod, hUnitCancel, hR _ L _ _ X _ T ξ ev N' I t mod hTwoLeX2 (up _ hC1Le)
    (isTagged_map_mono (algebraMap k ℂ) his hConstantBound2 (by omega)), z0⟩ hat
    (up _ hC) (by omega) hyPolar rk with h | h
  · exact .inl (segment_outputs_mono h top (GrowthBounds.up (ZilberPink3.R.shift (hB₀.E 66) (GrowthBounds.E_mono_index (by norm_num) _) hCLe22
      ((DomainOrbitGeometry.trans ((Nat.le_self_pow (by omega) _).trans hc)).trans Nat.lt_two_pow_self.le) hWeightBound9)))
  · exact .inr (valuation_bound_mono h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt pulledComponent hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))
end MixedShimura2.Special2.K
end
