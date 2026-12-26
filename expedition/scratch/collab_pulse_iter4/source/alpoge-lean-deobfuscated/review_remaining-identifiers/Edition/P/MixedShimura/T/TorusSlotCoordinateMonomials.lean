/- Reading edition
Computes theta coordinates of lifted mixed points as products of base coordinates,
exponentials and torus variables, and recovers a lifted point from equalities of matching
degree monomial values.
-/

import P.SpecialSubvarieties.P.ProjectiveTransferTowerBounds
import P.MixedShimura.M.MixedJacobiTransferCompatibility
import P.MixedShimura.T.TorusTranslateFibersAndDimension

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Siegel2 Matrix Complex MvPolynomial ZilberPink3 ZilberPink3.ProjectiveTransfer
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le E_comp E_mono E_mono_index le_E le_E_of_le le_E_one_of_Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g n M : ℕ}

def firstDiagonalIndex (o : UpperIndex (n + 1)) : UpperIndex (n + 1) := if pairIndicator o 0 = 1 then some ⟨(0, 0), le_rfl⟩ else none
def succDiagonalIndex (o : UpperIndex (n + 1)) (j : Fin n) : UpperIndex (n + 1) := if pairIndicator o j.succ = 1 then some ⟨(j.succ, j.succ), le_rfl⟩ else none
theorem baseSlot_vector (o : UpperIndex (n + 1)) : pairIndicator (firstDiagonalIndex o) 0 = pairIndicator o 0 ∧ ∀ j : Fin n, pairIndicator (firstDiagonalIndex o) j.succ = 0 := by
  unfold firstDiagonalIndex
  split_ifs with h
  · exact ⟨by rw [h]; simp [pairIndicator], fun j => by simp [pairIndicator]⟩
  · exact ⟨((indexVector_zero_or_one o 0).resolve_right h).symm, fun _ => rfl⟩
theorem coord_baseSlot_eq (b1 : hBOne) {T : CoordinateFamily (g + (n + 1))} (h : T ∈ siegelBlockMatrices g (n + 1)) (o : UpperIndex (n + 1)) (c : LayeredIndex g M) :
    co M T (firstDiagonalIndex o, c) = eval2 M (tau2 T) (fun i => lowerUnit T i 0 * pairIndicator o 0) c * hIdem4 (ProjectiveTransfer.segmentProfile o 0 0 * hSignSq T 0 0) := by
  rw [co_eq_theta_mul_trace_character b1 h]
  congr 2
  · funext i; simp [mulVec, dotProduct, Fin.sum_univ_succ, (baseSlot_vector o).1, (baseSlot_vector o).2]
  · simp [traceCharacter, ProjectiveTransfer.segmentProfile, trace, mul_apply, Fin.sum_univ_succ, (baseSlot_vector o).1, (baseSlot_vector o).2]
theorem coord_mixedModel_eq_prod (H : FiniteCoords) (b1 : hBOne) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (o : UpperIndex (n + 1)) (c : LayeredIndex g M) : co M (point2 τ (firstColumnMatrix n v) (size2 y + t • single 0 0 1)) (o, c) =
      eval2 M τ (fun i => v i * pairIndicator o 0) c * hIdem4 (ProjectiveTransfer.segmentProfile o 0 0 * t) * ∏ j, if pairIndicator o j.succ = 1 then y j else 1 := by
  rw [co_eq_theta_mul_trace_character b1 (H.mem_hom_iff_intertwines hτ _ (logDiag_add_corner_isSymm y t)), H.tau_point_to_model hτ _ (logDiag_add_corner_isSymm y t), H.lowerUnit_pointToModel hτ _ (logDiag_add_corner_isSymm y t),
    H.subspaceBlock_pointToModel hτ _ (logDiag_add_corner_isSymm y t), character_logDiag_add_corner (α := fun j => if pairIndicator o j.succ = 1 then 1 else 0) (fun j => by
      rcases indexVector_zero_or_one o j.succ with h | h <;> simp [ProjectiveTransfer.segmentProfile, h]) hy, mul_assoc]
  congr 2
  · funext i; simp [mulVec, dotProduct, firstColumnMatrix, Fin.sum_univ_succ]
  · simp only [pow_ite, pow_one, pow_zero]
theorem logLift_eq_lift_add_slot (p : SiegelFiberTorusPoint g n) (t : ℂ) : jacobiBlockMatrix p t = signMatrix p + firstDiagonalShift g n t := by
  have : (diagonal (Fin.cons t fun j => log (p.2.2 j) / (Real.pi * I)) : CoordinateFamily (n + 1)) = size2 p.2.2 + t • single 0 0 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [size2, diagonal_apply, single_apply, (Fin.succ_ne_zero _).symm]
  simp only [jacobiBlockMatrix, this]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [signMatrix, firstDiagonalShift, idempotent_combination_mul, firstColumnMatrix]
theorem lift_add_slot_eq_model (H : FiniteCoords) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) (y : Fin n → ℂ) (t : ℂ) :
    signMatrix (τ, remaining_condition τ v, y) + firstDiagonalShift g n t = point2 τ (firstColumnMatrix n v) (size2 y + (jacobiPhase τ v + t) • single 0 0 1) := by
  rw [embedPoint_eq_pointToModel, firstDiagonalShift, ← H.point_to_model_add_corner hτ _ (logDiag_add_corner_isSymm y _), add_assoc, ← add_smul]
theorem monomial_single_add_sum_single {κ ι : Type} [Fintype ι] (x : κ → ℂ) (a : κ) (f : ι → κ) :
    monomialEval2 x (Finsupp.single a 1 + ∑ j, Finsupp.single (f j) 1) = x a * ∏ j, x (f j) := by
  rw [monomialValue_add2, monomialValue_sum]; simp [monomialEval2]
def monomialsAgreeOnLifts (g n M : ℕ) (β β' : PreservesUpper g (n + 1) M →₀ ℕ) : Prop := β.degree = n + 1 ∧ β'.degree = n + 1 ∧
  ∀ p ∈ univ2 g n, ∀ t, monomialEval2 (co M (signMatrix p + firstDiagonalShift g n t)) β = monomialEval2 (co M (signMatrix p + firstDiagonalShift g n t)) β'
theorem exists_lift_of_monomial_relations (H : FiniteCoords) (hRegimeBound : JacobiRealModelStatement) (b1 : hBOne) {T : CoordinateFamily (g + (n + 1))} (h : T ∈ siegelBlockMatrices g (n + 1)) (off : ∀ o, ∃ c, co M T (o, c) ≠ 0)
    (hb : ∀ β β', monomialsAgreeOnLifts g n M β β' → monomialEval2 (co M T) β = monomialEval2 (co M T) β') :
    ∃ p ∈ univ2 g n, ∃ t, co M T = co M (signMatrix p + firstDiagonalShift g n t) := by
  obtain ⟨c₀, h₀⟩ := off none
  have key : ∀ o c, co M T (o, c) = co M T (firstDiagonalIndex o, c) * ∏ j : Fin n, if pairIndicator o j.succ = 1 then
      co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) else 1 := fun o c => by
    have := hb (Finsupp.single (o, c) 1 + ∑ _j : Fin n, Finsupp.single (none, c₀) 1)
      (Finsupp.single (firstDiagonalIndex o, c) 1 + ∑ j, Finsupp.single (succDiagonalIndex o j, c₀) 1) ⟨by simp [add_comm], by simp [add_comm],
        fun p hp t => by
          obtain ⟨τ, hτ, v, y, hy, rfl⟩ := exists_standard_form_of_mem hRegimeBound hp
          rw [monomial_single_add_sum_single, monomial_single_add_sum_single, lift_add_slot_eq_model H hτ, coord_mixedModel_eq_prod H b1 hτ v hy _ o, coord_mixedModel_eq_prod H b1 hτ v hy _ (firstDiagonalIndex o), mul_assoc _ (∏ _, _),
            mul_assoc _ (∏ _, _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          simp only [ProjectiveTransfer.segmentProfile, of_apply, (baseSlot_vector o).1, (baseSlot_vector o).2, zero_ne_one, if_false, one_mul]
          refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
          unfold succDiagonalIndex
          split_ifs
          · rw [coord_diagSlot_eq_mul H b1 hτ v hy, mul_comm]
          · rw [one_mul]⟩
    rw [monomial_single_add_sum_single, monomial_single_add_sum_single] at this
    rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun _ _ => h₀) this, mul_div_assoc, ← Finset.prod_div_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    unfold succDiagonalIndex
    split_ifs
    exacts [rfl, div_self h₀]
  have hy : ∀ j : Fin n, co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) ≠ 0 := fun j z => by
    obtain ⟨c, hc⟩ := off (some ⟨(j.succ, j.succ), le_rfl⟩)
    exact hc (by rw [key, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [z]; simp [pairIndicator]), mul_zero])
  refine ⟨(tau2 T, remaining_condition (tau2 T) fun i => lowerUnit T i 0, _), ⟨h.2, hy⟩, hSignSq T 0 0 - jacobiPhase (tau2 T) fun i => lowerUnit T i 0,
    funext fun x => ?_⟩
  rw [lift_add_slot_eq_model H (τ := tau2 T) h.2, add_sub_cancel, coord_mixedModel_eq_prod H b1 (τ := tau2 T) h.2 _ hy _ x.1 x.2, ← coord_baseSlot_eq b1 h, ← key]

def SymmetricSubspaceDataExist : Prop := ∀ g M, logT 6 g M → ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (AsympMonotone g r M 𝔲)
theorem projective_transfer_of_auxiliary_hypotheses (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (hSpecial3 : ClosedZeroLocusOfGrowthBound) (go : UniformThetaBoundsAndRelations) (sp : LevelThreeSpecialSetSpec) (mu' : SymmetricSubspaceDataExist) (z : LiftedFinitenessCount) :
    EffectiveJacobiZilberPink := by
  intro g n M hM hd Γ hN V hV
  have H : FiniteCoords := ⟨G.f.hLTwo, G.f.hSecondAux2, l.hML2, l.hOptimalInput, l.hSymmetricInput, l.hMFourth⟩
  have hRegimeBound := abelianToolkit_holds G.f.hLTwo
  have us := mixed_chart_statement_of_inputs G.f l.hML2 l.hOptimalInput l.hSymmetricInput l.hMFourth l.hMatrixInput l.subvar l.subvarSpec l.dataExists l.algebraic b.hB1 b.hMLeB2
  have lv := level_condition_of_dvd hM hd
  have hLv6 : logT 6 g M := lv.mono (by norm_num) le_rfl
  have hGood := (go g M hLv6).good
  have hDetProd2 := b.hMLeB2 g (n + 1) M _ _ hGood
  obtain ⟨⟨hMd1, md'⟩, -⟩ := b.hDefMatrix g (n + 1) M _ _ hGood
  obtain ⟨D₀, e, d1, d2⟩ := exists_linear_coordinate_family l.hMatrixInput hDetProd2 md'
  obtain ⟨D⟩ := mu' g M hLv6 (n + 1) (hENondegenerate2 n) cornerLine_isSymm
  have s1 := sp g M hLv6 _ _ D
  obtain ⟨P, hP⟩ := (l.hOptimalInput g (n + 1)).2.1
  obtain ⟨hUs, -⟩ := pure_transfer_compatible G.f l.hML2 l.hOptimalInput l.hSymmetricInput l.hMFourth l.hMatrixInput l.subvar l.faithfulEmb k.projTransport b.hB1 b.hMLeB2 b.hDefMatrix b.hBoundInput3 hSpecial3 hGood hM
    dvd_rfl D₀ (sp g M hLv6 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  obtain ⟨e1, e2⟩ := dim_optimal_eq_of_closed_eq hUs D₀.SpecialSet2
  have hModel := (invariants_of_closed_eq hUs D₀.SpecialSet2).2.1 (G.f.hDyadicTheta _ _ _ _ _ _ _ _ _ D₀.model (sp g M hLv6 _ _ D₀)).1
  obtain ⟨c1, hC1⟩ := mixed_transfer_compatible H hRegimeBound l.hMatrixInput G.f l.subvar k.projTransport b.hB1 b.hMLeB2 b.hBoundInput3 hSpecial3 us
    (jacobi_zero_descent_holds H G.f.hThetaExtension G.f.hTripleForm l.hMatrixInput b.hB1 b.hMLeB2 hRegimeBound) hGood hM dvd_rfl D s1 hN V hV
  obtain ⟨-, 𝔶, hSpec, v1, v2, v3, -⟩ := us g n M _ _ hGood D
  have sY : D.SpecialSet2 (up (siegelBlockMatrices g (n + 1)) D.θ signMatrix (univ2 g n)) := ⟨𝔶, hSpec, v1, v2, v3⟩
  have hPredMem := fun p (h : p ∈ univ2 g n) => (lift_mem_and_project_lift H hRegimeBound h).1
  have c2 := closed_up_of_closed_image (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.Closed2 (siegelBlockMatrices g (n + 1)) D.coordForm W → ∀ p ∈ univ2 g n, ∀ t, signMatrix p + firstDiagonalShift g n t ∈ W ↔ signMatrix p ∈ W :=
    fun W c p hp t => mem_closed_of_proportional c (hPredMem p hp) (add_slot_mem_domain H (hPredMem p hp) t)
      ((theta_rel_iff_exists_group_slot H l.hMatrixInput D (hPredMem p hp) (add_slot_mem_domain H (hPredMem p hp) t)).2 ⟨1, one_mem _, t, (arithmeticAction_one_apply _).symm⟩)
  simp only [JacobiEquationBounds, FewJacobiOptimal, JacobiRelationDegreeBound, JacobiSpecialComplexityBound, logLift_eq_lift_add_slot]
  refine ⟨⟨{Q | (∃ j, Q.IsHomogeneous j) ∧ ∀ T ∈ up (siegelBlockMatrices g (n + 1)) D.θ signMatrix V, eval (co M T) Q = 0}, fun Q h => h.1,
    fun p hp t => ?_⟩, ?_⟩
  · rw [← mem_up_iff hPredMem c1 hp, ← st _ c2 p hp t]
    refine ⟨fun h Q x => x.2 _ h, fun h => by_contra fun x => ?_⟩
    obtain ⟨_, ⟨j, Q, hQMem, -, rfl⟩, hWidth, hFinal⟩ := exists_separator_of_closed ((closed_iff_closed_and_orbit_stable b hGood).1 c2).1 (add_slot_mem_domain H (hPredMem p hp) t) x
    exact hFinal (h Q ⟨⟨j, hQMem⟩, hWidth⟩)
  rintro δ Dg hHeight h0 ⟨K, _, 𝒢, hAdjoint, hkAddTwo, hEq⟩
  have am : ∀ (x : PreservesUpper g (n + 1) M → ℂ) β β', aeval x (monomial β (1 : K) - monomial β' 1) = 0 ↔ monomialEval2 x β = monomialEval2 x β' :=
    fun x β β' => by simp only [map_sub, aeval_monomial, map_one, one_mul, sub_eq_zero, monomialEval2]
  have hIdealMem : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', monomialsAgreeOnLifts g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      (∃ j ≤ δ + n + 1, Q.IsHomogeneous j) ∧ ∀ m, Height.logHeight₁ (Q.coeff m) ≤ hHeight * Module.finrank ℚ K := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact ⟨(hkAddTwo Q h).1.imp fun j y => ⟨by omega, y.2⟩, (hkAddTwo Q h).2⟩
    · refine ⟨⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩, fun m =>
        le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)⟩
      classical
      simp only [coeff_sub, coeff_monomial]
      split_ifs <;> simp
  obtain ⟨ω, ⟨n1, hMaxEq, -⟩, hWidthBound, hGeodesic, hOmega⟩ := optimal_subvarieties_count z lv D₀ e d1 d2 h0 hAdjoint hIdealMem (Z := up (siegelBlockMatrices g (n + 1)) D.θ signMatrix V) (by
    rw [upperSet_chartData_eq_closure H hRegimeBound l.hMatrixInput hDetProd2 D (closed_subset_ambient hV)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := add_slot_mem_domain H (hPredMem p (closed_subset_ambient hV hp)) t
      refine ⟨H.arithmetic_action_mem ((hDetProd2.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := (hIdealMem Q h).1
      refine homogeneous_vanishing_proportional y (((hDetProd2.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(hEq p (closed_subset_ambient hV hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (closed_subset_ambient hV hp) t)]
    · obtain ⟨p, hp, t, x⟩ := exists_lift_of_monomial_relations H hRegimeBound b.hB1 h.1 (hDetProd2.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := hDetProd2.sep _ (add_slot_mem_domain H (hPredMem p hp) t) T h.1 (x ▸ proportional_refl _)
      exact ⟨γ, a, _, ⟨p, (hEq p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩)
  rw [e2] at hWidthBound hGeodesic hOmega
  have of := fun W => optimal_transfer_of_slot_invariant G l k b hGood s1 hModel c2 (W := W)
  have sub : {W | MixedShimura2.Optimal2 (univ2 g n) (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) V W} ⊆ (fun W' => hull2 (jacobiOrbitRel Γ)
      {p ∈ univ2 g n | signMatrix p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := hC1 W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(hWidthBound.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (hWidthBound.image _)).trans (Set.ncard_image_le hWidthBound)).trans hGeodesic) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, hWSpec⟩, hRest⟩ := hC1 W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, Q, p1, p2, hTwoPowLe, hResidueMem⟩ := exists_homogeneous_vanishing_union (x := fun T => co M T ∘ c) (hWidthBound.subset (Set.sep_subset _ fun W' =>
      F.dim (siegelBlockMatrices g (n + 1)) (F.coordForm (co M)) W' = MixedShimura2.dim (univ2 g n) (jacobiPolynomialFunctions Γ n) W + 1))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) hWidthBound).trans hGeodesic) fun W' h => by
        have := (hOmega W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, Q, le_trans (by exact_mod_cast p1) hMaxEq, p2, hTwoPowLe, fun p hp t => ?_⟩
    obtain ⟨W', theta_mem_projective_cone, y2, hDimSplit⟩ := hRest p hp
    exact hResidueMem _ ⟨W', ⟨(of W' theta_mem_projective_cone).1, (subvariety_dim_succ_of_slot G l k b hGood theta_mem_projective_cone.1).2.trans (congrArg (· + 1) hDimSplit)⟩,
      (st W' theta_mem_projective_cone.1.1 p (closed_subset_ambient o.1.1 hp) t).2 y2⟩
  · obtain ⟨_, theta_mem_projective_cone, 𝔥, T, y2, hDimSplit, rfl⟩ := (hOmega W' (of W' x1).1).2
    rw [(of W' x1).2] at theta_mem_projective_cone
    have cS := (s1.sub _ theta_mem_projective_cone.1.1).1.1
    have hScaleMem := up_preimage_eq_of_subset hPredMem cS (theta_mem_projective_cone.2 ⟨sY, x1.2.1.trans fun _ ⟨a, p, hp, x⟩ => ⟨a, p, closed_subset_ambient hV hp, x⟩⟩)
    refine ⟨_, hWSpec _ ⟨fun _ h => h.1, hScaleMem.symm ▸ theta_mem_projective_cone.1.1⟩ (hScaleMem.symm ▸ theta_mem_projective_cone), 𝔥, ω, n1, hDimSplit, congrArg _ (Set.ext fun p =>
      and_congr_right fun hp => ?_)⟩
    rw [← st _ cS p hp 0, ← (((l.hMatrixInput g _).2.2 T y2.1).2.2.1 𝔥 y2).2]
    refine ⟨fun ⟨γ, a, T', x, y⟩ => ⟨T', x, y ▸ ((hDetProd2.mem γ).1 a).2 T' x.1⟩, fun ⟨T', x, y⟩ => ?_⟩
    obtain ⟨γ, a, w⟩ := hDetProd2.sep T' x.1 _ (add_slot_mem_domain H (hPredMem p hp) 0) y
    exact ⟨γ, a, T', x, w⟩
end MixedShimura2.ProjectiveTransfer
