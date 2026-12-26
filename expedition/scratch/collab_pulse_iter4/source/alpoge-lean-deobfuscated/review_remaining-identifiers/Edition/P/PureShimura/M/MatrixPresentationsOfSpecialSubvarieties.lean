/- Reading edition
Defines bounded matrix presentations of special subspaces into finitely many standard
targets and shows that such presentations exist, are injective or zero, and have
transition matrices with polynomially bounded denominators.
-/

import P.PureShimura.B.BoundedDenominatorMatrices
import P.PureShimura.C.CentralizersAndBoundedFrameworkPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.LT Siegel2.FrobeniusProjectiveFiltration
open Top (boundedSubspaceWithPrime)
open SubdataAndModularForms (hMem8 hasBoundedRepresentationData)
variable {S : Scheme2} {D D' D'' : Datum2} {U : RationalSubspace D.n} {y : Vec2 D.n ℝ}

variable (S U y) in
def HasGoodImage (𝒰 : Set (RationalSubspace D'.n)) (α : SymplecticGrowth D D') (B : ℕ) : Prop := (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∧ ∃ W ∈ 𝒰, ∃ x ∈ project2 W, ∃ k t,
  (S.C D').Support2 k x ∧ (S.C D').HasIntegralHeightBound k x B ∧ finrank ℚ k ≤ B ∧ FrameworkConditions D' x (U.map α.mulVecLin) t B ∧ IsIntertwiner D D' U α y x
theorem exists_good_image (X : Ext S) (ty : TorusDecompositionFacts) (exceptionRateNNReal : combinedStabilizerBound S) (r1 : hSizeBound8 S) (gatherAt : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties)
    (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (fd : F.FiniteCompatibleSubspacesAtLevel) (scaleChain : BlockStatementFamily) (p0 : DominatingRationalVectorExists) (t1 : HeightSizeComparisons) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) {α : SymplecticGrowth D D'} {U₀} (h : D.Hom D' α) (s : boundedSubspaceWithPrime D' U₀)
    (cr : hasBoundedRepresentationData D') (l : ∀ a, α *ᵥ a ∈ U₀) : ∃ (𝒰 : Set (RationalSubspace D'.n)) (c : ℕ), 𝒰.Finite ∧ (∀ W ∈ 𝒰, boundedSubspaceWithPrime D' W) ∧
      ∀ y k η U (Z B : ℕ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → IsMinimalFlat D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.level2 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → HasGoodImage S U y 𝒰 (castMap2 γ * α) B := by
  have a0 : ∀ y ∈ D.X, D'.IsAdmissibleExtension U₀ (realMatrix α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, mem_real_span_iff_rho_add_central.2 fun φ => functional_comp_realMatrix_mulVec φ α y ▸ l _⟩
  obtain ⟨N₀, n0⟩ := (overflow_le_bucket_capacity _ _ _ (compatible_of_admissible (a0 _ (mem_connectedComponentIn D.mem)))).1
  obtain ⟨c₀, PP, c0, gatherAt⟩ := gatherAt D'
  have fin : {W | boundedSubspaceWithPrime D' W ∧ W ∈ ⋃ P ∈ PP, {U | D'.PrimePowerOrbitLocalSpec U N₀ ∧ ∃ y, D'.IntegralChangeOfBasis P c₀ y ∧ D'.TorsionMatrixCompatibility U y}}.Finite :=
    (PP.finite_toSet.biUnion fun P _ => fd D' P c₀ N₀ c0).subset fun _ => And.right
  obtain ⟨c₁, hm⟩ := X.selectionMatrix.2.1 D D' α h
  obtain ⟨c₂, r1⟩ := exists_uniform_bound_of_finite fin fun W u => r1 D' W u.1
  obtain ⟨c₃, hc2⟩ := exists_uniform_bound_of_finite PP.finite_toSet fun P _ => exists_bounded_framework_point smul_of_isIntegral overflow_le_bucket_capacity minLie scaleChain p0 t1 D' P c0
  obtain ⟨c₄, exceptionRateNNReal⟩ := exceptionRateNNReal D' cr
  obtain ⟨e₁, b1⟩ : encodedChartWitness fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2 := by pb
  obtain ⟨c, b2⟩ : encodedChartWitness fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃ := by pb
  refine ⟨_, c, fin, fun _ => And.left, fun y k η U Z B hB h1 ex z b => ?_⟩
  have hZFirst := h1.1
  have hRankLe : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace b1 := b1 Z (by omega)
  replace b2 := (b2 Z (by omega)).trans b
  beta_reduce at b1 b2
  obtain ⟨k₁, -, hkRank, hkAddTwo, hLower⟩ := hm y k η hB h1
  replace hkRank := hkRank.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans hRankLe))
  obtain ⟨γ, g1, P, g2, hEq⟩ := gatherAt _ hkAddTwo.1
  refine ⟨γ, g1, fun i => ?_⟩
  have hGamma := (((lv D' 3).1 γ).1 g1).1
  have h' := hom_comp3 h ((lv D' 3).2 γ hGamma).2.2
  have i' : ∀ a ∈ U, (castMap2 γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← inv_mem3 γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := compatible_of_hom (U := U) h' hB.1
  have e' := w.map9 ex i' ((Submodule.map_mono ex.2.1).trans (partner_map_le_of_hom h' hB.1))
  rw [show realMatrix (castMap2 γ * α) *ᵥ y = act2 γ (W.reindexRat α y) by rw [ratMatrixToReal_mul, ← mulVec_mulVec, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]; rfl] at w e'
  have o := (PrimeFiltrationFamily.translateWitt lv map_arithmeticAction2 hGamma (compatible_of_admissible (a0 y hB.1))).1
  have m := PrimeFiltrationFamily.arithmetic_action_mem_mapped_span (γ := γ) (a0 y hB.1).2.2
  have u := And.intro (boundedSubspace_map_of_stabilizes hGamma s o.2.1) (Set.mem_biUnion (t := fun P => {U | D'.PrimePowerOrbitLocalSpec U N₀ ∧ ∃ y, D'.IntegralChangeOfBasis P c₀ y ∧ D'.TorsionMatrixCompatibility U y}) g2
    ⟨PrimeFiltrationFamily.projection_level_map_aut hGamma n0, _, hEq, o⟩)
  replace hLower := integralSize_smul_of_congruence g1 hkAddTwo.1 hEq.1 (integralSize_mono2 (η' := (Z ^ c₁ : ℕ)) hLower le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace hkAddTwo := (zilber_pink_of_orthogonal_to_both D' _ k₁ _ hkAddTwo).1 γ g1
  obtain ⟨c', hc, hExt⟩ := r1 _ u
  obtain ⟨N, n1, neg_one_zpow_mul_self3⟩ := hExt _ m k₁ _ _ hkAddTwo hLower e'
  replace neg_one_zpow_mul_self3 : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast neg_one_zpow_mul_self3).trans
    ((pow_le_pow (by omega) (by omega) hc).trans ((le_self_add.trans le_self_add).trans b1))
  obtain ⟨c'', hcDoublePrime, hcDoubleSpec⟩ := hc2 P g2
  obtain ⟨t, x, x1, hScaled, hCubic2, hRest⟩ := hcDoubleSpec _ (U.map (castMap2 γ * α).mulVecLin) _ (Z ^ e₁) (by omega) hEq m u.1.1 (forall_mem_map_of_forall fun a _ =>
    ⟨_, l a, mulVec_mulVec a (castMap2 γ) α⟩) e' ⟨N, neg_one_zpow_mul_self3, n1⟩ ⟨N₀, by omega, PrimeFiltrationFamily.projection_level_map_aut hGamma n0⟩
  have hPowLe := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) hcDoublePrime
  obtain ⟨k', -, hFirstCond, hSum, hCubic, -⟩ := exceptionRateNNReal _ k₁ _ _ t x _ hkAddTwo hLower (commutantSpan_preserves_flat e'.1) (level_mul n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (centralizer_toFamily_eq.symm ▸ x1) (centralizer_toFamily_eq.symm ▸ hCubic2.fix_advice.1) (hRest.trans (Int.ofNat_le.2 (hPowLe.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have hBLarge : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) neg_one_zpow_mul_self3
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans b2)
  have hLe := hPowLe.trans (le_add_self.trans b2)
  exact ⟨i', _, u, x, hScaled, k', t, hSum, integralSize_mono2 hCubic le_rfl hBLarge, Nat.cast_le.1 (hFirstCond.trans hBLarge), ⟨⟨hCubic2.map9.1, hCubic2.map9.2.imp fun _ v =>
    ⟨v.1.trans hLe, v.2⟩⟩, hCubic2.fix_advice.1, fun j => (hCubic2.fix_advice.2.1 j).trans (Int.ofNat_le.2 hLe), hCubic2.fix_advice.2.2⟩,
    Matrix.one_mul (castMap2 γ * α) ▸ w.comp (compatible_one_of_mem x1) fun a v => ⟨a, v, rfl⟩⟩
theorem eq_zero_of_zsmul_eq_zero (pa : geomProduct S) (hCombined3 : IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (m0 : FrobeniusNorm) (k : K) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (productCompatibility_holds : ProductCompatibility3) (pc : hasSizeBound) {𝒰 𝒰'} (cr : hasBoundedRepresentationData D')
    (f : 𝒰.Finite) (f' : 𝒰'.Finite) (s : ∀ W ∈ 𝒰, boundedSubspaceWithPrime D' W) (s' : ∀ W ∈ 𝒰', boundedSubspaceWithPrime D'' W) : ∃ c : ℕ, ∀ U y (α : SymplecticGrowth D D')
      (α' : SymplecticGrowth D D'') B e e' (ψ : weights5 D''.n D'.n ℂ), 2 ≤ B → D.TorsionMatrixCompatibility U y → HasGoodImage S U y 𝒰 α B → HasGoodImage S U y 𝒰' α' B →
      RestIndex D'.L (degreeBlock (toFamily2 D' (U.map α.mulVecLin))) e → RestIndex D''.L (degreeBlock (toFamily2 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ degreeBlock U, ψ *ᵥ hMem8 α *ᵥ a = (e' * hMem8 α') *ᵥ a) → hScaled3 (B ^ c) ψ := by
  obtain ⟨c, pa⟩ := exists_uniform_bound_of_finite (f.prod f') fun p u => pa D' p.1 D'' p.2 (s _ u.1) cr (s' _ u.2)
  refine ⟨4 * c, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, hA4, hA5⟩
    ⟨i', W', w', x', m', k₂, _, b1, b2, first_index_card_le_two_pow_T, hNormPowBound2, hContainsA⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa (W, W') ⟨w, w'⟩
  obtain ⟨β, d1, d2⟩ := hA5.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have hComp := d2.comp hContainsA (forall_mem_map_of_forall fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := b1.2.1
  obtain ⟨N, ⟨n1, j, neg_one_zpow_mul_self3⟩, hBound⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (supported_on_mono a1 le_sup_left inferInstance)
    (integralSize_mono2 a2 le_sup_left le_rfl) (supported_on_mono b1 le_sup_right inferInstance) (integralSize_mono2 b2 le_sup_right le_rfl) hA4 hNormPowBound2.map9.1 hNormPowBound2.map9.2
    ⟨⟨localRelation_iff_minimalProjector.2 h, localRelation_iff_minimalProjector.2 h'⟩, ⟨le_antisymm (forall_mem_map_of_forall (forall_mem_map_of_forall fun a u => ⟨a, u, (d3 a u).symm⟩)) (forall_mem_map_of_forall fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨forall_mem_map_of_forall (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (hComp.2 a u).1⟩⟩, p1, fun a u => (mulVec_eq_on_span_of_eq_on_rat (B := e' * hMem8 (α' * β))
          (forall_mem_map_of_forall fun a u => by rw [← mulVec_mulVec, complexMatrix_mulVec_ratToComplex, d3 a u, mulVecLin_apply, ← complexMatrix_mulVec_ratToComplex, ← complexMatrix_mulVec_ratToComplex, p2 _ (mem_degreeBlock2 u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => compatible_of_galois_values hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag productCompatibility_holds pc ⟨hA4.map9.1.1, hComp⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 first_index_card_le_two_pow_T)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast hBound).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using neg_one_zpow_mul_self3 i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
theorem dichotomy2 (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (sp : BoundedSymplecticDiagonalization) {α : SymplecticGrowth D D'} (h : D.Hom D' α) (m : IsMinimalFlat2 D y U) :
    (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∨ ∀ a ∈ U, α *ᵥ a = 0 :=
  (Top.KernelBound.eq_bot_or_eq_of_minimal overflow_le_bucket_capacity energyBounds minLie sp m (V := U ⊓ LinearMap.ker α.mulVecLin) inf_le_left fun a u b v => ⟨m.1.1.1.2.1 a u b v.1,
    (((compatible_of_hom h m.1.1.1.1).2 a u).1 b v.1).trans ((congrArg _ v.2).trans (mulVec_zero _))⟩).imp (fun e _ u v => e.le ⟨u, v⟩)
      fun e _ u => (e.ge u).2
theorem copyIndex (X : Ext S) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (sp : BoundedSymplecticDiagonalization) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (D : Datum2) : ∃ (ι : Type) (_ : Fintype ι)
    (E : ι → Datum2) (α : ∀ j, SymplecticGrowth D (E j)) (β : ∀ j, SymplecticGrowth (E j) D), (∀ j, D.Hom (E j) (α j) ∧ hasBoundedRepresentationData (E j) ∧ ∃ U₀, boundedSubspaceWithPrime (E j) U₀ ∧
      ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, IsMinimalFlat D U y → IsMinimalFlat2 D y U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a := by
  classical
  obtain ⟨m, F, π, d1, d2⟩ := X.selectionMatrix.2.2.2 D
  let p := fun j => ∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation (F j).L (F j).y₀ g m)
  choose E ι _ e1 e2 e3 using fun j : {j // ¬ p j} => X.selectionMatrix.1 (F j) ⟨(d1 j).2.1, (d1 j).1.2⟩ j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := ((LinearMap.pi fun j => (ι j * π j).mulVecLin).comp (V ⊓ ⨅ j : {j // p j},
    LinearMap.ker (π j).mulVecLin).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u => Subtype.ext
      (v1.disjoint.le_bot ⟨a.2.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 a.2.2 ⟨j, c⟩) fun c =>
        (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
          ((finrank_fin_fun ℚ).trans (e3 ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a.1 (ι ⟨j, c⟩) (π j)).trans (congrFun u ⟨j, c⟩)))⟩))
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => LinearMap.toMatrix' (((Submodule.subtype _).comp g).comp
    (LinearMap.single ℚ (fun j => Vec2 (E j).n ℚ) j)), fun j => ⟨hom_comp3 (d1 j).2.2.1 ⟨(e3 j).2.2.1, (e3 j).2.2.2.1⟩, e2 j, _, e1 j,
      fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex hMem a u => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply _ (LinearMap.single ℚ _ _), LinearMap.single_apply, ← map_sum]
  rw [Finset.univ_sum_single fun j => (ι j * π j) *ᵥ a]
  refine congrArg Subtype.val (LinearMap.congr_fun hg ⟨a, (v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j =>
    (dichotomy2 overflow_le_bucket_capacity energyBounds minLie sp (d1 j).2.2.1 hMem).resolve_left (fun i => ?_) a u⟩)
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := compatible_of_hom (U := U) (d1 j).2.2.1 ex.1.1.1
  exact (diagonalIntertwinerBounds_iff.1 ex).2.2 U le_rfl hMem.1.2 ex.1 (w.sum_inclusion_projection (U' := ⊤) i (fun _ _ => trivial) (boundedWeightRep_top_of_hermitian on c w.1))

end PureShimura2.GeometricPointStabilizers.R
