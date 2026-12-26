/- Reading edition
Restates the integrality preservation, congruence level data, coprime similitude and étale
reduction steps with explicit bounds from a rescaled growth function, assembling them from
quantitative hypotheses.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.P.PrimePowerLevelAndCongruenceData
import P.PureShimura.U.UniformResiduesAndUnitValuedSections
import P.PureShimura.M.MainTheoremAssemblyHelpers
import P.PureShimura.L.LevelSubgroupEtaleAssemblyProof
import P.PureShimura.C.CongruenceLevelHelperLemmas
import P.PureShimura.I.IntegralNormValuationBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Lattice3.GoodParams
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted queryKey ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet IsAdaptedSelfCentralizingSubspace inSomeLocalChart)
open LinearGroup (congr_refl2 sameValueAt_of_dvd)
open LatticeModel.K (absoluteHeight_iff admissible_mul_inv admissible_inv_mul admissible_inv isogeny_trans admissible_one2 mem_principalCongruence_iff roundedWeight_le_scaled)
variable {D : Datum2} {d M N p j r : ℕ} {α β : SquareMatrix D.n ℚ} {γ : IntGL D.n} {v : Place2 p}
  {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {C : D.ThetaFamilyData} {g η : T.G} {A : Subgroup T.G}
theorem bounded_integral_preservation_quantitative {ℱ : ℕ → ℕ} (hRelation32 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (progression2 : PureShimuraBounds2.M.BoundedWeightEigenbasis ℱ) {c : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {R} (z₀ : PureShimuraBounds2.M.AdmissibleData3 D c 𝔱 R) :
    PureShimuraBounds2.M.setB (ℱ (ℱ R)) fun _ v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 δ → PreservesIntegralCutOut v.V δ ∧ PreservesIntegralCutOut v.V δ⁻¹ := by
  obtain ⟨e, hProg, he⟩ := progression2 D c 𝔱 R z₀
  have al := fun i j => PureShimuraBounds2.M.is_algebraic_of_bounded (hProg i j)
  have b := z₀.2.1
  have := hRelation32.selectCoordinateBlock z₀.1.1
  let E : SquareMatrix D.n AlgNumbers := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap AlgNumbers ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap AlgNumbers ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap AlgNumbers ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • permutationTags c ∈ degreeBlock 𝔱 := Submodule.smul_mem _ _
    (L.mem_rationalSpan_iff_forall_functional.2 fun φ => L.mem_real_span_iff_rho_add_central.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (PureShimuraBounds2.M.large_primes_forall_index fun q : _ × _ => PureShimuraBounds2.M.large_primes_mem_valuation (hProg q.1 q.2))
    (PureShimuraBounds2.M.large_primes_forall_index fun q : _ × _ => PureShimuraBounds2.M.large_primes_mem_valuation (c := (E⁻¹ q.1 q.2).1) (hRelation32.bounded_inverse_entries (E := of e) hProg F
      ((Fintype.card_fin _).trans_le (z₀.1.2.1.1.trans (hRelation32.le_apply_self R))) (by omega) q.1 q.2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (ratCastComplexMatrix δ) (preservesLie_complexify hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (ratCastComplexMatrix δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (cast_mulVec δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : SquareMatrix D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, ratCastComplexMatrix β *ᵥ e k = l • e k) → PreservesIntegralCutOut V β := fun β h x hxMem hxRel i => by
    obtain ⟨a, haMem, rfl⟩ : ∃ a : Vec2 D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap AlgNumbers ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (hxMem t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • permutationTags c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.ad_smul, smul_mulVec]; exact (congrArg _ (hxRel c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (haMem k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, inv_mulVec (admissible_inv_mul hk)]
theorem congruence_level_data_quantitative {ℱ : ℕ → ℕ} {S : Scheme2} (hRelation32 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (baseSquaring : BaseCaseAndSquaring) (progression2 : PureShimuraBounds2.M.BoundedWeightEigenbasis ℱ) : PureShimuraBounds2.M.CongruenceSubgroupLevelData (PureShimuraBounds2.hxPolar ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, hCubeMul, is, _, _⟩ := z₀.to_combined_input
  have := hRelation32.selectCoordinateBlock z₀.sd.1
  refine ⟨fun r N U => ?_, PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_valid_act hRelation32 R D.n M0) fun p V hp _ al lt N j c => ⟨realization o (adaptedCongruenceSubgroup ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    adapted_subgroup_good_of_coprime is M0 hp c, ?_, fun d η A' cd h l g a => conj_mem_adapted_of_coprime hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (bounded_integral_preservation_quantitative hRelation32 progression2 b) (PureShimuraBounds2.M.large_primes_coprime M0)) fun p V hp _ ⟨hSpec1, hSpec2⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := inducedMap o (PrimePowerDegreeLevelOne D r N) primePowerLevel_one (fun _ _ => primePowerLevel_mul) fun _ => primePowerLevel_inv
    refine (inducedMap o (PreservesSubspaceFixingCenter r N U) ⟨primePowerLevel_one, by simp, by simp⟩ (fun α β h k => ⟨primePowerLevel_mul h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨primePowerLevel_inv h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((inv_mulVec_mulVec_of_height k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (inv_mulVec_mulVec_of_height k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, inv_mulVec_mulVec_of_height k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (inv_mulVec_mulVec_of_height h.1.1.choose_spec x)
  · rintro rfl hRank hPDvdCard
    have l := adapted_subgroup_good_of_coprime (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (realization o (adaptedCongruenceSubgroup ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, hOrder⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (realization o (adaptedCongruenceSubgroup ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p hPDvdCard
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (indicatorWeight is).1 g.2
    obtain ⟨e, e1, e2⟩ := ord2 hp (bounded_mul6 al hRank) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ congr_refl2)
    exact e1 (hOrder ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      level_bound (mem_principalCongruenceSubgroup_of_congr (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = realization o (adaptedCongruenceSubgroup ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have hLift := adapted_subgroup_good_of_coprime (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (indicatorWeight is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := baseSquaring D d _ (affineLineGrading ⟨V, lt⟩ D (M * N) j) hd (fun _ a => roundedWeight_le_scaled (hCubeMul.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, monoidHom_map_inv_eq_inv, e, ← mulVec_mulVec, ← mulVec_mulVec, congruence_fixes_cutOut_vector C (roundedWeight_le_scaled hCubeMul hγ)
      (cutOut_ratCast_iff.1 (cast_mulVec _ a ▸ cutOut_mulVec_of_height (admissible_inv hk) (cutOut_ratCast_iff.2 k))), mulVec_mulVec, admissible_mul_inv hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := sector_and_auxiliary_inputs hLift.1 hLift.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, pr_smul_eq_action w]⟩
  replace w : intCastRatMatrix γ.1 = (o.mat δ)⁻¹ * intCastRatMatrix κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = intCastRatMatrix κ.1 from w, ← monoidHom_map_inv_eq_inv, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨mem_principalCongruenceSubgroup_of_congr hγ fun a b => ?_, (show queryKey γ.1 = _ from w) ▸
    isAdapted_conj hp.ne_zero hk (hSpec1 lt _ ty).1 (hSpec1 lt _ ty).2 (height_one_of_mem_congruence hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := exists_int_scaled_of_height hk
  obtain ⟨Z', z'⟩ := exists_int_scaled_of_height (admissible_inv hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := LatticeModel.K.intMatrixToRat_injective (show intCastRatMatrix _ = intCastRatMatrix _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      admissible_inv_mul hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((hSpec2.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (congr_one_of_mem_congruence hκ.1 t s).mul_left _).mul_right _
theorem coprime_similitude_spec_quantitative {ℱ : ℕ → ℕ} {S : Scheme2} (hRelation32 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (ta : isBoundedMeasurable2.KummerInertiaRootGeneration) (h2 : isBoundedMeasurable2.LevelTransport) (etale_integrality_holds : integral_expansion_and_rigid_ring_maps) (model_chart_reduction_bridge_holds : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (size2 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) : PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec (PureShimuraBounds2.hxPolar ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, hCubeMul, is, _, _⟩ := z₀.to_combined_input
  have := hRelation32.selectCoordinateBlock z₀.sd.1
  refine PureShimuraBounds2.M.large_primes_mono_imp (PureShimuraBounds2.M.large_primes_and_max (model_chart_reduction_bridge_holds D C M T o m R z₀).2 (size2 D C M T o m R z₀).2.1) fun p V _ _ ⟨monoElt, size2⟩ lt level d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := monoElt lt
  obtain ⟨k, hk⟩ : ∃ k, IsBoundedIsogeny D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := inducedMap o (fun α => ∃ k, IsBoundedIsogeny D D (d ^ k) α) ⟨0, admissible_one2 (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ isogeny_trans u w⟩) fun _ => .imp fun _ => admissible_inv
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have hCdPow := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, hA0Spec⟩ := size2 lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, finiteIndex, -⟩ := size2 lt _ 0 (hCdPow.pow_left 2)
  have intervalProjection2 := al.elim (fun a => ta T m V p G A l (finiteIndex rfl (pow_mem6 (pow_mem6 a k) 2))) fun a => a _ A (hCdPow.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (hA0Spec _ η' A hCdPow hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (hA0Spec _ η'⁻¹ A hCdPow (monoidHom_map_inv_eq_inv o.mat η' ▸ admissible_inv hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 intervalProjection2 intervalProjection2 c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ level _ _ _ hk a, fun a => ?_⟩
    have := level _ _ _ (admissible_inv hk) a
    rwa [← monoidHom_map_inv_eq_inv, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (etale_integrality_holds T m V p G A l.1 l.2.1 intervalProjection2).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, mem_integral_iff
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => z_mem_invariants m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← rho_mul_apply, show a * η' = η' * (η'⁻¹ * a * η') by group, rho_mul_apply, z_mem_invariants m i _ (c₂ a u)]
end PureShimura2.Lattice3.GoodParams
namespace PureShimura2.Lattice3.Reduction25
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.ModPFrobenius
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open normProduct (Place2 IsBoundedIsogeny Eqv isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt coprimeLevelSet inSomeLocalChart LocalAlgebraicChart Control UniformResiduesBelowDepth ResidueProductClosure commonUnitTranslate)
variable {D : Datum2} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : Place2 p} {y : Vec2 D.n ℝ}
  {f f' : T.R}
theorem prime_power_similitude_quantitative {ℱ : ℕ → ℕ} {S : Scheme2} (hRelation32 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (coprime_similitude_spec_holds : PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec ℱ S) (al : PureShimuraBounds2.M.GoodReductionAndHeckeBounds ℱ S) {M R r} (z₀ : PureShimuraBounds2.M.Z S R o C M m) (hr : r.Prime) (l : r ≤ R) :
    PureShimuraBounds2.M.ExpansionTermIndex (ℱ R) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, IsBoundedIsogeny D D (r ^ j) (o.mat η)) → PrimeFieldClosure2 m v.V Δ := by
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.valData_to_split_alias (coprime_similitude_spec_holds _ _ _ _ o m R z₀)) (PureShimuraBounds2.M.splitData_pow_valid_act hRelation32 R D.n hr.pos z₀.sd.2.1.1 l z₀.sd.1)) (PureShimuraBounds2.M.valData_to_split_alias (PureShimuraBounds2.M.valData_preserves_relation al z₀.eq z₀.sd)))
    fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem assembled_spec_quantitative {ℱ : ℕ → ℕ} {S : Scheme2} (hRelation32 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (lv : F.CanonicalHeights2) (etale_integrality_holds : integral_expansion_and_rigid_ring_maps) (integral_subring_characterization_holds : integral_closure_graded_description) (nilpotent_family_criterion_of_inputs : nilpotent_family_prime_criterion) (progression2 : BoundedWeightEigenbasis) (al : PureShimuraBounds2.M.GoodReductionAndHeckeBounds ℱ S) (hDim10 : PureShimuraBounds2.M.ExistsThetaCoordModel ℱ S) (model_chart_reduction_bridge_holds : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S)
    (congruence_level_data_holds : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) (coprime_similitude_spec_holds : PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec ℱ S) (reduction_of_canonical_inputs : PureShimuraBounds2.M.AllSubspacesVanishingSpec ℱ S) (hOrbit7 : PureShimuraBounds2.M.GeneralPrimePowerOrbit ℱ S) (levelSubgroupEtaleReduction_holds : PureShimuraBounds2.M.LevelSubgroupEtaleReduction ℱ S) : PureShimuraBounds2.M.ResidueClosureAndUnitTranslation (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D c 𝔱 R hData17 n n0 _
  have := hRelation32.selectCoordinateBlock hData17.1.1
  have exists_model_with_given_periods := hData17.2.1
  have M0 : 0 < 3 * n := by omega
  have hCubeMul := dvd_mul_right 3 n
  obtain ⟨T, o, m, z₀⟩ := hDim10.slotDegree (R := (ℱ R)) rfl (PureShimuraBounds2.M.isBoundedDatum_mono2 hData17.1) ⟨M0, hCubeMul, hRelation32.mul R⟩
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (model_chart_reduction_bridge_holds _ _ _ _ o m _ z₀).1 _ (progression2 D c 𝔱 exists_model_with_given_periods).1 (PureShimuraBounds2.M.coords_bounded_mono hData17.2.2.1)
  have hXs := xs.embed2
  obtain ⟨I, -⟩ := m.theta_tangent_eq_zero_of_proportional x
  refine PureShimuraBounds2.M.splitData_mono_imp_gt (PureShimuraBounds2.M.splitData_and (reduction_of_canonical_inputs D _ 𝔱 _ T o m _ hData17.up z₀) (hOrbit7 D _ 𝔱 _ T o m _ hData17.up z₀)) fun r _ hr _ ⟨ignoreExtra, den⟩ => ?_
  have := hRelation32.selectCoordinateBlock (show 65536 ≤ r by omega)
  choose W _ _ _ ignoreExtra using fun U : {U | isAdaptedTripleBlock (o.pr x) 𝔱 U} => ignoreExtra U U.2 x rfl xs.up I
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_forall ignoreExtra) (PureShimuraBounds2.M.splitData_and den (prime_power_similitude_quantitative hRelation32 coprime_similitude_spec_holds al z₀.up hr le_rfl))) (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.valData_to_split_alias (model_chart_reduction_bridge_holds _ _ _ _ o m _ z₀).2)
    (PureShimuraBounds2.M.valData_to_split_alias (congruence_level_data_holds _ _ _ _ o m _ z₀).2.1)) (PureShimuraBounds2.M.splitData_and (levelSubgroupEtaleReduction_holds D _ 𝔱 _ T o m _ hData17.up z₀) (PureShimuraBounds2.M.splitData_of_large_primes xs.point2))))
    fun p v hp ⟨⟨ignoreExtra, den, K⟩, ⟨⟨G, monoElt, op, _, op'⟩, size2⟩, intervalProjection2, projectiveNumerator⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (congruence_level_data_holds _ _ _ _ o m _ z₀).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl projectiveNumerator
  have top : ∀ η ∈ Δ, PreservesSubspaceFixingCenter r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun z => by rw [L.ad_mul_vec_antisymm, L.mem_centralizer_iff2.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : SquareMatrix D.n ℚ → Prop}, (∃ α, PreservesSubspaceFixingCenter r (3 * n) U α ∧ Q α) → ∃ j α, IsBoundedIsogeny D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.mem_centralizer_iff2.2 fun x k => by rw [L.ad_mul_vec_antisymm, h x k, neg_zero]), e⟩
  have two : ∀ U, isAdaptedTripleBlock (o.pr x) 𝔱 U → ∀ A, logT m A → m.EtaleIdentityChart v.V A → ∀ O O', ValuationSeparates v o m A O → ValuationSeparates v o m A O' → (∃ y ∈ D.subspaceSlice U (o.pr x), y ∈ O) →
      (∃ y ∈ D.subspaceSlice U (o.pr x), y ∈ O') → ∃ α, PreservesSubspaceFixingCenter r (3 * n) U α ∧ translateWitt α (o.pr x) ∈ O ∧ translateWitt α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (congruence_level_data_holds _ _ _ _ o m _ z₀).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := exists_finite_valuation_conditions monoElt K projectiveNumerator hXs h a ((ignoreExtra ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := exists_finite_valuation_conditions monoElt K projectiveNumerator hXs h' a' ((ignoreExtra ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := exists_unit_evals_of_not_vanishes K projectiveNumerator b b' d d' fun t => by
      have i := (etale_integrality_holds T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (ignoreExtra ⟨U, rk⟩).2 Δ j j' g f (energy_bound bot_le b) f' (energy_bound bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (ignoreExtra ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := exists_finite_valuation_conditions monoElt K₀ projectiveNumerator hXs (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := exists_finite_valuation_conditions monoElt K₀ projectiveNumerator hXs (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := exists_unit_evals_of_not_vanishes K₀ projectiveNumerator b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.CoordinateFamily v.V z → ⟨f, (integral_subring_characterization_holds T m _ p G).1.le b⟩ ∈ m.toFamily2 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (nilpotent_family_criterion_of_inputs T m _ p G).1 f (energy_bound bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, hPrime⟩ := G.2
      exact (hPrime.paired_common_condition_proof.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, uniformResidues_mul_of_homogeneous d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := size2 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, ValuationSeparates v o m m.Γ O → ValuationSeparates v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (energy_bound l.2.1)
    exact (two U rk A l (intervalProjection2 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, uniformResidues_mul_of_homogeneous d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := size2 M 0 cp
  have E := intervalProjection2 M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := exists_finite_valuation_conditions monoElt K₀ projectiveNumerator hXs (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := exists_unit_evals_of_not_vanishes K₀ projectiveNumerator b b c c fun t => by
      have b := energy_bound bot_le (mul_mem b b)
      have := (nilpotent_family_criterion_of_inputs T m _ p G).1 _ b (((nilpotent_family_criterion_of_inputs T m _ p G).2 Δ x K₀ (grading_degree_le_of_relation lv is g) projectiveNumerator den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩
end PureShimura2.Lattice3.Reduction25
namespace PureShimura2.keyEstimate.Assembly3
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 PureShimura2.Lattice3.Reduction25
open normProduct (Place2 IsBoundedIsogeny DiagonalTorsion coprimeLevelSet inSomeLocalChart)
variable {D : Datum2} {p M N : ℕ} {v : Place2 p} {V : ValuationSubring ℂ} {T : AuxiliaryBounds} {m : T.termModel} {𝔱 : RationalSubspace D.n}
theorem reduction_statement_quantitative {ℱ : ℕ → ℕ} {S : Scheme2} (hRelation32 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (ta : torus_fixed_point_tangent_eigenvalues) (div : valuationTransfer) (den : ThetaHeightBoundOfGeneratingSet) (pairModel_property : Lattice3.isBoundedMeasurable2.KummerInertiaRootGeneration) (slotLabels : PureShimuraBounds2.M.BasepointFrobeniusLiftOnRatios ℱ S) (nb : PureShimuraBounds2.M.RepSubgroupConjAndIndex ℱ) (tor : PureShimuraBounds2.M.ConditionalRationalTorsionBound ℱ)
    (gp : PureShimuraBounds2.M.QuadraticFieldExtensionBound ℱ S) (coprime_similitude_spec_holds : PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec ℱ S) (model_chart_reduction_bridge_holds : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) : PureShimuraBounds2.M.DynamicalSetting2 (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D 𝔱 ρ C M T o m R hRParam z₀
  obtain ⟨M0, hCubeMul, is, _, _⟩ := z₀.to_combined_input
  have := hRelation32.selectCoordinateBlock z₀.sd.1
  have on := hRParam.1
  obtain ⟨d, x, _, d0, projectiveNumerator, xs, h⟩ := slotLabels D 𝔱 ρ C M T o m R hRParam z₀
  have r' := xs.embed2
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 hCubeMul is x projectiveNumerator
  refine PureShimuraBounds2.M.splitData_mono_imp_gt (gp D 𝔱 ρ C M T o m R hRParam z₀) fun r _ hr _ gp => ?_
  have := hRelation32.selectCoordinateBlock (show 65536 ≤ r by omega)
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_hypothesis (ℱ R))
    (tor D _ 𝔱 (M * d) (ℱ (ℱ R)) (hRParam.exists_model_with_given_periods z₀.sd).up (Nat.mul_pos M0 d0) (hRelation32.mul _))) (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_pow_valid_act hRelation32 r D.n hr.pos) (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_of_large_primes h)
      (PureShimuraBounds2.M.splitData_of_large_primes (nb D 𝔱 ρ M R z₀.sd hRParam z₀.affineLineGrading))) (PureShimuraBounds2.M.valData_to_split_alias gp)) (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.valData_to_split_alias (coprime_similitude_spec_holds D C M T o m R z₀)) (PureShimuraBounds2.M.valData_to_split_alias (model_chart_reduction_bridge_holds D C M T o m R z₀).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, hGroupBound, -, monoElt, -⟩ Δ y inducedMap hDenominator hNewPoint
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (gateVar_of_integral_eigenbasis ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := exists_levelFunction G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have finiteIndex : ∀ j, finiteIndex m m (δ j)⁻¹ ≤ p + 1 := fun j => (IsRelated2.group_compatibility_of_lifts hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (absoluteHeight_self D) (mul_one _)
      (Commute.one_left _) (diagonalTorsion_of_dvd (by simp) (h' j)))
  have cr : ∀ j, CoordStepRel m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, routing_lower_bound, hLocalBound, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := exists_ev_ne_zero m (δ j • x)
    have q := ev_smul_coord (m := m) t (δ j • x) i
    have q' := ev_smul_coord (m := m) (s j) (δ j • x) i
    rw [hLocalBound] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, finiteIndex j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation routing_lower_bound⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← ev_rho]
    exact div_mem (r' _) (embed2 r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ inducedMap fun j => ⟨diagonalTorsion_of_dvd (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have hDenEstimate := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((inducedMap η).1 (le a)).1
    refine hGroupBound (fun _ α c k ⟨_, i⟩ => ?_) _ (coprime_of_mem hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : normProduct.translateWitt α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (monoElt x').2 (hCompact2 cp x')) g finiteIndex fun j => ⟨(l j).1, pairModel_property T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (projectiveNumerator.trans hDenominator.symm)
  refine fun a va => hDenEstimate a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, valuation_eq_one_of_wittFamily_smul pt hNewPoint])
  rwa [T.stabilizer_proj_eq_of_cond_indep, mul_smul, inv_smul_smul] at this
end PureShimura2.keyEstimate.Assembly3
namespace PureShimura2.Lattice3
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart LocalAlgebraicChart SubFamily Control UniformResiduesBelowDepth IsFixedByInertia ShiftChainCondition SubFamilyIsogenyCompatible ResidueProductClosure commonUnitTranslate ReductionSplitData)
theorem level_subgroup_etale_reduction_quantitative {ℱ : ℕ → ℕ} {S : Scheme2} (hRelation32 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hGround7 : GoodPointStatement) (hRA : hasFamilySizeWithAdvice) (eigenbasis : BoundedWeightEigenbasis) (hT1Mem : DiagonalTorsionMultiplicative) (hTorsionBound : PureShimuraBounds2.M.ConditionalRationalTorsionBound ℱ) (hTransfer10 : PureShimuraBounds2.M.LocalFrobLiftFromOrbit ℱ S) (hBridge4 : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S)
    (hIndepBound : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ) (hLevel22 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) (hSourceIndex : PureShimuraBounds2.M.FrobeniusInertiaAndGaloisCongruence ℱ S) (hSplitInput : PureShimuraBounds2.M.GeneralPrimePowerOrbit ℱ S) : PureShimuraBounds2.M.LevelSubgroupEtaleReduction (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D c 𝔱 M T o m R hData17 z₀
  have := hRelation32.selectCoordinateBlock hData17.1.1
  have hAdmissible := hData17.2.1
  obtain ⟨r, -, hr, -, l, hLBound⟩ := hIndepBound.ex (hSplitInput D c 𝔱 M T o m R hData17 z₀) (ℱ R)
  have := hRelation32.mono l
  have hTransferred := hTransfer10 D _ M T o m (ℱ (ℱ (ℱ R))) z₀.up c 𝔱 r hData17.up (hSourceIndex D _ c 𝔱 R rfl hData17).up hr (by omega) hLBound.up
  obtain ⟨x, hxc, xs⟩ := (hBridge4 D _ M T o m R z₀).1 c (eigenbasis D c 𝔱 hAdmissible).1 hData17.2.2.1
  have hxQ := xs.embed2
  have hPart := (hT1Mem D c 𝔱 hAdmissible).1
  have hL := hLevel22 D _ M T o m R z₀
  refine PureShimuraBounds2.M.splitData_mono_imp (PureShimuraBounds2.M.splitData_and (PureShimuraBounds2.M.splitData_and hTransferred (hTorsionBound D c 𝔱 3 R hData17 three_pos (by omega))) (PureShimuraBounds2.M.valData_to_split
    (PureShimuraBounds2.M.valData_and (hBridge4 D _ M T o m R z₀).2 (PureShimuraBounds2.M.valData_and hL.2.1 (PureShimuraBounds2.M.valData_and (hL.2.2 c 𝔱 hData17) (PureShimuraBounds2.M.valData_of_large_primes xs.point2)))))) ?_
  rintro p v - ⟨⟨hb, ht⟩, hgd, hLogTwo3, hSmall, hEisen⟩ N j A hN hA
  obtain ⟨δ', hDeltaSpec⟩ := ht _ hPart
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := hDeltaSpec.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (hGround7 T m v.V p hgd.1 x).1 hEisen
  obtain ⟨s, Φ, hSpec58, -⟩ := hb δ x I τ hDeltaSpec hxc hxQ hτ
  obtain ⟨A', hA', hAIndex, -⟩ := hLogTwo3 N j hN
  have hAEq : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst hAEq
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A hSpec58 hAIndex (hSmall N j A δ hN hA hDeltaSpec)
end PureShimura2.Lattice3
namespace PureShimura2.Lattice3
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv DiagonalTorsion IsAdaptedSelfCentralizingSubspace queryKey translateWitt inSomeLocalChart)
theorem combined_reduction_quantitative {ℱ : ℕ → ℕ} {S : Scheme2} (hRelation32 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (hGround7 : GoodPointStatement) (hAdvice : EtaleChartUpwardClosed) (al : PureShimuraBounds2.M.GoodReductionAndHeckeBounds ℱ S) (hTransfer10 : PureShimuraBounds2.M.LocalFrobLiftFromOrbit ℱ S) (hBridge4 : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (hIndepBound : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound ℱ)
    (hLevel22 : PureShimuraBounds2.M.CongruenceSubgroupLevelData ℱ S) (hSourceIndex : PureShimuraBounds2.M.FrobeniusInertiaAndGaloisCongruence ℱ S) (hKInput : PureShimuraBounds2.M.CoprimeSimilitudeZpowersSpec ℱ S) (hSplitInput : PureShimuraBounds2.M.GeneralPrimePowerOrbit ℱ S) (hExtraInput : PureShimuraBounds2.M.LevelSubgroupEtaleReduction ℱ S) (hFiltration7 : PureShimuraBounds2.M.NestedSplitFrobSimilitude ℱ S) : PureShimuraBounds2.M.ExistsSplitFrobModelLift (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D 𝔱 T o m x R hData17 z₀ xs m₀ hm₀ hM0Spec
  have := hRelation32.selectCoordinateBlock hData17.1.1
  have hxQ := xs.embed2
  have hBound := hFiltration7 D _ 𝔱 R hData17 m₀ hm₀ hM0Spec
  obtain ⟨r, -, hr, _, l, hLFirst, hLSecond⟩ := hIndepBound.ex (PureShimuraBounds2.M.splitData_and hBound.2 (hSplitInput D _ 𝔱 3 T o m R hData17 z₀)) (ℱ R)
  have := hRelation32.mono l
  have := hRelation32.mul R (a := 3) (c := m₀)
  have hTransferred := hTransfer10 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r hData17.up (hSourceIndex D _ _ 𝔱 R rfl hData17).up hr (by omega) hLSecond.up
  have hL := hLevel22 D _ 3 T o m R z₀
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hR := PureShimuraBounds2.M.splitData_mono (b := PureShimuraBounds2.hxPolar ℱ R) (PureShimuraBounds2.M.splitData_and hLFirst (PureShimuraBounds2.M.splitData_and hTransferred (PureShimuraBounds2.M.splitData_and (hExtraInput D _ 𝔱 3 T o m R hData17 z₀) hLSecond)))
  refine ⟨r, by omega, hr, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_and hR (PureShimuraBounds2.M.valData_and hBound.1 (PureShimuraBounds2.M.valData_and (hBridge4 D _ 3 T o m R z₀).2
    (PureShimuraBounds2.M.valData_and hL.2.1 (PureShimuraBounds2.M.valData_and (hKInput D _ 3 T o m R z₀) (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_preserves_relation al rfl hData17.1) (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_of_large_primes xs.point2) (PureShimuraBounds2.M.valData_gt r)))))))) ?_⟩
  rintro p v hp ⟨hPrime2, hunr, ⟨hgd, hGdSpec, -⟩, hLogTwo3, hkp, hKpArg, hEisen, hpr⟩
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := hPrime2 h1
  have hPr : IsPrimrecBoundedIndex v (o.pr x) 𝔱 δ' := diagonalTorsion_three_of_mul hS2.bounded_equiv_of_indep_specialization
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := hPr.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (hGround7 T m v.V p hgd x).1 hEisen
  obtain ⟨s, Φ, hSpec58, -⟩ := hb δ x I τ hPr rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, hSpec58⟩, ?_⟩⟩
  · intro M' A hM' hMA hFinal
    obtain ⟨A', hA', hAIndex, -⟩ := hLogTwo3 M' 0 hM'
    refine hAdvice T m v.V p hgd A A' hAIndex (he M' 0 A' hM' hA') (fun g hg => ?_) hMA
    obtain ⟨γ, hγ, hGamma⟩ := (hA' g).1 hg
    exact hFinal g γ (principalCongruence_mul_le 3 M' hγ.1) hGamma
  · intro d g hd hgMem
    exact (hkp hKpArg d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g hgMem g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := hKpArg d _ _ hdk ((hGdSpec y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (hGdSpec (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl hEisen⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 hpr.ne), ?_, eqv_pow_succ_of_eqv hq⟩
    rw [pow_succ]
    exact projHeight_mul_degree hj hr.pos
end PureShimura2.Lattice3
namespace PureShimura2.Lattice3.AuxiliaryGaloisFields
open PureShimura2.AsympMonotone.T
theorem exists_log_bound_for_kernel_tower {ℱ : ℕ → ℕ} {S : Scheme2} (hRelation32 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (isFormula_set_eq : PureShimuraBounds2.M.BoundedSpecialPointAndAdmissibleData ℱ) (nm : PureShimuraBounds2.M.BoundedDomainPlaneNorm ℱ S) (hModular4 : PureShimuraBounds2.M.SplitPrimeAllLevelHeckeSpec ℱ S) : PureShimuraBounds2.M.EffectiveConductorInertiaBound (PureShimuraBounds2.hxPolar ℱ) S := by
  classical
  intro D R s₀ hS0
  have := hRelation32.selectCoordinateBlock s₀.1
  obtain ⟨𝔱, b⟩ := (isFormula_set_eq D R s₀).2 hS0
  have h := fun p (hp : Nat.Prime p) n => (hModular4 D _ 𝔱 _ b).1 p hp (not_le.1 (mt hp.dvd_factorial.2 n))
  have hFactPos := Nat.factorial_pos (ℱ (ℱ R))
  have l1 := hRelation32.branchSelector (ℱ (ℱ R)) le_rfl
  have := hRelation32.mul (ℱ (ℱ (ℱ R))) (a := 3) (c := (ℱ (ℱ (ℱ R))))
  have routing_lower_bound := (nm D _ R rfl s₀ 3 PureShimuraBounds2.M.logT_three2).r
  generalize Nat.factorial (ℱ (ℱ R)) = N₀ at h hFactPos l1
  generalize S.C D = C at h routing_lower_bound ⊢
  refine ⟨N₀ + C.r 3 + 3, by omega, fun y k η hi ⟨hYSpec, s, s0, hs⟩ => ?_⟩
  have := hi.2.1
  let a : Fin (C.r 3) → k := fun i => ⟨s * C.θ 3 y i, (hs i).1⟩
  let F := Finset.univ.filter fun i => C.θ 3 y i ≠ 0
  have hCastProd : ((∏ i ∈ F, a i : k) : ℂ) = ∏ i ∈ F, s * C.θ 3 y i := map_prod k.val a F
  obtain ⟨r, hRPos, hNormSide, hNormIndex⟩ := norm2 k (∏ i ∈ F, a i) (Finset.prod_ne_zero_iff.2 fun i m z =>
    mul_ne_zero s0 (Finset.mem_filter.1 m).2 (congrArg Subtype.val z)) (by rw [hCastProd]; exact IsIntegral.prod _ fun i _ => (hs i).2.1)
    (B := Real.exp η ^ C.r 3) fun σ => by
      rw [hCastProd, map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hs i).2.2 σ).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (Real.one_le_exp hYSpec) (F.card_le_univ.trans (Fintype.card_fin _).le)
  refine ⟨N₀ * r, mul_pos hFactPos hRPos, ?_, fun N q O σ u N' q' nd al lt hQBound _ mk => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 hFactPos.ne') (Nat.cast_ne_zero.2 hRPos.ne')]
    refine (add_le_add (Real.log_le_self N₀.cast_nonneg) ((Real.log_le_log (Nat.cast_pos.2 hRPos) hNormSide).trans_eq ?_)).trans (pow_bound_le_counting_bound _ _ _ hYSpec)
    rw [Real.log_pow, Real.log_pow, Real.log_exp]
  have hBaseModel := (C.base 3 three_pos dvd_rfl).1.model
  have u1 : ∀ i, C.θ 3 y i ≠ 0 → O.valuation (s * C.θ 3 y i) = 1 := fun i z => val_prod O F _ (fun i => (hs i).2.1)
    (by rw [← hCastProd]; exact hNormIndex O (valuation_natCast_eq_one7 O q' lt fun d => nd (d.mul_left _))) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
  obtain ⟨i, z⟩ := Function.ne_iff.1 (hBaseModel.ne y hi.1)
  obtain ⟨T, t, hTranslate⟩ := hBaseModel.ratIndicator y hi.1
  have w : ∀ j, O.valuation (C.θ 3 y j / C.θ 3 y i) = O.valuation (s * C.θ 3 y j) := fun j => by
    rw [← mul_div_mul_left _ _ s0, map_div₀, u1 i z, div_one]
  exact (h q q' (fun d => nd (d.mul_right _)) O lt lt N ⟨N', al⟩ k σ y u hi.2.2.2 (fun x m c => hQBound x m (c.restrictScalars ℚ))
    ⟨i, hi.1, z, fun j => (O.valuation_le_one_iff _).1 ((w j).trans_le ((O.valuation_le_one_iff _).2 (integers_mem_valuationSubring O (hs j).2.1))), T, t,
      fun j m => (w j).trans (u1 j (Finset.prod_ne_zero_iff.1 hTranslate j m))⟩ mk).1
end PureShimura2.Lattice3.AuxiliaryGaloisFields
