/- Reading edition
Shows prime-power-degree level elements form a group, proves conjugation by coprime-degree
similitudes preserves adapted subgroups, and assembles the congruence subgroup level data
and coprime similitude specifications.
-/

import P.PureShimura.A.AdaptedCongruenceSubgroupsAtPrimes

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.GoodParams
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted queryKey ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet IsAdaptedSelfCentralizingSubspace inSomeLocalChart)
open LinearGroup (congr_refl2 sameValueAt_of_dvd)
open LatticeModel.K (absoluteHeight_iff admissible_mul_inv admissible_inv_mul admissible_inv isogeny_trans admissible_one2 mem_principalCongruence_iff roundedWeight_le_scaled)
variable {D : Datum2} {d M N p j r : ℕ} {α β : SquareMatrix D.n ℚ} {γ : IntGL D.n} {v : Place2 p}
  {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {C : D.ThetaFamilyData} {g η : T.G} {A : Subgroup T.G}

theorem exists_int_scaled_of_height (h : IsBoundedIsogeny D D d α) : ∃ A, intCastRatMatrix A = (d : ℚ) • α := (absoluteHeight_iff.1 h).2.2.2.2.1
theorem primePowerLevel_mul (h : PrimePowerDegreeLevelOne D r N α) (h' : PrimePowerDegreeLevelOne D r N β) : PrimePowerDegreeLevelOne D r N (α * β) := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨⟨j', b⟩, k', B, e'⟩ := h'
  obtain ⟨Z, z⟩ := exists_int_scaled_of_height a
  refine ⟨⟨j + j', pow_add r j j' ▸ isogeny_trans a b⟩, k + k' + j, r ^ k • (Z * B) + r ^ (k' + j) • A, ?_⟩
  change _ = (N : ℚ) • intCastRatMatrix _ at e e' ⊢
  rw [map_add, map_nsmul, map_nsmul, map_mul, smul_add, smul_comm (N : ℚ), smul_comm (N : ℚ), ← mul_smul_comm, ← e, ← e', z]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one]
  module
theorem primePowerLevel_inv (h : PrimePowerDegreeLevelOne D r N α) : PrimePowerDegreeLevelOne D r N α⁻¹ := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨Z, z⟩ := exists_int_scaled_of_height (admissible_inv a)
  refine ⟨⟨j, admissible_inv a⟩, k + j, -(Z * A), ?_⟩
  change _ = (N : ℚ) • intCastRatMatrix _ at e ⊢
  rw [map_neg, map_mul, smul_neg, ← mul_smul_comm, ← e, z]
  simp only [Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one, admissible_inv_mul a]
  module
theorem primePowerLevel_one : PrimePowerDegreeLevelOne D r N 1 := ⟨⟨0, admissible_one2 (pow_zero r ▸ one_pos)⟩, 0, 0, by simp⟩
theorem inv_mulVec_mulVec_of_height (h : IsBoundedIsogeny D D d α) (x : Vec2 D.n ℚ) : α⁻¹ *ᵥ α *ᵥ x = x := by rw [mulVec_mulVec, admissible_inv_mul h, one_mulVec]
theorem inducedMap (o : TorsionExponents T D) (P : SquareMatrix D.n ℚ → Prop) (a : P 1) (b : ∀ α β, P α → P β → P (α * β)) (c : ∀ α, P α → P α⁻¹) : ∃ Δ, IsMatrixPreimageSubgroup o P Δ :=
  ⟨⟨⟨⟨{g | P (o.mat g)}, fun h k => (congrArg P (map_mul o.mat _ _)).mpr (b _ _ h k)⟩, (congrArg P (map_one o.mat)).mpr a⟩,
    fun h => (congrArg P (monoidHom_map_inv_eq_inv o.mat _)).mpr (c _ h)⟩, fun _ => Iff.rfl⟩
theorem conj_inv_mem_adapted_of_coprime (p0 : p ≠ 0) (h : IsBoundedIsogeny D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ realization o (adaptedCongruenceSubgroup v D (M * d ^ 2) j)) :
    η⁻¹ * g * η ∈ realization o (adaptedCongruenceSubgroup v D M j) := by
  obtain ⟨δ, u, e⟩ := a
  exact (exists_conjugate_mem_adapted p0 h c u).imp fun γ w => ⟨w.1, by rw [map_mul, map_mul, monoidHom_map_inv_eq_inv, e, w.2]⟩
theorem conj_mem_adapted_of_coprime (p0 : p ≠ 0) (h : IsBoundedIsogeny D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ realization o (adaptedCongruenceSubgroup v D (M * d ^ 2) j)) :
    η * g * η⁻¹ ∈ realization o (adaptedCongruenceSubgroup v D M j) := by
  simpa only [inv_inv] using conj_inv_mem_adapted_of_coprime (η := η⁻¹) p0 (monoidHom_map_inv_eq_inv o.mat η ▸ admissible_inv h) c a
theorem adapted_subgroup_good_of_coprime (is : Is o 1 C M m) (M0 : 0 < M) (hp : p.Prime) (c : N.Coprime p) : logT m (realization o (adaptedCongruenceSubgroup v D (M * N) j)) :=
  ⟨(o.op _).2 ⟨_, Nat.mul_pos (Nat.mul_pos M0 (Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using c))) (pow_pos hp.pos j),
    fun _ γ a e => ⟨γ, level_bound a, e⟩⟩, fun _ ⟨γ, a, e⟩ => (indicatorWeight is).2 ⟨γ, roundedWeight_le_scaled (Dvd.intro _ rfl) a.1, e⟩,
    ⟨fun n a g => let ⟨_, b, e⟩ := (indicatorWeight is).1 g.2
      conj_mem_adapted_of_coprime (η := g.1) (g := n.1) hp.ne_zero (e ▸ height_one_of_mem_congruence b) (Nat.coprime_one_left p) (by rwa [one_pow, mul_one])⟩⟩
theorem congruence_fixes_cutOut_vector (C : D.ThetaFamilyData) (h : γ ∈ D.level2 3) {a : Vec2 D.n ℚ} (k : ∀ y ∈ D.X, LinearGroup.IsKilledByAd D y a) : intGLToRatMatrix γ *ᵥ a = a := by
  obtain ⟨d, d0, A, e⟩ := Siegel2.CongruenceAndGaloisLifting.exists_denom_bound a
  replace e : matrixCentralizer A = (d : ℚ) • a := funext fun i => (e i).symm
  have w := (C.wf _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => congr_refl2⟩)).2.2.2.2
  have : γ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((w (((γ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x u => by
      rw [show countable_algebraicClosure_rat (matrixCentralizer A) = (d : ℝ) • countable_algebraicClosure_rat a from funext fun i => by simp [e, countable_algebraicClosure_rat], mulVec_smul, k x u, smul_zero]) i)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))
  have := congrArg matrixCentralizer this
  rw [LinearGroup.int_cast_mulVec_rat, e, mulVec_smul] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') this
theorem bounded_preserves_integral_of_special_linear (progression2 : BoundedWeightEigenbasis) {c : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} (b : IsAdaptedSelfCentralizingSubspace D c 𝔱) : HasBoundedProjectiveCoords fun _ v => ∀ δ, IsPrimrecBoundedIndex v c 𝔱 δ → PreservesIntegralCutOut v.V δ ∧ PreservesIntegralCutOut v.V δ⁻¹ := by
  obtain ⟨-, -, e, al, he⟩ := progression2 D c 𝔱 b
  let E : SquareMatrix D.n AlgNumbers := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap AlgNumbers ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap AlgNumbers ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap AlgNumbers ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • permutationTags c ∈ degreeBlock 𝔱 := Submodule.smul_mem _ _
    (L.mem_rationalSpan_iff_forall_functional.2 fun φ => L.mem_real_span_iff_rho_add_central.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine large_primes_mono_imp (large_primes_and_max (large_primes_forall_index fun q : _ × _ => large_primes_mem_valuation (al q.1 q.2))
    (large_primes_forall_index fun q : _ × _ => large_primes_mem_valuation (mem_algebraicClosure_iff.1 (E⁻¹ q.1 q.2).2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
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

theorem congruence_level_data_holds (progression2 : BoundedWeightEigenbasis) (baseSquaring : BaseCaseAndSquaring) : CongruenceSubgroupLevelData := fun D C M T o m M0 hCubeMul is => by
  refine ⟨fun r N U => ?_, large_primes_mono_imp (large_primes_valid_act D.n M0) fun p V hp _ al lt N j c => ⟨realization o (adaptedCongruenceSubgroup ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    adapted_subgroup_good_of_coprime is M0 hp c, ?_, fun d η A' cd h l g a => conj_mem_adapted_of_coprime hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      large_primes_mono_imp (large_primes_and_max (bounded_preserves_integral_of_special_linear progression2 b) (large_primes_coprime M0)) fun p V hp _ ⟨hPrimeLarge, hPrimeSpec⟩ lt N j A δ cN l ty g hg fx => ?_⟩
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
    isAdapted_conj hp.ne_zero hk (hPrimeLarge lt _ ty).1 (hPrimeLarge lt _ ty).2 (height_one_of_mem_congruence hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := exists_int_scaled_of_height hk
  obtain ⟨Z', z'⟩ := exists_int_scaled_of_height (admissible_inv hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := LatticeModel.K.intMatrixToRat_injective (show intCastRatMatrix _ = intCastRatMatrix _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      admissible_inv_mul hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((hPrimeSpec.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (congr_one_of_mem_congruence hκ.1 t s).mul_left _).mul_right _

theorem mem_integral_iff {V : ValuationSubring ℂ} {f : T.R} (h : f ∈ m.B V A) : IsIntegral (m.A V ⊤) f :=
  (Subring.closure_le (t := (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ a => a.2) h
theorem coprime_similitude_spec_holds (ta : isBoundedMeasurable2.KummerInertiaRootGeneration) (h2 : isBoundedMeasurable2.LevelTransport) (etale_integrality_holds : integral_expansion_and_rigid_ring_maps) (model_chart_reduction_bridge_holds : ModelChartReductionBridge) (size2 : CongruenceSubgroupLevelData) : CoprimeSimilitudeZpowersSpec := fun D C M T o m M0 hCubeMul is => by
  refine large_primes_mono_imp (large_primes_and_max (model_chart_reduction_bridge_holds D C M T o m M0 hCubeMul is).2 (size2 D C M T o m M0 hCubeMul is).2.1) fun p V _ _ ⟨hLargePrime, size2⟩ lt dimBound d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := hLargePrime lt
  obtain ⟨k, hk⟩ : ∃ k, IsBoundedIsogeny D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := inducedMap o (fun α => ∃ k, IsBoundedIsogeny D D (d ^ k) α) ⟨0, admissible_one2 (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ isogeny_trans u w⟩) fun _ => .imp fun _ => admissible_inv
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have hCdPow := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, hA0Spec⟩ := size2 lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, hRank2, -⟩ := size2 lt _ 0 (hCdPow.pow_left 2)
  have hAlt := al.elim (fun a => ta T m V p G A l (hRank2 rfl (pow_mem6 (pow_mem6 a k) 2))) fun a => a _ A (hCdPow.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (hA0Spec _ η' A hCdPow hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (hA0Spec _ η'⁻¹ A hCdPow (monoidHom_map_inv_eq_inv o.mat η' ▸ admissible_inv hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 hAlt hAlt c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ dimBound _ _ _ hk a, fun a => ?_⟩
    have := dimBound _ _ _ (admissible_inv hk) a
    rwa [← monoidHom_map_inv_eq_inv, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (etale_integrality_holds T m V p G A l.1 l.2.1 hAlt).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, mem_integral_iff
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => z_mem_invariants m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← rho_mul_apply, show a * η' = η' * (η'⁻¹ * a * η') by group, rho_mul_apply, z_mem_invariants m i _ (c₂ a u)]
end PureShimura2.Lattice3.GoodParams
