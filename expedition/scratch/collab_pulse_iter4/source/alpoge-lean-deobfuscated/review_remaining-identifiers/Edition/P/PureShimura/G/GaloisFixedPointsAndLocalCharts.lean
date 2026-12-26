/- Reading edition
Shows equivalences persist under group translation, defines a strong Galois fixedness
condition at a point, proves algebraicity of evaluations, and assembles local chart and
Galois data into the main reduction statements.
-/

import P.PureShimura.G.GroupMatricesAndGaloisCompatiblePoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.Q
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius
open PureShimura2.Lattice3.P hiding affineLineGrading
open PureShimura2.LinearGroup.SubmoduleModel (intMatrixToRat_mul intMatrixToRat_injective)
open PureShimura2.LinearGroup (weights5 queryKey adjoint_map_ringHom congr_refl2 sameValueAt_symm sameValueAt_trans sameValueAt_mul2 sameValueAt_of_dvd correspondenceOfDatum inverse_matching_holds roundedWeight_le_scaled)
open PureShimura2.normProduct (Place2 IsBoundedIsogeny Eqv IsAdapted DiagonalTorsion IsAdaptedSelfCentralizingSubspace ratMatrixToComplex translateWitt affineLineGrading coprimeLevelSet inSomeLocalChart SubFamily)
variable {D : Datum2} {p d M N j e : ℕ} {v : Place2 p} {V : ValuationSubring ℂ} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {g g' : T.G}
  {γ γ' : IntGL D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ} {E : SquareMatrix D.n ℂ} {c y y' : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n}
open PureShimura2.normProduct (LocalAlgebraicChart IsFixedByInertia ShiftChainCondition SubFamilyIsogenyCompatible)

theorem sameValue_smul_of_mem_gamma (l : logT m A) (a : g ∈ m.Γ) (h : m.sameValueAt V A x x') : m.sameValueAt V A (g • x) (g • x') := ⟨h.1.smul a, h.2.1.smul a, fun f r => by
  simpa only [ev_rho, inv_inv] using h.2.2 _ ((P.affineLineGrading l).diagonal_equalizer_stable V (inv_mem a) r)⟩
theorem galoisData_translate_by_congruence (n : C.GaloisCompatibleData σ y y' u) (h : γ ∈ D.level2 3) : C.GaloisCompatibleData σ (act2 γ y) y' fun N => u N * γ⁻¹.1 := ((inverse_matching_holds D (correspondenceOfDatum C) σ y y' u n).2.2.1 γ h).2
theorem subFamily_refl_of_chart (h : inSomeLocalChart v C y) : SubFamily v C N j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem arithmeticAction_mul_apply (γ γ' : IntGL D.n) (y) : act2 (γ * γ') y = act2 γ (act2 γ' y) := by rw [← mulVec_castInt_eq, ← mulVec_castInt_eq, ← mulVec_castInt_eq, ← rational_action_mul, ← intMatrixToRat_mul]; rfl
def AdmissibleData3 (C : D.ThetaFamilyData) (o : TorsionExponents T D) (m : T.termModel) (v : Place2 p) : Prop := ∀ N j A, N.Coprime p → Enumerates2 v o (3 * N) j A → m.EtaleIdentityChart v.V A →
  ShiftChainCondition v C (3 * N) j ∧ ∀ x x', SubFamily v C (3 * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.sameValueAt v.V A (t • x) (t' • x')
structure consistentBlockSum (C : D.ThetaFamilyData) (o : TorsionExponents T D) (m : T.termModel) (E : SquareMatrix D.n ℂ) (v : Place2 p) : Prop where
  is : Is o 1 C 3 m
  P : KernelProjector D E
  i : IsEquivariantProjection v E
  G : TaggedIndex m v.V p
  hStep16 : 3 ∈ coprimeLevelSet D.n p
  mk' : CombinedMaskIndex C o m v
  exists_model_with_given_periods : AdmissibleData3 C o m v
  pt : ∀ x, inSomeLocalChart v C (o.pr x) ↔ ∃ t : ℂˣ, m.CoordinateFamily v.V (t • x)
  size2 : ∀ N j : ℕ, N.Coprime p → ∃ A, Enumerates2 v o (3 * N) j A ∧ logT m A ∧ (j = 0 → N ∈ coprimeLevelSet D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
    ∀ (d : ℕ) η A', d.Coprime p → IsBoundedIsogeny D D d (o.mat η) → Enumerates2 v o (3 * N * d ^ 2) j A' → A' ≤ powAct η A
theorem exists_consistentBlockSum_bounded (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) (eq_zero_of_posDef_conj : LinearGroup.CorrespondenceCommutesWithCentralizer) (exists_model_with_given_periods : ModelChartReductionBridge) (size2 : CongruenceSubgroupLevelData) (mk : GaloisActionLevelCongruence) (is : Is o 1 C 3 m) :
    ∃ E, HasBoundedProjectiveCoords fun _ v => consistentBlockSum C o m E v := let ⟨E, P, h⟩ := consequence_of_common_and_shared hIdempotentExists e2 eq_zero_of_posDef_conj D
  ⟨E, valData_mono_imp (valData_and (valData_and (valData_and h (valData_of_large_primes (large_primes_valid_act D.n three_pos))) (exists_model_with_given_periods D C 3 T o m three_pos dvd_rfl is).2)
    (valData_and (size2 D C 3 T o m three_pos dvd_rfl is).2.1 (mk D C 3 T o m three_pos dvd_rfl is))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
def StronglyGaloisFixed (C : D.ThetaFamilyData) (o : TorsionExponents T D) (m : T.termModel) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := σ (C.ζ 3) = C.ζ 3 ∧
  (∃ u, C.GaloisCompatibleData σ (o.pr x) (o.pr x) u) ∧ GaloisCompatibleAt C o m x σ ∧ ∀ x' i, o.pr x' = o.pr x → T.ev x' (m.z i) = 1 → GaloisCompatibleAt C o m x' σ
theorem bounded_coords_of_special_point (fieldInput2 : UnramifiedAndSplitPrimeBound) (toPoint2 : SpecialPointGaloisTriviality) (is : Is o 1 C 3 m) (r : m.CoordinatesIn AlgNumbers x) (cm : D.IsSpecialPoint (o.pr x)) :
    (HasBoundedProjectiveCoords fun _ v => ∀ σ, BoundedGraphInput v.V 1 σ → StronglyGaloisFixed C o m x σ) ∧ FunctionalTranscendence fun p v => ∀ σ, BoundedGraphInput v.V p σ → StronglyGaloisFixed C o m x σ := by
  obtain ⟨K, _, hKSpec, fx⟩ := exists_number_field_fixing is r
  obtain ⟨K', _, fx'⟩ := toPoint2 D C _ 3 cm three_pos dvd_rfl
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K ⊔ K', σ a = a) → StronglyGaloisFixed C o m x σ := fun σ f => by
    have a := fx' σ fun a t => f a (le_sup_right (a := K) t)
    have b := fx σ fun a t => f a (le_sup_left (b := K') t)
    refine ⟨a.1, a.2.1, b x hKSpec, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.hOneLeZ2 l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ K)) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (hKSpec i)) (hKSpec l))
  exact ⟨valData_mono_imp (fieldInput2.1 _ inferInstance) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    splitData_mono_imp (splitData_and (valData_to_split (fieldInput2.1 _ inferInstance)) (splitData_hypothesis _)) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem translate_congr_of_integral_pairing (period_matrices_of_integral_pairing : FrobeniusLiftingProperty) (ev : consistentBlockSum C o m E v) {s Φ I τ w A' z} (B : hBound6 m v.V (p ^ e) s g Φ x I τ) (W : LaurentPoly m v.V τ w) (F : BoundedGraphInput v.V (p ^ e) σ)
    (f : GaloisCompatibleAt C o m x σ) (n₀ : ∃ u, C.GaloisCompatibleData σ (o.pr x) (o.pr x) u) (rc : SameCoset v C (o.pr x) (p ^ e) (o.mat g) (3 * N) j) (k : N.Coprime p)
    (l : Enumerates2 v o (3 * N) j A) (L : logT m A) (intervalProjection2 : m.EtaleIdentityChart v.V A) (le : A' ≤ A ⊓ powAct g A) (h : γ ∈ D.level2 3) (q : o.pr z = act2 γ y)
    (on : On2 m v.V w A' z) (pt : m.CoordinateFamily v.V (s • g • z)) (hFlatRep : EtaleCoordinates3 m v.V Φ A' z)
    (fr : ∀ f ∈ m.B v.V A, v.V.valuation (σ (T.ev z f) - T.ev z f ^ p ^ e) < 1) (n : C.GaloisCompatibleData σ y y' u) : ∃ β ∈ D.level2 3,
      SubFamily v C (3 * N) j (translateWitt (queryKey β.1 * o.mat g * queryKey γ.1) y) y' ∧ IsRelated2 v (3 * N) j (queryKey β.1 * o.mat g * queryKey γ.1) (queryKey (u (3 * N * p ^ j))) := by
  obtain ⟨u₀, n₀⟩ := n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (pos_of_coprime_prime ev.G.1 k)) (pow_pos ev.G.1.pos j)
  have hOneLeZ2 := Nat.mul_pos three_pos z0
  obtain ⟨y₂, hy2Spec, n₂, c⟩ := (correspondenceOfDatum C).tot _ σ _ _ u₀ hOneLeZ2 (Dvd.intro _ rfl) n₀ _ (pr_mem_domain3 z)
  obtain ⟨β, b, rfl, c'⟩ := exists_congr_relating_targets n₂ (q ▸ galoisData_translate_by_congruence n h)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (mem_of_congruence_level ev.P ev.i l) z x₂ hy2Spec n₂ c
  obtain ⟨t, cg⟩ := period_matrices_of_integral_pairing T m v.V p ev.G e s g Φ x I τ σ Ψ A B F (coordinate_field_bounds_of_compatible ev.P ev.i ev.G.1 ev.mk' f n₀ k l L.2.1 a) L intervalProjection2 w A' z _ W le on
    pt hFlatRep mv fr
  obtain ⟨b', r, r'⟩ := exists_gamma_lift_of_congruence ev.is b
  refine ⟨β, b, ?_, ?_⟩
  · have := ((ev.exists_model_with_given_periods N j A k l intervalProjection2).2 (b' • g • z) (b' • x₂)).2 ⟨t, s', by simpa only [T.stabilizer_proj_eq_of_cond_indep] using sameValue_smul_of_mem_gamma L r cg⟩
    rwa [pr_smul_eq_arithmeticAction r' x₂, o.eqv, o.eqv, q, r', ← mulVec_castInt_eq, ← rational_action_mul, ← rational_action_mul] at this
  · have := agree_mul_congruence_right ev.P ev.i γ h (agree_trans ev.P ev.i (agree_intMatrix_mul_left ev.P ev.i β.1 (rc σ u₀ F n₀)) (intMatrixToRat_mul β.1 _ ▸ agree_of_congr_mul_pow ev.P ev.i (sameValueAt_symm
      (sameValueAt_trans (c' _ z0) (sameValueAt_mul2 congr_refl2 (sameValueAt_trans (action_entry_compatible n₂ _ _ hOneLeZ2 (Dvd.intro_left _ rfl)) (sameValueAt_trans (sameValueAt_of_dvd (Dvd.intro_left _ rfl) c)
        (sameValueAt_symm (action_entry_compatible n₀ _ _ hOneLeZ2 (Dvd.intro_left _ rfl))))))))))
    rwa [← intMatrixToRat_mul, Units.inv_mul_cancel_right] at this
theorem isAlgebraic_ev_of_field {k : TriBits} (r : m.CoordinatesIn k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic ((Siegel2.FrobeniusProjectiveFiltration.mem_all_valuation_iff_integral (algebraMap k ℂ)).2 fun O h => m.mem_of_isIntegral (T.ev x : T.R →+* ℂ) O
    (m.aLeM (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      ((Siegel2.FrobeniusProjectiveFiltration.mem_all_valuation_iff_integral (algebraMap k ℂ)).1 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.isIntegral_over_A_top f))
theorem exists_unit_normalize_coord (h : m.CoordinateFamily V x) {i} (u : V.valuation (T.ev x (m.z i)) = 1) : ∃ t : ℂˣ, m.CoordinateFamily V (t • x) ∧
    ∀ l, T.ev (t • x) (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) :=
  ⟨(Units.mk0 (T.ev x (m.z i)) fun z => by simp [z] at u)⁻¹, integral_point_smul_unit h (by simp [u]), fun l => (m.hOneLeZ2 l _ x).trans (by simp [div_eq_inv_mul])⟩
theorem formallyUnramified_finiteType_of_generators (inj : GoodPointStatement) (framework_mem_of_intertwine : exists_adapted_valuation_of_chart) (exists_good_translate_holds : exists_translate_compatible_reduction) (period_matrices_of_integral_pairing : FrobeniusLiftingProperty) (ev : consistentBlockSum C o m E v) (r : m.CoordinatesIn AlgNumbers x) (pt : m.CoordinateFamily v.V x)
    (fx : ∀ σ, BoundedGraphInput v.V 1 σ → StronglyGaloisFixed C o m x σ) (rc : SameCoset v C (o.pr x) 1 1 (3 * N) j) (k : N.Coprime p) (l : Enumerates2 v o (3 * N) j A) (L : logT m A)
    (intervalProjection2 : m.EtaleIdentityChart v.V A) : IsFixedByInertia v C N j := by
  intro K σ y u hBase hRecursiveStep hSetImage n
  have F : BoundedGraphInput v.V 1 σ := fun a h al => by rw [pow_one]; exact hRecursiveStep a h (al.tower_top K)
  obtain ⟨I, τ, c⟩ := (inj T m v.V p ev.G _).1 pt
  obtain ⟨w, W⟩ := framework_mem_of_intertwine T m v.V p ev.G x I τ c
  obtain ⟨z, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨t, h⟩ := (ev.pt z).1 hSetImage
  obtain ⟨i, un⟩ := exists_unit_coordinate h
  obtain ⟨t', h', q⟩ := exists_unit_normalize_coord h un
  obtain ⟨g, a, on⟩ := exists_good_translate_holds T m v.V p ev.G w W.1 A L.1 _ h'
  obtain ⟨γ, b, b'⟩ := (mem_gamma_iff_congruence ev.is).1 a
  have rk : m.CoordinatesIn K (g • t' • t • z) := fun l => by
    obtain ⟨_, ε, hVertical, -⟩ := ev.is.hVertical
    obtain ⟨s, hVertical⟩ := hVertical (t • z)
    rw [← m.z_mem_invariants l g a, T.ev_smul_action, q, hVertical, hVertical, mul_div_mul_left _ _ fun z => by simp [hVertical, z] at un, ← Finset.prod_div_distrib, rational_action_one, pr_smul2]
    exact prod_mem fun _ _ => hBase _ _
  obtain ⟨β, d, sp, hResult9⟩ := translate_congr_of_integral_pairing period_matrices_of_integral_pairing ev (base_case inj ev.G c r) W (by simpa using F) (fx σ F).2.2.1 (fx σ F).2.1 (by simpa using rc) k l L intervalProjection2
    (le_inf le_rfl fun _ h => by simpa using h) b (by rw [pr_smul_eq_arithmeticAction b', pr_smul2, pr_smul2]) on (by simpa using on.1)
    ⟨1, one_mem _, by simp, fun i => by simpa using m.A_top_le_B L.2.1 (m.z_mem2 _ i)⟩
    (fun f h => by simpa using hRecursiveStep _ (ev_mem on.1.1 h) (isAlgebraic_ev_of_field rk f)) n
  rw [map_one, mul_one, ← intMatrixToRat_mul, ← Units.val_mul] at sp hResult9
  have := (agree_iff_eqv_and_adapted ev.P ev.i ev.G.1 (Nat.mul_pos three_pos (pos_of_coprime_prime ev.G.1 k)) (action_entry_compatible n)).1 (agree_trans ev.P ev.i (agree_symm ev.P ev.i
    (agree_one_of_mem_levelSubgroup (((ev.exists_model_with_given_periods N j A k l intervalProjection2).1 _ _ (subFamily_refl_of_chart hSetImage)).2 _ (mul_mem d b) (mulVec_castInt_eq (β * γ) _ ▸ sp)))) hResult9)
  exact ⟨(coherent_congr_one_iff_of_dvd (action_entry_compatible n) (Nat.mul_pos three_pos (pos_of_coprime_prime ev.G.1 k)) (Dvd.intro_left _ rfl)).2 (sameValueAt_symm (congr_of_eqv_of_coprime k (eqv_of_dvd
    (Dvd.intro_left _ rfl) this.1))), castMatrix_one3 (n := D.n) ▸ (isAdapted_iff_heightDominated ev.P ev.i).2 (((isAdapted_iff_heightDominated ev.P ev.i).1 this.2).neg2.of_dist_le2 (by noncomm_ring))⟩
theorem valData_preserves_relation {S : Scheme2} (al : normProduct.GoodReductionAndHeckeBounds S) (D : Datum2) :
    HasBoundedProjectiveCoords fun _ v => ∀ d α y, IsBoundedIsogeny D D d α → inSomeLocalChart v (S.C D) y → inSomeLocalChart v (S.C D) (translateWitt α y) :=
  (al D D).imp fun _ h => ⟨h.1, fun p a b V _ l => (h.2 p a b ⟨V, l⟩).2.1⟩
theorem local_galois_assembly (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) : SplitPrimeHeckeAssembly := by
  intro _ eq_zero_of_posDef_conj hAuxLemma hHelperLemma hExtraLemma _ inj _ framework_mem_of_intertwine exists_good_translate_holds period_matrices_of_integral_pairing exists_model_with_given_periods fieldInput2 toPoint2 progression2 size2 mk rec mulVec_mem2 levelSubgroupEtaleReduction_holds S al D c 𝔱 hundred_le_lam
  obtain ⟨T, o, m, is⟩ := expTower hAuxLemma (S.C D)
  obtain ⟨x, rfl, r⟩ := (exists_model_with_given_periods D _ 3 T o m three_pos dvd_rfl is).1 c (progression2 D c 𝔱 hundred_le_lam).1
  obtain ⟨E, ev⟩ := exists_consistentBlockSum_bounded hIdempotentExists e2 eq_zero_of_posDef_conj exists_model_with_given_periods size2 mk is
  have h := valData_and (valData_and ev (valData_of_large_primes ((hExtraLemma T m m).2 x r))) (bounded_coords_of_special_point fieldInput2 toPoint2 is r (progression2 D _ 𝔱 hundred_le_lam).1).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 ⟨S⟩ hundred_le_lam
  refine ⟨valData_mono_imp (valData_and h r1) ?_, splitData_mono_imp (splitData_and (splitData_and r2 (levelSubgroupEtaleReduction_holds S al D _ 𝔱 3 T o m hundred_le_lam three_pos dvd_rfl is))
    (valData_to_split (valData_and h (valData_and (mulVec_mem2 D _ 3 T o m three_pos dvd_rfl is) (valData_preserves_relation al D))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, hLSpec, -⟩ := ev.size2 M 0 (coprime_of_mem hp a)
    exact formallyUnramified_finiteType_of_generators inj framework_mem_of_intertwine exists_good_translate_holds period_matrices_of_integral_pairing ev r pt fx (rc _ (bounded_mul6 ev.hStep16 a)) (coprime_of_mem hp a) l L (hHelperLemma T m v.V p ev.G A L (hLSpec rfl a))
  rintro p v hp ⟨⟨rc, intervalProjection2⟩, ⟨⟨ev, pt⟩, fx⟩, mulVec_mem2, hLocalSpec⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.size2 M j k
  have hEvalResult := ev.exists_model_with_given_periods M j A k l (intervalProjection2 M j A k l)
  refine ⟨hEvalResult.1, formallyUnramified_finiteType_of_generators inj framework_mem_of_intertwine exists_good_translate_holds period_matrices_of_integral_pairing ev r pt fx (rc _ j ((coprime_of_mem hp ev.hStep16).mul_left k)).1 k l L (intervalProjection2 M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have hProductCoprime := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.size2 _ j hProductCoprime
  obtain ⟨t, t', cg⟩ := ((ev.exists_model_with_given_periods _ j A' hProductCoprime l' (intervalProjection2 _ j A' hProductCoprime l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (mulVec_mem2 hLocalSpec d k' (.inr fun N => intervalProjection2 N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (hEvalResult.2 _ _).2 ⟨t, t', T.stabilizer_proj_eq_of_cond_indep η t z ▸ T.stabilizer_proj_eq_of_cond_indep η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [ev_rho, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.mem_integral_iff.2 ⟨fun a q => by
    rw [← rho_mul_apply, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, rho_mul_apply,
      (m.mem_integral_iff.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.mem_integral_iff.1 ((iso.1 _).1 ((rho_rho_inv η f).symm ▸ mem_of_le4 bot_le h))).2⟩)
theorem on_mono2 {w A'} (le : A' ≤ A) (h : On2 m V w A' x) : On2 m V w A x := ⟨h.1, fun f r => h.2 f (mem_of_le4 le r)⟩
theorem exists_gamma_translate_on (exists_good_translate_holds : exists_translate_compatible_reduction) (G : TaggedIndex m V p) {w} (W : m.IsAdaptedValuation2 V w) (op : A ∈ T.Op) (pt : m.CoordinateFamily V x) :
    ∃ g ∈ m.Γ, ∀ A' ∈ T.Op, ∃ η ∈ A, On2 m V w A' ((η * g) • x) := by
  by_contra! h
  haveI := m.levelQuotient_finite op
  choose B b1 b2 using fun q : m.IsCompatible7 A => h _ (inv_mem q.out.2)
  obtain ⟨g, a, on⟩ := exists_good_translate_holds T m V p G w W _ (m.inf_iInf_mem_open B b1) x pt
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨g, a⟩⁻¹
  exact b2 (⟨g, a⟩⁻¹ : m.Γ) t.1.1 t.2 (by simpa [e] using on_mono2 (inf_le_right.trans (iInf_le B _)) on)
theorem final_reduction_assembly (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (e2 : scaleFactor5.CompactProjectionLaws) : LocalLiftFrameAssembly := by
  rintro _ eq_zero_of_posDef_conj _ _ _ _ exists_good_translate_holds period_matrices_of_integral_pairing exists_model_with_given_periods fieldInput2 toPoint2 progression2 size2 mk rec levelSubgroupEtaleReduction_holds S al D c 𝔱 _ T o m hundred_le_lam M0 hMInput is rfl
  obtain ⟨x₀, rfl, r⟩ := (exists_model_with_given_periods D _ 3 T o m M0 hMInput is).1 c (progression2 D c 𝔱 hundred_le_lam).1
  obtain ⟨E, ev⟩ := exists_consistentBlockSum_bounded hIdempotentExists e2 eq_zero_of_posDef_conj exists_model_with_given_periods size2 mk is
  refine splitData_mono_imp (splitData_and (splitData_and (rec D (S.C D) _ 𝔱 ⟨S⟩ hundred_le_lam).1.2 (levelSubgroupEtaleReduction_holds S al D _ 𝔱 3 T o m hundred_le_lam M0 hMInput is))
    (splitData_and (valData_to_split ev) (bounded_coords_of_special_point fieldInput2 toPoint2 is r (progression2 D _ 𝔱 hundred_le_lam).1).2)) ?_
  rintro p v hp ⟨⟨rc, intervalProjection2⟩, ev, fx⟩ s δ Φ x I τ w y ty hYAux hOneLeZ2 B W pt h
  have op := (T.up _ m.op.1).2.1 _ (conj_mem_open m.op.1 δ)
  obtain ⟨g, a, k⟩ := exists_gamma_translate_on exists_good_translate_holds ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.ev_smul_action η, (m.mem_integral_iff.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.size2 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (conj_mem_open L.1 δ))
  have le : A ⊓ powAct δ A ≤ m.Γ ⊓ powAct δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, hEpsilonSpec⟩ := h _ (mul_mem b.1 a) (on_mono2 le on)
  obtain ⟨γ, d, d'⟩ := (mem_gamma_iff_congruence is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (mem_gamma_iff_congruence is (g := δ * η * δ⁻¹)).1 b.2
  have F' : BoundedGraphInput v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, hResult9⟩ := translate_congr_of_integral_pairing (e := 1) period_matrices_of_integral_pairing ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ hYAux hOneLeZ2) (hYAux ▸ (fx σ F').2.1)
    (by simpa [hYAux] using (rc _ j ((coprime_of_mem hp ev.hStep16).mul_left c)).2 _ ty) c l L (intervalProjection2 M j A c l) le_rfl d (pr_smul_eq_arithmeticAction d' y) on p1
    ⟨ε, mem_of_le4 le e1, e2, fun i => mem_of_le4 le (hEpsilonSpec i)⟩ (fun f h => by simpa using F _ (ev_mem on.1.1 h)) n
  rw [show queryKey β.1 * o.mat δ * queryKey γ.1 = queryKey (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, intMatrixToRat_mul, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp hResult9
  exact ⟨_, mul_mem q f, by rwa [← mulVec_castInt_eq, ← rational_action_mul], (agree_iff_eqv_and_adapted ev.P ev.i hp (Nat.mul_pos three_pos (pos_of_coprime_prime hp c)) (action_entry_compatible n)).1 hResult9⟩

end PureShimura2.Lattice3.Q
