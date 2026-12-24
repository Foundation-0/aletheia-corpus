/- Reading edition
Shows theta ratios lie in the integral closure of local subrings, nonvanishing of theta
coordinates, and combines many listed inputs to assemble the first stage statement.
-/

import P.PureShimura.T.ThetaCoordinatesOnProjectiveModel

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ThetaModelValuation
open Matrix PureShimura2.normProduct CompatibleTransport PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.AsympMonotone.T
open MatrixGroup (AuxiliaryBounds TorsionExponents Is harm)
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ε : m.κ ≃ Fin (C.r 3)} {W : CompatibleTransport D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : Vec2 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : Transfer4.WeightedLieData s.N l} (A : W.FieldOfDefinition H N)
section
include A
theorem mem_constantLift_of_zero_coord (n : W.ζ 1 i = 0) (h : b ∈ W.normalization4 (W.Z V.toSubring i)) : b ∈ extendLie.constantLift W.F V.toSubring := by
  have : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  replace h := intClosure_mono (chartSubring_le le_rfl fun l => by rw [CompatibleTransport.f, n, div_zero]; exact zero_mem _) h
  obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgNumbers) (K := integralClosure AlgNumbers W.F)).2 ⟨b, isIntegral_trans
    (A := integralClosure AlgNumbers W.F) b (isIntegral_mono (S' := (integralClosure AlgNumbers W.F).toSubring) (lift_le2 fun c _ => Subalgebra.algebraMap_mem _ c) h)⟩
  obtain rfl : algebraMap _ _ c = b := congrArg Subtype.val e
  obtain ⟨y, k, -⟩ := A.den ∅
  exact extendLie.algebraMap_mem5 ((A.eval_apply2 k c).int (S := extendLie.constantLift _ _) (fun _ ⟨c', a, e⟩ => ⟨_, a, e ▸ A.eval_apply2 k c'⟩) h)
theorem theta_ne_zero_of_field_contains (n : W.ζ 1 i ≠ 0) (k : y ∈ D.X) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 :=
  let ⟨l, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y k)
  (div_ne_zero_iff.1 ((A.hasValue_ratio_theta k z i).discriminant_ne_zero_of_adjoint (div_ne_zero n ((A.reg y k l).1 z).1) (by rw [CompatibleTransport.f, inv_div]; exact h l))).1
variable (t : Compat o m ε W ψ) (heights_statement_holds : FormCharacterization)
include t heights_statement_holds
theorem theta_ratio_mem_integralClosure {d} (h : ∀ g, IsBoundedIsogeny D D d (o.mat g) → m.EquivariantBasisChanges V m g) (α) (k : IsBoundedIsogeny D D d α) (i r : Fin (C.r 3)) :
    W.ζ α r / W.ζ 1 i ∈ W.normalization4 (W.Z V.toSubring i) := by
  by_cases n : W.ζ 1 i = 0
  · rw [n, div_zero]; exact zero_mem _
  obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, k⟩
  exact (heights_statement_holds D C s K T o m ε W ψ l H N t V i n _).2.1.2 ⟨1, _, ((h g k).1 _).1 (by rw [rho_rho_inv]; exact m.A_top_le_B bot_le (m.z_mem2 _ _)),
    homogeneous_rho (m.hOneLeZ2 (ε.symm r)), by rw [pow_one]; exact zeta_ratio_mul t n g r⟩
theorem norm2 (hRelation3 : ModPFrobenius.TaggedIndex m V p) (i : Fin (C.r 3)) : W.B V.toSubring 3 i ≤ W.Z V.toSubring i := fun b h => by
  by_cases n : W.ζ 1 i = 0
  · exact le_sup_left (a := extendLie.constantLift _ _) (mem_constantLift_of_zero_coord A n h.2)
  have d := heights_statement_holds D C s K T o m ε W ψ l H N t V i n b
  obtain ⟨j, f, a, e⟩ := (d.2.2 3 m.Γ exists_denom t.is.1.level2).1 h
  obtain ⟨-, _, _, _, -, g⟩ := hRelation3
  exact d.1.2 ⟨j, f, g.inv2 (m.mem_integral_iff.1 a).1 (m.mem_integral_iff.1 a).2, e⟩
theorem uniform_period_consequence2 (binaryEncode : ModPFrobenius.totalVGram) (hRelation3 : ModPFrobenius.TaggedIndex m V p) {σ u Φ Ψ} (lv : IsPositiveMultipleOfThree M) (L : isBoundedMeasurable2.GradingRep (D' := D) o 1 M B) (q : m.logT B) (hSigmaZeta3 : σ (C.ζ 3) = C.ζ 3)
    (mk : C.GaloisCompatibleData σ y y' u) (cg : sameValueAt (3 * M) (u (3 * M)) 1) (hPhi13 : T.IsFrobeniusMatrix σ Φ) (mv : ∀ x x' w, C.GaloisCompatibleData σ (isBoundedMeasurable2.point2 o 1 x) (isBoundedMeasurable2.point2 o 1 x') w →
      sameValueAt (3 * M) (w (3 * M)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.SingleStepContraction σ Φ B x x')
    (st : ∀ f ∈ m.B V B, Φ f ∈ m.B V B ∧ ∀ w, m.IsAdaptedValuation2 V w → w.valuation (T.ι (Φ f - f)) < 1) (pt : m.CoordinateFamily V x) (act : W.GroupAction2 σ u Ψ)
    (hb : b ∈ W.B V.toSubring M i) : ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B V.toSubring M i := by
  by_cases n : W.ζ 1 i = 0
  · obtain ⟨c, a, rfl⟩ := mem_constantLift_of_zero_coord A n hb.2
    have hf := m.A_top_le_B q.le (m.algebraMap_mem5 a)
    obtain ⟨k, g, hg, e, -⟩ := exists_pow_div_p_in_B binaryEncode hRelation3 (sub_mem (st _ hf).1 hf) (st _ hf).2
    refine ⟨k, A.chartSubring_le_boundedSubring lv.2 (le_sup_left (a := extendLie.constantLift _ _) ⟨(mapAlgebraic σ c - c) ^ k / p, ?_, by
      rw [act.cs c (mapAlgebraic σ c) rfl, map_div₀, map_pow, map_sub, map_natCast]⟩)⟩
    replace e := congrArg (T.ev x) e
    rw [map_mul, map_natCast, map_pow, map_sub, hPhi13.1, AlgHom.commutes] at e
    change algebraMap AlgNumbers ℂ _ ∈ V
    rw [map_div₀, map_pow, map_sub, map_natCast, show algebraMap AlgNumbers ℂ (mapAlgebraic σ c) = σ c from rfl, ← e,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hRelation3.1.ne_zero)]
    exact m.mem_of_isIntegral (T.ev x : T.R →+* ℂ) V (m.ev_mem_of_coords_mem pt.1) (m.mem_integral_iff.1 hg).2
  have hLevelSpec2 := fun b => (heights_statement_holds D C s K T o m ε W ψ l H N t V i n b).2.2 M B lv L
  obtain ⟨j, f, hf, d, e⟩ := (hLevelSpec2 b).1 hb
  have d' := hPhi13.2.1 j f d
  obtain ⟨b', e'⟩ := exists_dehomogenized_preimage ψ ((zeta_ne_zero_iff_coord_ne_zero t).1 n) d'
  have hTripleLevel : IsPositiveMultipleOfThree (3 * M) := ⟨Nat.mul_pos three_pos lv.1, dvd_mul_right _ _⟩
  obtain ⟨b', rfl⟩ := Ψ.surjective b'
  have hActionLevel := (act.lv _ hTripleLevel b').2 ((act.lv _ hTripleLevel b').1.1 (invariantSubring_mono_of_dvd (dvd_mul_left _ _) ((hLevelSpec2 _).2 ⟨j, _, (st f hf).1, d', e'⟩).1))
  obtain rfl : b = b' := by
    classical
    refine A.ext' (Finset.univ.image (W.f i)) fun y z z' h a a' => σ.injective ?_
    have k := theta_ne_zero_of_field_contains A n a.1 fun l => (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).elim fun _ r => r.1.mem_hom_iff_intertwines
    obtain ⟨y', w, mk', hWitnessRelation⟩ := exists_galoisLink_congruent mk hTripleLevel.1 hTripleLevel.2 a.1
    obtain ⟨-, r, c, c0, hc⟩ := (C.ex 3 σ three_pos dvd_rfl hSigmaZeta3).2 _ _ _ mk' (C.wf _ _ _ _ mk').2.2.1
    obtain ⟨x₁, rfl⟩ := o.im.1.ge a.1
    obtain ⟨x₂, rfl⟩ := o.im.1.ge r
    obtain ⟨c₁, n₁, h₁⟩ := ratio_scalar_descends t x₁
    obtain ⟨c₂, n₂, h₂⟩ := ratio_scalar_descends t x₂
    have hz : ∀ k, T.ev (Units.mk0 _ (div_ne_zero ((map_ne_zero σ).2 n₁) (mul_ne_zero n₂ c0)) • x₂) (m.z k) = σ (T.ev x₁ (m.z k)) :=
      fun k => by rw [ev_smul2, h₁, h₂, hc, map_mul, Units.val_mk0, Pi.smul_apply, smul_eq_mul]; field_simp
    replace k := (ev_ne_zero_iff_theta t x₁).2 k
    have := consistentBlockSum_of_degree t d' e' ((hz _).trans_ne ((map_ne_zero σ).2 k))
    rw [mv x₁ _ w (by rwa [pointToModel_eq_pr, pointToModel_eq_pr, pr_smul]) (sameValueAt_trans hWitnessRelation cg) hz f (m.mem_integral_iff.1 hf).1, hz, pr_smul, ← map_pow, ← map_div₀,
      (consistentBlockSum_of_degree t d e k).model_hom_ext_of_projection a] at this
    exact this.model_hom_ext_of_projection (hActionLevel _ _ _ _ mk' hWitnessRelation a')
  obtain ⟨k, g, hg, r, dg⟩ := exists_pow_div_p_in_B binaryEncode hRelation3 (sub_mem (st _ hf).1 hf) (st _ hf).2
  refine ⟨k, (hLevelSpec2 _).2 ⟨_, g, hg, dg j fun c x => by simp only [map_sub, d c x, d' c x, mul_sub], ?_⟩⟩
  simp only [map_div₀, map_pow, map_sub, map_natCast]
  rw [pow_mul, div_mul_eq_mul_div, ← mul_pow, sub_mul, e', e, ← map_sub, ← map_pow, ← r, map_mul, map_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hRelation3.1.ne_zero)]
end

theorem thetaPowerProducts (full_model_reduction_of_tower : isBoundedMeasurable2.FullModelReductionAbove) (pairModel_property : isBoundedMeasurable2.KummerInertiaRootGeneration) (star : isBoundedMeasurable2.vanishingCriterion) (monoElt : isBoundedMeasurable2.ModelProjectionProperties) (hFixed7 : isBoundedMeasurable2.Level3GaloisActionLift) (binaryEncode : ModPFrobenius.totalVGram) (coprime_similitude_spec_holds : Lattice3.CoprimeSimilitudeZpowersSpec) (galois_level_statement_of_inputs : Lattice3.SpecialPointGaloisTriviality)
    (progression2 : Lattice3.BoundedWeightEigenbasis) (off : renamingAwayTransfer) (heights_statement_holds : FormCharacterization) (a1 : FirstAuxIndex) (a2 : SecondAuxIndex) (a3 : EtaleReductionAndChartTransfer) (ack_iterate_bound : hFamilyBound2) (invariant_integrality_holds : FrobeniusNorm.invariantIntegralityAtPrimes) (S : Scheme2) (all : GoodReductionAndHeckeBounds S) : firstStageValue S := by
  intro D 𝔱 T o m x hParameterBound is rat ε li N K₁ n0 fd
  obtain ⟨N₁, n1, hRelation3⟩ := full_model_reduction_of_tower T m o.can.1
  obtain ⟨N₂, hLevelBound, hLevelSpec⟩ := coprime_similitude_spec_holds D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨N₃, hUniformBound, al⟩ := all D D
  obtain ⟨N₄, hUpperParameter, up⟩ := upper_of_model m x
  obtain ⟨K₂, hAuxConstantBound, a2⟩ := a2 D _ T o m is
  obtain ⟨K₃, hKThree, hConstantSpec⟩ := galois_level_statement_of_inputs D (S.C D) _ 3 (progression2 D _ 𝔱 hParameterBound).1 three_pos dvd_rfl
  obtain ⟨ζ, az, hFixed7⟩ := hFixed7 T D D o 1 _ m ⟨1, absoluteHeight_self⟩ is
  obtain ⟨auxField, hFiniteDimensional, hZetaMem, hWittInputs⟩ : ∃ auxField : TriBits, FiniteDimensional ℚ auxField ∧ ζ ∈ auxField ∧ m.CoordinatesIn auxField x :=
    ⟨.adjoin ℚ (insert ζ (.range fun k => T.ev x (m.z k))), IntermediateField.finiteDimensional_adjoin (by
      rintro _ (rfl | ⟨k, rfl⟩); exacts [az.isIntegral, mem_algebraicClosure_iff'.1 (rat k)]),
      IntermediateField.subset_adjoin _ _ (.inl rfl), fun k => IntermediateField.subset_adjoin _ _ (.inr ⟨k, rfl⟩)⟩
  obtain ⟨s, l, H, μ, N₀, K, W, ψ, sh, hScaleDivisibility, le, t, un, ack_iterate_bound⟩ := ack_iterate_bound T D o _ m is _ ε is li
    (N * (3 * Nat.card (GL (Fin D.n) (ZMod 3)) * (N₁ * N₂) * (N₃ * N₄))) (K₁ ⊔ K₂ ⊔ (K₃ ⊔ auxField))
    (by have := Nat.card_pos (α := GL (Fin D.n) (ZMod 3)); positivity) inferInstance
  simp only [sup_le_iff] at le
  obtain ⟨f1, f2, hFactorialBound, hConstraint, hSpec, hWeight, hPowLe, hWitnessAux⟩ := ack_iterate_bound id
  obtain ⟨g1, g2, hCompLeft, hCompRight, hSizeBound, hGLe, hDoubleG, hDoubleBound, hLeftSpec, hRightSpec, hPairSpec, hIgnore⟩ := a1 D _ s K T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s K ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s K T o m ε W ψ l H N₀ t f1 f2
  have A : W.FieldOfDefinition H N₀ := ⟨f1, g1, g2, hCompLeft, hCompRight, hSizeBound, hGLe, hDoubleG, hDoubleBound, hLeftSpec, hRightSpec, hPairSpec, h1, h3, f2, hFactorialBound, h2, hConstraint, hSpec, hWeight, hPowLe, hWitnessAux⟩
  clear f1 f2 hFactorialBound hConstraint hSpec hWeight hPowLe hWitnessAux g1 g2 hCompLeft hCompRight hSizeBound hGLe hDoubleG hDoubleBound hLeftSpec hRightSpec hPairSpec h1 h2 h3 ack_iterate_bound
  have b := monoElt T D D o 1 _ m ⟨1, absoluteHeight_self⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ¬ p ∣ N₁ ∧ ¬ p ∣ N₂) ∧ ¬ p ∣ N₃ ∧ ¬ p ∣ N₄ :=
    fun p hp n => by
      have := mt (fun h : p ∣ _ => (h.mul_left N).trans hScaleDivisibility) n
      rwa [hp.dvd_mul, hp.dvd_mul, hp.dvd_mul (m := N₁), hp.dvd_mul (m := N₃), not_or, not_or, not_or, not_or] at this
  have hTripleSquareLevel : ∀ d, 0 < d → IsPositiveMultipleOfThree (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, μ, N₀, K, W, sh, (dvd_mul_right _ _).trans hScaleDivisibility, le.1.1, A, fun p hp n v d hd => ?_, hIgnore, fun p hp n v r m₀ δ hDelta => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, hPrimeBound, hPrimeSpec⟩ := nd p hp n
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (hTripleSquareLevel d hd.1).1 (hTripleSquareLevel d hd.1).2
    exact ⟨a3 _ _ B (hTripleSquareLevel d hd.1) (valuation_natCast_eq_one_of_not_dvd5 hp v.lt n) L (pairModel_property T m _ p (hRelation3 p hp p1 _ v.lt) B q (u p hp ⟨(hTripleSquareLevel d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      theta_ratio_mem_integralClosure A t heights_statement_holds fun g k => (hLevelSpec p hp p2 _ v.lt v.lt (al p hp hPrimeBound v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have hPNotDvdThree : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have hThreeCoprimeP := (hp.coprime_iff_not_dvd.2 hPNotDvdThree).symm
  have intervalProjection2 : ∀ (M : ℕ) B, M.Coprime p → isBoundedMeasurable2.GradingRep (D' := D) o 1 M B → m.logT B → m.EtaleIdentityChart v.V B := fun M B c L q =>
    hDelta.bigraded_power_criterion.intervalProjection2 M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, IsPositiveMultipleOfThree M → M.Coprime p → W.EtaleIdentityChart v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (valuation_natCast_eq_one_of_not_dvd5 hp v.lt n) L (intervalProjection2 M _ c L q)
  have pr : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (exists_int_close_of_frobenius_fixed hp v.lt k (hDelta.one a h k)).imp fun z =>
    un p hp n _ v.lt _ (sub_mem h (intCast_mem K z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim hPNotDvdThree n, hDelta.countable_algebraicClosure_rat.1, pr⟩, et', fun d c => ⟨et' _ (hTripleSquareLevel d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (hThreeCoprimeP.mul_left (c.pow_left 2)), theta_ratio_mem_integralClosure A t heights_statement_holds fun g => hDelta.bigraded_power_criterion.iso d g c⟩, norm2 A t heights_statement_holds hDelta.bigraded_power_criterion.hRelation3,
    (al p hp hPrimeBound v).2.1, zeta_statement t monoElt heights_statement_holds A v, witnessRelation t monoElt heights_statement_holds A invariant_integrality_holds hDelta.bigraded_power_criterion.hRelation3 (up p hp hPrimeSpec _ v.lt) intervalProjection2, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' hDelta.countable_algebraicClosure_rat.1, fun b _ => upper_companion hDelta.countable_algebraicClosure_rat.2 b⟩
  have := A.fin.1
  have fx := automorphism_fixes_field_of_residues hp.ne_zero hDelta.countable_algebraicClosure_rat.1 pr i
  obtain ⟨hSigmaZeta3, ⟨u, mk⟩, -⟩ := hConstantSpec σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := hDelta.bigraded_power_criterion.monoElt
  have cg : ∀ M : ℕ, M.Coprime p → sameValueAt M (u M) 1 := fun M c => ((hDelta.exists_iterated_contraction.expTower M 0 c).2.1 AlgNumbers σ _ u (fun i i' => by
    simpa only [pointToModel_eq_pr] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (hgIntegrable t monoElt pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, hPhi13, hPhiSpec, co, mv⟩ := hFixed7 σ _ _ u M B (fx _ (le.2.2 hZetaMem)) mk lv.1 L q (cg _ (hThreeCoprimeP.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => uniform_period_consequence2 A t heights_statement_holds binaryEncode hDelta.bigraded_power_criterion.hRelation3 lv L q hSigmaZeta3 mk (cg _ (hThreeCoprimeP.mul_left c)) hPhi13 mv (fun f h =>
    (star T m _ p hDelta.bigraded_power_criterion.hRelation3 B σ Φ x q (intervalProjection2 M B c L q) hPhi13 (fun a k h => i a h k) hPhiSpec co pt rat (mv x x u (by rwa [pointToModel_eq_pr])
      (cg _ (hThreeCoprimeP.mul_left c)) fun k => (fx _ (le.2.2 (hWittInputs k))).symm) f h).imp_right And.left) pt act⟩

end PureShimura2.extendLie.ThetaModelValuation
