/- Reading edition
Proves monotonicity and positivity facts for stage bounds, and transfers algebraic
independence, local expansions and modular relations, combining them by strong induction
into the core modular relation statement.
-/

import Mathlib
import P.AdditionalResults.D.DerivationsFromBoundedRelations
import P.AdditionalResults.F.FilteredKernelGenerators
import P.AdditionalResults.C.CMLevelBoundsFromHeights
import P.AdditionalResults.M.ModularDefectInductionAndCover
import P.AdditionalResults.G.GenericComplexPointsAndLocalJParam

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.G

open ModularUnlikelyIntersections ModularFiniteness EffectiveZilberPink MvPolynomial
open ModularFiniteness.Z (hasModularRankAtMost GradedPairingData baseChangeGenerators)
open TorusUnlikelyIntersections (rangeTrDeg)

theorem countable_and_one_le_of_fg {D : ℕ} {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree2 D K) : Countable K ∧ 1 ≤ D := by
  obtain ⟨r, t, K₀, -, hf, hD, rfl⟩ := h
  have : Countable (ModularUnlikelyIntersections.C.DescentData t) := R.countable_adjoin2 (Set.countable_range t)
  have h1 : Countable K₀ := (Module.finBasis (ModularUnlikelyIntersections.C.DescentData t) K₀).equivFun.injective.countable
  exact ⟨h1, le_trans Module.finrank_pos hD⟩

theorem ex_mono {m n : ℕ} (h : m ≤ n) : ex m ≤ ex n := tower_mono_base 3 (by omega)
theorem one_le_ex4 (n : ℕ) : 1 ≤ ex n := le_trans (by omega) (exponent_le_slotDegree 3 (n + 8))
theorem ex_pow_le_ex_pow {m n a b : ℕ} (h : m ≤ n) (h' : a ≤ b) : ex m ^ a ≤ ex n ^ b :=
  (Nat.pow_le_pow_left (ex_mono h) _).trans (Nat.pow_le_pow_right (one_le_ex4 n) h')

variable {A B D n δ v : ℕ} {ν : ℕ → ℕ}

theorem stage_pow_bound_mono (h : Assumptions A B ν n) {a b : ℕ} (hab : a ≤ b) :
    (4 * A * D * ν a) ^ (2 * ackermannBound2 B) ≤ (4 * A * D * ν b) ^ (2 * ackermannBound2 B) :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h.mono hab)) _

theorem le_stage_bound (h : Assumptions A B ν n) (hD : 1 ≤ D) (a : ℕ) : a ≤ (4 * A * D * ν a) ^ (2 * ackermannBound2 B) := by
  have h1 : 2 * ackermannBound2 B ≠ 0 := by unfold ackermannBound2; positivity
  have h2 : 0 < 4 * A * D := Nat.mul_pos (Nat.mul_pos (by norm_num) h.one) hD
  exact ((h.le a).trans (Nat.le_mul_of_pos_left _ h2)).trans (Nat.le_self_pow h1 _)

theorem stage_hypotheses_of_le (h : Assumptions A B ν n) {m : ℕ} (hm : m ≤ n) : Assumptions A B ν m :=
  ⟨h.one, h.abc, h.mono, h.le, fun k hk => h.scale2 k (hk.trans hm)⟩

theorem equivariant_lift_of_injective_comp {m X Y : ℕ} {e : Fin m → Fin n} (he : Function.Injective e) {x : Fin n → ℂ} (h : IsEquivariantLift X (x ∘ e))
    (hX : X ≤ Y) : IsEquivariantLift Y x := by
  obtain ⟨i, k, N, hN, h1, h2⟩ := h
  exact ⟨e i, e k, N, hN.trans hX, h1, fun h' => h2 (he h')⟩

theorem trdeg_le_of_local_expansion {K : IntermediateField ℚ ℂ} {y : Fin n → ℂ} (h : HasLocalProductExpansion K δ v y) : rangeTrDeg K y ≤ v := by
  by_contra hc
  obtain ⟨I, hI, hi, -⟩ := R.x_transcendence_basis_of_generators (k := K) y
  obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (s := I) (n := v + 1) (by omega)
  obtain ⟨G, g1, -, hComp10, hComp11⟩ := h S hc
  exact g1 (R.eq_zero_of_aeval_algebraicIndependent2 hi (fun i h => hS (hComp10 i h)) hComp11)

theorem modular_related_of_specialization (phi : ExistsFrobFrameOperator) {K : IntermediateField ℚ ℂ} {ξ x : Fin n → ℂ}
    (h : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0) {N : ℕ} {i a : Fin n}
    (hN : IsModularRelated N (ξ i) (ξ a)) : IsModularRelated N (x i) (x a) := by
  have h1 : 1 ≤ N := by
    obtain ⟨τ, τ', e, -⟩ := hN
    refine Nat.pos_of_ne_zero fun h0 => τ'.ne_zero ?_
    rw [e, h0, Nat.cast_zero, zero_mul]
  obtain ⟨Φ, -, hΦ⟩ := phi N h1
  have e : ∀ y : Fin n → ℂ, aeval y (rename ![i, a] (map (algebraMap ℚ K) Φ)) = aeval ![y i, y a] Φ := fun y => by
    rw [aeval_rename, aeval_map_algebraMap, show y ∘ ![i, a] = ![y i, y a] from funext fun j => by fin_cases j <;> rfl]
  exact (hΦ _ _).1 ((e x).symm.trans (h _ ((e ξ).trans ((hΦ _ _).2 hN))))

theorem exists_fg_extension_containing {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree2 D K) {ι : Type} [Fintype ι] {u : ι → ℂ}
    (hu : AlgebraicIndependent K u) : ∃ K', FinitelyGeneratedOfDegree2 D K' ∧ K ≤ K' ∧ ∀ i, u i ∈ K' := by
  obtain ⟨r, t, K₀, ht, hf, hD, rfl⟩ := h
  let e := Fintype.equivFin (ι ⊕ Fin r)
  have h1 : AlgebraicIndependent ℚ (Sum.elim u t) := ht.sumElim_of_tower (S := K₀.restrictScalars ℚ) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨t j, K₀.algebraMap_mem ⟨t j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩⟩, rfl⟩) hu
  have hm : ∀ s, Sum.elim u t s ∈ ModularUnlikelyIntersections.C.DescentData (Sum.elim u t ∘ e.symm) := fun s =>
    IntermediateField.subset_adjoin _ _ ⟨e s, by simp⟩
  obtain ⟨K0, a, b, c⟩ := LevelBoundReduction2.exists_extension_over (F := ModularUnlikelyIntersections.C.DescentData t) (E := ModularUnlikelyIntersections.C.DescentData (Sum.elim u t ∘ e.symm))
    (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hm (.inr j))) K₀
  exact ⟨K0.restrictScalars ℚ, ⟨_, _, K0, h1.comp _ e.symm.injective, a, b.trans hD, rfl⟩, c,
    fun i => K0.algebraMap_mem ⟨_, hm (.inl i)⟩⟩

theorem local_expansion_of_field_extension {K K' : IntermediateField ℚ ℂ} (hK : K ≤ K') {x : Fin n → ℂ} {I : Finset (Fin n)}
    (hI : AlgebraicIndependent K fun i : I => x i) (hm : ∀ i : I, x i ∈ K') (h : HasLocalProductExpansion K δ (v + I.card) x) (hδ : 1 ≤ δ) :
    HasLocalProductExpansion K' δ v x := by
  intro S hS
  by_cases hd : Disjoint S I
  swap
  · obtain ⟨i, h1, h2⟩ := Finset.not_disjoint_iff.1 hd
    refine ⟨X i - C ⟨x i, hm ⟨i, h2⟩⟩, fun h0 => ?_, (totalDegree_sub_C_le _ _).trans ((totalDegree_X i).le.trans hδ),
      fun j hj => ?_, by simp⟩
    · have := congrArg (aeval (fun _ => x i + 1) : MvPolynomial (Fin n) K' →ₐ[K'] ℂ) h0
      simp at this
    · have := vars_sub_subset _ hj
      simp only [vars_X, vars_C, Finset.union_empty, Finset.mem_singleton] at this
      exact this ▸ h1
  obtain ⟨G, g1, g2, hComp10, hComp11⟩ := h (S ∪ I) (by rw [Finset.card_union_of_disjoint hd]; omega)
  letI : Algebra K K' := (IntermediateField.inclusion hK).toAlgebra
  haveI : IsScalarTower K K' ℂ := .of_algebraMap_eq fun _ => rfl
  have h1 : AlgebraicIndependent K fun i : I => (⟨x i, hm i⟩ : K') :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K K' ℂ) hI
  let g : Fin n → Fin n ⊕ I := fun i => if h : i ∈ I then .inr ⟨i, h⟩ else .inl i
  have hg : Function.Injective g := Function.LeftInverse.injective (g := Sum.elim id Subtype.val) fun i => by
    simp only [g]; split_ifs <;> rfl
  have h2 := (h1.sumElim_comp (algebraicIndependent_X (Fin n) K')).comp g hg
  generalize hf : Sum.elim X (algebraMap K' (MvPolynomial (Fin n) K') ∘ fun i : I => (⟨x i, hm i⟩ : K')) ∘ g = f at h2
  have f1 : ∀ i (h : i ∈ I), f i = C ⟨x i, hm ⟨i, h⟩⟩ := fun i h => by rw [← hf]; simp [g, h]
  have f2 : ∀ i, i ∉ I → f i = X i := fun i h => by rw [← hf]; simp [g, h]
  have e : bind₁ f (map (algebraMap K K') G) = aeval f G := by rw [← aeval_eq_bind₁, aeval_map_algebraMap]
  refine ⟨aeval f G, fun h0 => g1 (h2.eq_zero_of_aeval_eq_zero G h0), ?_, fun j hj => ?_, ?_⟩
  · refine (mem_restrictTotalDegree _ _ _).1 (R.aeval_mem_filtration (fun e => (restrictTotalDegree (Fin n) K' e).restrictScalars K)
      ((mem_restrictTotalDegree _ _ _).2 totalDegree_one.le)
      ((mem_restrictTotalDegree _ _ _).2 (totalDegree_one.le.trans zero_le_one))
      (fun a b p q hp hq => (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans
        (add_le_add ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))))
      f (fun i => (mem_restrictTotalDegree _ _ _).2 ?_) g2)
    by_cases hi : i ∈ I
    · rw [f1 i hi, totalDegree_C]; exact zero_le_one
    · rw [f2 i hi, totalDegree_X]
  · rw [← e] at hj
    obtain ⟨i, hi, hj⟩ := mem_vars_bind₁ _ _ hj
    by_cases hi' : i ∈ I
    · rw [f1 i hi', vars_C] at hj; simp at hj
    · rw [f2 i hi', vars_X, Finset.mem_singleton] at hj
      exact hj ▸ (Finset.mem_union.1 (hComp10 i (vars_map _ _ hi))).resolve_right hi'
  · rw [← e, aeval_bind₁, aeval_map_algebraMap, ← hComp11]
    congr 2
    funext i
    by_cases hi : i ∈ I
    · rw [f1 i hi, aeval_C]; rfl
    · rw [f2 i hi, aeval_X]

end EffectiveModularRelations.G

namespace EffectiveModularRelations

open ModularUnlikelyIntersections ModularFiniteness EffectiveZilberPink MvPolynomial G ModularFiniteness.Z.ExplicitBoundsAndTwoVarietyInputs
open ModularFiniteness.Z (hasModularRankAtMost GradedPairingData baseChangeGenerators)
open TorusUnlikelyIntersections (rangeTrDeg)

theorem core_false_of_core_true : Core True → Core False := by
  intro h A B ν n δ D r v K x hy hK hδ _ hs hr hlt
  obtain ⟨I, hc, hI, ha⟩ := R.x_transcendence_basis_of_generators (k := K) x
  obtain ⟨K', h1, h2, h3⟩ := exists_fg_extension_containing hK hI
  obtain ⟨w, rfl⟩ : ∃ w, v = w + I.card := ⟨v - I.card, by have := trdeg_le_of_local_expansion hs; omega⟩
  refine h A B ν n δ D r w K' x hy h1 hδ (fun _ i => isAlgebraic_mono_field _ K' (fun z hz => ?_) (ha i))
    (local_expansion_of_field_extension h2 hI h3 hs (by omega)) hr (by omega)
  exact (IntermediateField.adjoin_le_iff (T := IntermediateField.extendScalars h2)).2
    (by rintro _ ⟨j, rfl⟩; exact h3 j) hz

theorem modular_relation_of_core_false : Core False → ModularRelationFromDefectDrop := by
  intro h A B ν n δ D K p q hy hK hδ hp hq hpq hd hlt
  have hFirstEst := ModularFiniteness.Z.GenericPoints.generic_point_exists
  have hSecondEst := ModularFiniteness.Z.GenericPoints.residue_separation_holds
  obtain ⟨T', hT⟩ := exists_minimal_witness p
  obtain ⟨x, hx, hr, hg⟩ := hFirstEst n q hq K (countable_and_one_le_of_fg hK).1
  obtain ⟨hScaled, hCapacity⟩ := hSecondEst n q hq x hx hg
  have hxp := mem_zeroLocus_mono hpq hx
  let e : Fin T'.card → Fin n := fun a => T'.equivFin.symm a
  have he : Function.Injective e := Subtype.val_injective.comp T'.equivFin.symm.injective
  have hm : T'.card ≤ n := by simpa using T'.card_le_univ
  have hMinRank : HasModularRankAtMost (complexZeroLocus q) (sInf {r | HasModularRankAtMost (complexZeroLocus q) r}) := Nat.sInf_mem (s := {r | HasModularRankAtMost (complexZeroLocus q) r}) ⟨n, hasModularRank_card _⟩
  have htd : quotientTranscendenceDegree q ≤ rangeTrDeg K (restrictToFinset T' x) := by
    have := hr.trans (trdeg_range_le_slots ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_union_algebraic_holds ModularFiniteness.Z.ComplexAutomorphisms2.kernel_level_algebraic_holds hT.1 hxp K)
    rw [← TorusUnlikelyIntersections.TranscendenceDegreeComparison.trDeg_toNat_cast] at this
    exact_mod_cast this
  have hst : HasLocalProductExpansion K δ (quotientTranscendenceDegree p) (restrictToFinset T' x) := fun S hS => by
    obtain ⟨G, hGSpec, g1, g2, hComp10, hComp11⟩ := hd (S.image e) (by rw [Finset.card_image_of_injective _ he, hS])
    obtain ⟨G', rfl⟩ := LevelBoundReduction2.exists_map_eq_of_coeff_mem3 K hComp11
    refine (R.boundedRelation_image_iff he (y := x)).1 ⟨G', fun h0 => g1 (by rw [h0, map_zero]), ?_,
      fun i hi => hComp10 (by rwa [vars_map_of_injective _ (algebraMap K ℂ).injective]),
      (aeval_map_algebraMap ℂ x G').symm.trans (hxp _ hGSpec)⟩
    rwa [totalDegree, support_map_of_injective _ (algebraMap K ℂ).injective] at g2
  obtain ⟨i, k, N, hN, hR⟩ := h A B ν _ δ D _ (quotientTranscendenceDegree p) K (restrictToFinset T' x) (stage_hypotheses_of_le hy hm) hK hδ False.elim hst
    (rank_slotPoint hT.1 hxp ((hCapacity _).1 hMinRank)) (by unfold sectionMassDefect at hlt; rw [← hT.2] at hlt; omega)
  exact ⟨e i, e k, N, hN.trans (stage_pow_bound_mono hy (Nat.pow_le_pow_right (by omega) (ex_pow_le_ex_pow hm (by omega)))), hScaled N _ _ hR.1,
    fun hSkip => minimal_witness_no_translation hFirstEst hSecondEst p hp T' hT (e i) (T'.equivFin.symm i).2 (e k) (T'.equivFin.symm k).2 N
      fun y hy => ⟨hSkip y hy, fun h' => hR.2 (he h')⟩⟩

theorem core_true_of_inputs : OperatorAnticommutators → ModularDataFromAccumulation → boundedThetaComparisonData → ExistsFrobFrameOperator → Core True := by
  intro base acc wz phi A B ν n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro δ D r v K x hy hK hδ ha hs hr hlt
  classical
  have ha := ha trivial
  have h0 : rangeTrDeg K x ≤ 0 := ModularZilberPink.ValuationLowerBound2.trdeg_le_card_of_mem_closure x (Empty.elim) fun i => ModularZilberPink.ValuationLowerBound2.mem_relAlgClosure_iff2.2 ((ha i).tower_top _)
  have e1 : ex n ≤ ex n ^ (n + 1) := Nat.le_self_pow (by omega) _
  have e2 : δ ≤ δ ^ ex n := Nat.le_self_pow (by have := one_le_ex4 n; omega) _
  have hPowLe : δ ^ ex n ≤ δ ^ ex n ^ (n + 1) := Nat.pow_le_pow_right (by omega) e1
  unfold HasLocalProductExpansion UniformPowerComparison at hs
  choose! genPoly g1 g2 hComp10 hComp11 using hs
  let indexSet := (Finset.univ.filter fun S : Finset (Fin n) => S.card = v + 1).image genPoly
  rcases base A B ν n δ D r K x indexSet hy hK hδ ha hr (by omega) (fun G hG => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hG
    exact ⟨g2 S (Finset.mem_filter.1 hS).2, hComp11 S (Finset.mem_filter.1 hS).2⟩) with
    ht | ⟨σ, T, fiberTranslationCentralizer, a, p, hT, hSetup21, hp, hacc, hj⟩
  · exact equivariant_lift_of_injective_comp Function.injective_id ht (stage_pow_bound_mono hy (e2.trans hPowLe))
  obtain ⟨k, x', J, T1, I, hk, pos, hc, hG, hMinRank⟩ := acc n K indexSet T fiberTranslationCentralizer a p (countable_and_one_le_of_fg hK).1 hp hSetup21.2.1
    (fun i hi => (hSetup21.2.2.2 i hi).1) hacc
  obtain ⟨ξ, ⟨d1, d2, d3⟩, hl, hw⟩ := wz n δ K k x' J T1 I hk pos hδ
  have sp : ∀ G : MvPolynomial (Fin n) K, aeval ξ G = 0 → aeval x G = 0 := fun G h => by
    have := hMinRank G (d1 G h)
    rw [hj, ← comp_aeval_apply] at this
    exact (map_eq_zero σ).1 this
  have hRankLe : rangeTrDeg K ξ ≤ v := trdeg_le_of_local_expansion (δ := δ) fun S hS => ⟨genPoly S, g1 S hS, g2 S hS, hComp10 S hS,
    d2 _ (g2 S hS) (hG _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩)))⟩
  by_cases hc' : ∃ i, i ∉ J ∧ ∃ b, i ≠ b ∧ ∃ N, IsModularRelated N (ξ i) (ξ b)
  · obtain ⟨i, hi, b, hNonzero, N, hN⟩ := hc'
    exact ⟨i, b, N, ((hl i b N hi hN).trans hPowLe).trans (le_stage_bound hy (countable_and_one_le_of_fg hK).2 _), modular_related_of_specialization phi sp hN,
      fun h => absurd h hNonzero⟩
  have h1 := hw Jᶜ disjoint_compl_left fun i hi b _ hNonzero N hN => hc' ⟨i, Finset.mem_compl.1 hi, b, hNonzero, N, hN⟩
  rw [Finset.card_compl, Fintype.card_fin] at h1
  have hCardLt : J.card < n := by
    obtain ⟨i, hi⟩ := pos.ne
    simpa using Finset.card_lt_univ_of_notMem (s := J) fun h => pos.ind.transcendental ⟨i, hi⟩ ((pos.mem i).1 h)
  let e : Fin J.card → Fin n := fun s => J.equivFin.symm s
  have he : Function.Injective e := Subtype.val_injective.comp J.equivFin.symm.injective
  have hMemJ : ∀ s, e s ∈ J := fun s => (J.equivFin.symm s).2
  refine equivariant_lift_of_injective_comp he (ih J.card hCardLt (δ ^ ex n) D ((J \ fiberTranslationCentralizer).image a).card (rangeTrDeg K fun i : J => ξ i) K (x ∘ e)
    (stage_hypotheses_of_le hy hCardLt.le) hK (hδ.trans e2) (fun _ i => ha _) (fun S hS => ?_) ?_ (by omega)) (stage_pow_bound_mono hy ?_)
  · rcases d3 (S.image e) with hi | ⟨G, u1, hSecondProp4, hThirdProp, u4⟩
    · have := ModularZilberPink.ValuationLowerBound2.card_le_trdeg_of_indep (fun i : J => ξ i) (fun s : S.image e => ⟨s, by
        obtain ⟨s', -, h⟩ := Finset.mem_image.1 s.2
        exact h ▸ hMemJ s'⟩) hi
      rw [Fintype.card_coe, Finset.card_image_of_injective _ he] at this
      omega
    · exact (R.boundedRelation_image_iff he).1 ⟨G, u1, hSecondProp4, hThirdProp, sp G u4⟩
  · have : Nonempty (Fin J.card) := ⟨⟨0, by omega⟩⟩
    have hc : ∀ b ∈ (J \ fiberTranslationCentralizer).image a, ∃ s : Fin J.card, e s ∉ fiberTranslationCentralizer ∧ a (e s) = b := fun b hb => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
      have : e (J.equivFin ⟨i, (Finset.mem_sdiff.1 hi).1⟩) = i := by simp [e]
      exact ⟨_, this.symm ▸ (Finset.mem_sdiff.1 hi).2, congrArg a this⟩
    choose! c c1 c2 using hc
    refine (hasModularRank_iff _ _).2 ⟨((J \ fiberTranslationCentralizer).image a).image c, Finset.card_image_le, fun i => ?_⟩
    by_cases hi : e i ∈ fiberTranslationCentralizer
    · exact Or.inl ((hSetup21.1 _).1 hi)
    have hb : a (e i) ∈ (J \ fiberTranslationCentralizer).image a := Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hMemJ i, hi⟩)
    obtain ⟨firstBound, n1⟩ := (hSetup21.2.2.2 _ (c1 _ hb)).2.2
    obtain ⟨N2, hN2⟩ := (hSetup21.2.2.2 _ hi).2.2
    rw [c2 _ hb] at n1
    exact Or.inr ⟨_, Finset.mem_image_of_mem _ hb, modular_related_trans (ModularUnlikelyIntersections.J.isogeny_symm_spec _ _ _ n1) hN2⟩
  · rw [← pow_mul, pow_succ' (ex n)]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (ex_pow_le_ex_pow hCardLt.le hCardLt))

end EffectiveModularRelations
