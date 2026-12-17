/- Reading edition
Provides countable algebraically closed coefficient fields, coefficient descent, degree
and variable preservation, transcendence basis selection and modular representative
choices, assembling them into a statement about optimal loci of prime ideals.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.C.ColumnTransferStatement
import P.AdditionalResults.G.GenericComplexPointsAndLocalJParam
import P.AdditionalResults.C.ComplexFieldAutomorphismTools
import P.AdditionalResults.M.ModularDefectInductionAndCover
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.T.TranscendenceDegreeComparisonLemmas
import P.AdditionalResults.T.TranscendenceDegreeGermLemmas
import P.AdditionalResults.A.AlgebraicMatroidTranscendenceDegree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.C

open ModularUnlikelyIntersections ModularFiniteness EffectiveZilberPink MvPolynomial
open TorusUnlikelyIntersections (rangeTrDeg)

noncomputable section

theorem exists_countable_algClosed_containing (S : Finset ℂ) : ∃ hK6 : IntermediateField ℚ ℂ, Countable hK6 ∧
    (∀ z : ℂ, IsAlgebraic hK6 z → z ∈ hK6) ∧ ∀ c ∈ S, c ∈ hK6 := by
  let K1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hK1 : Countable K1 := by
    have e : (K1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) : Set ℂ) := by
      show ((K1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ))
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ (S : Set ℂ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union S.countable_toSet)
    have h3 : ((K1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  let E : IntermediateField K1 ℂ := algebraicClosure K1 ℂ
  refine ⟨E.restrictScalars ℚ, ?_, ?_, ?_⟩
  · have h1 : {z : ℂ | IsAlgebraic K1 z}.Countable := Algebraic.countable K1 ℂ
    have h2 : ((E.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
      h1.mono fun z hz => mem_algebraicClosure_iff.mp hz
    exact h2.to_subtype
  · intro z hz
    have h1 : IsAlgebraic E z := hz
    have h2 : z ∈ algebraicClosure E ℂ := mem_algebraicClosure_iff.mpr h1
    rw [algebraicClosure.algebraicClosure_eq_bot] at h2
    obtain ⟨w, hw⟩ := IntermediateField.mem_bot.mp h2
    rw [← hw]
    exact w.2
  · intro c hc
    have h1 : c ∈ K1 := IntermediateField.subset_adjoin ℚ (S : Set ℂ) hc
    show c ∈ E
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (R := K1) (A := ℂ) ⟨c, h1⟩

theorem algebraicClosure_le_of_isAlgClosed_in {hK6 : IntermediateField ℚ ℂ} (h : ∀ z : ℂ, IsAlgebraic hK6 z → z ∈ hK6) :
    algebraicClosure ℚ ℂ ≤ hK6 := by
  intro z hz
  exact h z ((mem_algebraicClosure_iff.mp hz).tower_top _)

theorem exists_generators_of_cutOut {n δ : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : IsCutOutByThetaEquations Set.univ δ p) :
    ∃ bs : Finset (MvPolynomial (Fin n) ℂ), (∀ b ∈ bs, b ∈ p ∧ b.totalDegree ≤ δ) ∧
      p ≤ (Ideal.span (bs : Set (MvPolynomial (Fin n) ℂ))).radical := by
  classical
  set A : Set (MvPolynomial (Fin n) ℂ) :=
    {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (Set.univ : Set ℂ)} with hA
  have hfg : (Submodule.span (MvPolynomial (Fin n) ℂ) A).FG := IsNoetherian.noetherian _
  obtain ⟨bs, hBsSubset, hSpanEq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp hfg
  refine ⟨bs, fun b hb => ⟨(hBsSubset hb).1, (hBsSubset hb).2.1⟩, ?_⟩
  refine le_trans (le_of_eq h) ?_
  show (Ideal.span A).radical ≤ _
  rw [Ideal.span, hSpanEq]

theorem mem_range_map_of_coeffs_mem {n : ℕ} {hK6 : IntermediateField ℚ ℂ} {g : MvPolynomial (Fin n) ℂ}
    (h : ∀ c ∈ g.coeffs, c ∈ hK6) : g ∈ Set.range (MvPolynomial.map (algebraMap hK6 ℂ)) := by
  rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
  intro c hc
  exact ⟨⟨c, h c hc⟩, rfl⟩

theorem totalDegree_map_algebraMap {n : ℕ} {hK6 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) hK6) :
    (MvPolynomial.map (algebraMap hK6 ℂ) G).totalDegree = G.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective G (RingHom.injective (algebraMap hK6 ℂ))]

theorem vars_map_algebraMap {n : ℕ} {hK6 : IntermediateField ℚ ℂ} (G : MvPolynomial (Fin n) hK6) :
    (MvPolynomial.map (algebraMap hK6 ℂ) G).vars = G.vars :=
  MvPolynomial.vars_map_of_injective (p := G) (RingHom.injective (algebraMap hK6 ℂ))

theorem card_le_trdeg_of_indep2 {n : ℕ} {hK6 : IntermediateField ℚ ℂ} {ξ : Fin n → ℂ} {S : Finset (Fin n)}
    (h : AlgebraicIndependent hK6 (fun i : S => ξ i)) : S.card ≤ rangeTrDeg hK6 ξ := by
  have h1 : ((S.card : ℕ) : ℕ∞) ≤ ModularFiniteness.growthRate hK6 (Set.range ξ) := by
    unfold ModularFiniteness.growthRate
    calc ((S.card : ℕ) : ℕ∞) = ENat.card S := by simp
      _ ≤ (Set.range (fun i : S => ξ i)).encard := h.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid hK6 ℂ).eRk (Set.range ξ) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun i : S => ξ i), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h.to_subtype_range
  rw [← TorusUnlikelyIntersections.TranscendenceDegreeComparison.trDeg_toNat_cast] at h1
  exact_mod_cast h1

theorem isAlgebraic_of_compatible_ringHom {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ] (φ : K1 →+* K2)
    (hφ : ∀ c, algebraMap K2 ℂ (φ c) = algebraMap K1 ℂ c) {z : ℂ} (h : IsAlgebraic K1 z) :
    IsAlgebraic K2 z := by
  obtain ⟨p, hp0, hpz⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have e : (algebraMap K2 ℂ).comp φ = algebraMap K1 ℂ := RingHom.ext hφ
  rw [e, ← Polynomial.aeval_def]
  exact hpz

theorem isAlgebraic_adjoin_trans2 {hK6 : IntermediateField ℚ ℂ} {A B : Set ℂ} {a : ℂ}
    (ha : IsAlgebraic (IntermediateField.adjoin hK6 A) a) (hA : ∀ b ∈ A, IsAlgebraic (IntermediateField.adjoin hK6 B) b) :
    IsAlgebraic (IntermediateField.adjoin hK6 B) a := by
  rw [← ModularFiniteness.S.AlgebraicMatroidTrdeg.mem_closure_iff_isAlgebraic2] at ha ⊢
  have h1 : A ⊆ (AlgebraicIndependent.matroid hK6 ℂ).closure B := fun b hb =>
    (ModularFiniteness.S.AlgebraicMatroidTrdeg.mem_closure_iff_isAlgebraic2 B b).2 (hA b hb)
  exact (AlgebraicIndependent.matroid hK6 ℂ).closure_subset_closure_of_subset_closure h1 ha

theorem isAlgebraic_of_trdeg_zero2 {n : ℕ} {hK6 : IntermediateField ℚ ℂ} {x : Fin n → ℂ} (h : rangeTrDeg hK6 x = 0) (i : Fin n) :
    IsAlgebraic hK6 (x i) := by
  by_contra hi
  have h1 : AlgebraicIndependent hK6 (fun j : ({i} : Finset (Fin n)) => x j) := by
    have : Subsingleton ({i} : Finset (Fin n)) := ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
    exact (algebraicIndependent_singleton_iff ⟨i, Finset.mem_singleton_self i⟩).mpr
      (show Transcendental hK6 (x i) from hi)
  have h2 := card_le_trdeg_of_indep2 h1
  simp [h] at h2

theorem isAlgebraic_of_modular_related {n : ℕ} {hK6 : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ hK6) {x : Fin n → ℂ}
    {T1 : Finset (Fin n)} {a i : Fin n} (ha : a ∈ T1) {N : ℕ} (h : IsModularRelated N (x a) (x i)) :
    IsAlgebraic (IntermediateField.adjoin hK6 (x '' (T1 : Set (Fin n)))) (x i) := by
  have h1 := ModularFiniteness.Z.ComplexAutomorphisms2.kernel_level_algebraic_holds N (x a) (x i) h
  have hsub : ((IntermediateField.adjoin AlgNumbers {x a}).toSubfield : Set ℂ) ⊆
      (IntermediateField.adjoin hK6 (x '' (T1 : Set (Fin n)))).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_mono
    apply Set.union_subset_union
    · rintro _ ⟨c, rfl⟩
      exact ⟨⟨c, hQb c.2⟩, rfl⟩
    · rintro _ rfl
      exact ⟨a, ha, rfl⟩
  let φ : IntermediateField.adjoin AlgNumbers {x a} →+* IntermediateField.adjoin hK6 (x '' (T1 : Set (Fin n))) :=
    { toFun := fun c => ⟨c, hsub c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact isAlgebraic_of_compatible_ringHom φ (fun _ => rfl) h1

theorem exists_transcendence_basis_subset3 {n : ℕ} (hK6 : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (T1 : Finset (Fin n))
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin hK6 (x '' (T1 : Set (Fin n)))) (x i)) :
    ∃ I : Finset (Fin n), I ⊆ T1 ∧ AlgebraicIndependent hK6 (fun i : I => x i) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin hK6 (x '' (I : Set (Fin n)))) (x i)) ∧ I.card = rangeTrDeg hK6 x := by
  classical
  obtain ⟨I', hIPrimeSpec2, hIPrimeAux, hIPrimeSpec⟩ := TorusUnlikelyIntersections.TranscendenceDegreeComparison.exists_trBasis_subset hK6 ℂ T1 (fun t : T1 => x t)
  let I : Finset (Fin n) := I'.map (Function.Embedding.subtype _)
  have hImageIEqRange : x '' (I : Set (Fin n)) = Set.range (fun t : I' => x t) := by
    ext z
    simp only [I, Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  have hImageTEqRange : x '' (T1 : Set (Fin n)) = Set.range (fun t : T1 => x t) := by
    ext z
    simp
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at hi
    obtain ⟨t, _, rfl⟩ := hi
    exact t.2
  · have hf : ∀ i : I, ∃ t : I', (t : T1).1 = i.1 := fun i => by
      have h2 := i.2
      simp only [I, Finset.mem_map, Function.Embedding.coe_subtype] at h2
      obtain ⟨t, ht, he⟩ := h2
      exact ⟨⟨t, ht⟩, he⟩
    choose f hf using hf
    have hfinj : Function.Injective f := fun i j hij =>
      Subtype.ext ((hf i).symm.trans ((congrArg (fun t : I' => (t : T1).1) hij).trans (hf j)))
    have h3 := hIPrimeAux.comp f hfinj
    have e : (fun i : I => x i) = (fun t : I' => x t) ∘ f := by
      funext i
      simp only [Function.comp]
      rw [hf i]
    rw [e]
    exact h3
  · intro i
    rw [hImageIEqRange]
    refine isAlgebraic_adjoin_trans2 (h i) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hIPrimeSpec ⟨t, ht⟩
  · have hcard : I.card = I'.card := Finset.card_map _
    rw [hcard, hIPrimeSpec2]
    apply le_antisymm
    · exact EllipticZilberPink.TranscendenceDegreeAndGerms.trDeg_le_of_isAlgebraic_adjoin _ _ fun t => (isAlgebraic_algebraMap (R := IntermediateField.adjoin hK6 (Set.range x))
        (A := ℂ) ⟨x t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩)
    · exact EllipticZilberPink.TranscendenceDegreeAndGerms.trDeg_le_of_isAlgebraic_adjoin _ _ fun i => by rw [← hImageTEqRange]; exact h i

theorem exists_modular_representatives {n : ℕ} (ξ : Fin n → ℂ) (J : Finset (Fin n)) :
    ∃ S : Finset (Fin n), Disjoint S J ∧ (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ IsModularRelated N (ξ i) (ξ a)) ∧
      ∀ i, i ∉ J → i ∉ S → ∃ s ∈ S, ∃ N, IsModularRelated N (ξ s) (ξ i) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ.filter (fun i => i ∉ J)).powerset.filter
    (fun S => ∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ IsModularRelated N (ξ i) (ξ a))
  have hEmptyMemU : (∅ : Finset (Fin n)) ∈ U := by simp [U]
  obtain ⟨S, hSU, hMaximal3⟩ := Finset.exists_max_image U Finset.card ⟨∅, hEmptyMemU⟩
  simp only [U, Finset.mem_filter, Finset.mem_powerset] at hSU
  obtain ⟨hDisjoint22, hSCard⟩ := hSU
  refine ⟨S, ?_, hSCard, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi hNotMem30
    have := hDisjoint22 hi
    simp at this
    exact this hNotMem30
  · intro i hNotMem30 hiS
    by_contra hno
    push Not at hno
    have hmem : insert i S ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset (by simpa using hNotMem30) hDisjoint22, ?_⟩
      intro u hu v hV huv N hN
      rw [Finset.mem_insert] at hu hV
      rcases hu with rfl | hu <;> rcases hV with rfl | hV
      · exact huv rfl
      · exact hno v hV N (ModularUnlikelyIntersections.J.isogeny_symm_spec N _ _ hN)
      · exact hno u hu N hN
      · exact hSCard u hu v hV huv N hN
    have := hMaximal3 _ hmem
    rw [Finset.card_insert_of_notMem hiS] at this
    omega

theorem mem_zeroLocus_map_ker {n : ℕ} (hK6 : IntermediateField ℚ ℂ) (ξ : Fin n → ℂ) :
    ξ ∈ complexZeroLocus (Ideal.map (MvPolynomial.map (algebraMap hK6 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) hK6 →ₐ[hK6] ℂ))) := by
  have h : Ideal.map (MvPolynomial.map (algebraMap hK6 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) hK6 →ₐ[hK6] ℂ)) ≤
      RingHom.ker (aeval ξ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro F hF
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact RingHom.mem_ker.mp hF
  intro F hF
  exact RingHom.mem_ker.mp (h hF)

theorem optimalLociStatement_of_inputs (hB : KernelExtensionPrimeTrdeg) (hTraceLift : boundedThetaComparisonData) (hSpanAux5 : ExistsFrobFrameOperator) : EffectiveDomainAndChartBounds := by
  intro n δ p q hδ hEstimate hPairSpec
  classical
  obtain ⟨hq, hpq, hPairAux⟩ := hPairSpec
  obtain ⟨generators, hgs⟩ : q.FG := IsNoetherian.noetherian q
  obtain ⟨bs, hbs, hBsSpec⟩ := exists_generators_of_cutOut hEstimate
  let constantCoord : Fin n → ℂ := fun i => if h : ∃ c : ℂ, ∀ y ∈ complexZeroLocus q, y i = c then h.choose else 0
  have hcst : ∀ i, (∃ c : ℂ, ∀ y ∈ complexZeroLocus q, y i = c) → ∀ y ∈ complexZeroLocus q, y i = constantCoord i := by
    intro i h y hy
    simp only [constantCoord, dif_pos h]
    exact h.choose_spec y hy
  obtain ⟨hK6, hFieldAux6, hFieldSpec3, hCoeffsMem⟩ := exists_countable_algClosed_containing
    (generators.biUnion (fun g => g.coeffs) ∪ bs.biUnion (fun g => g.coeffs) ∪ Finset.univ.image constantCoord)
  have hQb : algebraicClosure ℚ ℂ ≤ hK6 := algebraicClosure_le_of_isAlgClosed_in hFieldSpec3
  have hPolysInMapRange : ∀ g ∈ generators, g ∈ Set.range (MvPolynomial.map (algebraMap hK6 ℂ)) := fun g hg =>
    mem_range_map_of_coeffs_mem fun c hc => hCoeffsMem c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨g, hg, hc⟩))
  obtain ⟨x, hxq, -, hrel⟩ := ModularFiniteness.Z.GenericPoints.exists_independent_specialization ModularFiniteness.Z.ComplexAutomorphisms2.exists_alg_indep_holds
    ModularFiniteness.Z.ComplexAutomorphisms2.embed_over_basis_holds hK6 hFieldAux6 q hq generators hgs hPolysInMapRange
  have hIdealMap : Ideal.map (MvPolynomial.map (algebraMap hK6 ℂ))
      (RingHom.ker (aeval x : MvPolynomial (Fin n) hK6 →ₐ[hK6] ℂ)) = q := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro F hF
      exact hrel F (RingHom.mem_ker.mp hF)
    · rw [← hgs, Ideal.span_le]
      intro g hg
      obtain ⟨preimagePoly, rfl⟩ := hPolysInMapRange g hg
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker]
      have h1 := hxq _ (hgs ▸ Ideal.subset_span hg)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have hDimEq : quotientTranscendenceDegree q = rangeTrDeg hK6 x := by
    have h := (hB n hK6 hFieldSpec3 x).2
    rwa [hIdealMap] at h
  let J : Finset (Fin n) := Finset.univ.filter fun i => IsAlgebraic hK6 (x i)
  have hMemJIffAlgebraic : ∀ i, i ∈ J ↔ IsAlgebraic hK6 (x i) := fun i => by simp [J]
  have hCoordInField : ∀ i, i ∈ J → ∃ c : hK6, (c : ℂ) = x i := fun i hi =>
    ⟨⟨x i, hFieldSpec3 _ ((hMemJIffAlgebraic i).mp hi)⟩, rfl⟩
  have hCoordFixedOnQ2 : ∀ i ∈ J, ∀ y ∈ complexZeroLocus q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := hCoordInField i hi
    have h1 : MvPolynomial.map (algebraMap hK6 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
    have h2 := hy _ h1
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  have hCoordNonconstant : ∀ i, i ∉ J → ¬ ∃ c : ℂ, ∀ y ∈ complexZeroLocus q, y i = c := by
    intro i hi h
    apply hi
    rw [hMemJIffAlgebraic, hcst i h x hxq]
    have h2 : constantCoord i ∈ hK6 := hCoeffsMem _ (by simp)
    exact isAlgebraic_algebraMap (R := hK6) (A := ℂ) ⟨constantCoord i, h2⟩
  have hRankSetNonempty : {r : ℕ | hasModularCoordinateCover (complexZeroLocus q) r}.Nonempty :=
    ⟨n, Finset.univ, by simp, fun i => Or.inr ⟨i, Finset.mem_univ _, 1, fun y _ => ModularFiniteness.Z.ExplicitBoundsAndTwoVarietyInputs.isModularRelated_one_refl _⟩⟩
  obtain ⟨T1, hCardTLe, hTCovers⟩ := Nat.sInf_mem hRankSetNonempty
  have hRelatedToT : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, IsModularRelated N (x i) (x a) := by
    intro i hi
    rcases hTCovers i with h | ⟨a, ha, N, hN⟩
    · exact absurd h (hCoordNonconstant i hi)
    · exact ⟨a, ha, N, ModularUnlikelyIntersections.J.isogeny_symm_spec N _ _ (hN x hxq)⟩
  have hAlgOverAdjoin : ∀ i, IsAlgebraic (IntermediateField.adjoin hK6 (x '' (T1 : Set (Fin n)))) (x i) := by
    intro i
    by_cases hi : i ∈ J
    · exact ((hMemJIffAlgebraic i).mp hi).tower_top _
    · obtain ⟨a, ha, N, hN⟩ := hRelatedToT i hi
      exact isAlgebraic_of_modular_related hQb ha (ModularUnlikelyIntersections.J.isogeny_symm_spec N _ _ hN)
  obtain ⟨I, hISubset, hIIndependent, hIdealSpec2, hCardI⟩ := exists_transcendence_basis_subset3 hK6 x T1 hAlgOverAdjoin
  by_cases hPowDvdPow : quotientTranscendenceDegree q = 0
  · have hAllMemJ : ∀ i, i ∈ J := fun i => (hMemJIffAlgebraic i).mpr (isAlgebraic_of_trdeg_zero2 (hDimEq ▸ hPowDvdPow) i)
    refine ⟨?_, ?_⟩
    · intro S hS
      rw [hPowDvdPow] at hS
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      obtain ⟨c, hc⟩ := hCoordInField i (hAllMemJ i)
      have h1 : MvPolynomial.map (algebraMap hK6 ℂ) (X i - C c) ∈ q := hrel _ (by simp [hc])
      refine ⟨MvPolynomial.map (algebraMap hK6 ℂ) (X i - C c), h1, ?_, ?_, ?_, fun _ => trivial⟩
      · intro h0
        have h2 := congrArg (MvPolynomial.eval (fun _ => (c : ℂ) + 1)) h0
        simp at h2
      · rw [totalDegree_map_algebraMap]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
          exact Nat.one_le_pow _ _ (by omega)
        · rw [MvPolynomial.totalDegree_C]
          exact Nat.zero_le _
      · rw [vars_map_algebraMap]
        intro j hj
        have h2 : j ∈ (X i : MvPolynomial (Fin n) hK6).vars ∪ (C c : MvPolynomial (Fin n) hK6).vars :=
          MvPolynomial.vars_sub_subset (X i) hj
        simp [MvPolynomial.vars_X, MvPolynomial.vars_C] at h2
        simpa using h2
    · rintro i k N ⟨theta_mem_projective_cone, hy1, y2, hy2, hNonzero⟩ -
      exact absurd ((hCoordFixedOnQ2 i (hAllMemJ i) theta_mem_projective_cone hy1).trans (hCoordFixedOnQ2 i (hAllMemJ i) y2 hy2).symm) hNonzero
  have hINonempty : I.Nonempty := by
    rw [← Finset.card_pos, hCardI, ← hDimEq]
    exact Nat.pos_of_ne_zero hPowDvdPow
  have hpos : SlotIndex hK6 x J T1 I :=
    { left_independent_input_proof := hFieldAux6, hDegBound7 := hQb, mem := hMemJIffAlgebraic, sub := hISubset, ne := hINonempty, ind := hIIndependent, alg := hIdealSpec2, exists_consistency_pow := hRelatedToT }
  obtain ⟨ξ, hD, hXiRelation, hXiBound⟩ := hTraceLift n δ hK6 hK6 x J T1 I le_rfl hpos hδ
  obtain ⟨hQp, hQDimEq⟩ := hB n hK6 hFieldSpec3 ξ
  set Q := Ideal.map (MvPolynomial.map (algebraMap hK6 ℂ))
    (RingHom.ker (aeval ξ : MvPolynomial (Fin n) hK6 →ₐ[hK6] ℂ)) with hQDef
  have hXiMemQ2 : ξ ∈ complexZeroLocus Q := mem_zeroLocus_map_ker hK6 ξ
  have hMapMemQOfEvalZero : ∀ F : MvPolynomial (Fin n) hK6, aeval ξ F = 0 → MvPolynomial.map (algebraMap hK6 ℂ) F ∈ Q :=
    fun F hF => Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hF)
  have hQq : Q ≤ q := by
    rw [hQDef, Ideal.map_le_iff_le_comap]
    intro F hF
    exact hrel F (hD.1 F (RingHom.mem_ker.mp hF))
  have hpQ : p ≤ Q := by
    refine hBsSpec.trans ((Ideal.radical_mono ?_).trans hQp.isRadical.radical.le)
    rw [Ideal.span_le]
    intro b hb
    have hBInMapRange : b ∈ Set.range (MvPolynomial.map (algebraMap hK6 ℂ)) := mem_range_map_of_coeffs_mem fun c hc => hCoeffsMem c (by
      simp only [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inr ⟨b, hb, hc⟩))
    obtain ⟨polyPreimage, rfl⟩ := hBInMapRange
    apply hMapMemQOfEvalZero
    refine hD.2.1 polyPreimage ?_ ?_
    · rw [← totalDegree_map_algebraMap]
      exact (hbs _ hb).2
    · have h1 := hxq _ (hpq (hbs _ hb).1)
      rwa [MvPolynomial.aeval_map_algebraMap] at h1
  have hAevalZeroMem : ∀ F : MvPolynomial (Fin n) AlgNumbers, aeval ξ F = 0 → MvPolynomial.map (algebraMap AlgNumbers ℂ) F ∈ Q := by
    intro F hF
    have h1 := hMapMemQOfEvalZero (MvPolynomial.map (IntermediateField.inclusion hQb : _ →+* hK6) F)
      (by rw [ModularFiniteness.Z.GenericPoints.aeval_map_inclusion hQb]; exact hF)
    rwa [ModularFiniteness.Z.GenericPoints.map_map_inclusion] at h1
  have hCoordFixedOnQ : ∀ i ∈ J, ∀ y ∈ complexZeroLocus Q, y i = x i := by
    intro i hi y hy
    obtain ⟨c, hc⟩ := hCoordInField i hi
    have h0 : aeval ξ (X i - C c : MvPolynomial (Fin n) hK6) = 0 := by
      refine hD.2.1 _ ?_ (by simp [hc])
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_X]
        omega
      · rw [MvPolynomial.totalDegree_C]
        omega
    have h2 := hy _ (hMapMemQOfEvalZero _ h0)
    simp at h2
    rw [← hc]
    exact sub_eq_zero.mp h2
  obtain ⟨S, hDisjoint22, hSCard, hMaximal3⟩ := exists_modular_representatives ξ J
  have hSCoversQ : hasModularCoordinateCover (complexZeroLocus Q) S.card := by
    refine ⟨S, le_rfl, fun i => ?_⟩
    by_cases hi : i ∈ J
    · exact Or.inl ⟨x i, fun y hy => hCoordFixedOnQ i hi y hy⟩
    · by_cases hiS : i ∈ S
      · exact Or.inr ⟨i, hiS, 1, fun y _ => ModularFiniteness.Z.ExplicitBoundsAndTwoVarietyInputs.isModularRelated_one_refl _⟩
      · obtain ⟨s, hs, N, hN⟩ := hMaximal3 i hi hiS
        exact Or.inr ⟨s, hs, N, fun y hy => ModularFiniteness.Z.GenericPoints.modular_relation_of_generic_point Q ξ hAevalZeroMem N s i hN y hy⟩
  have hSBound := hXiBound S hDisjoint22 hSCard
  have hgd : modularCoordinateDefect Q ≤ modularCoordinateDefect q := by
    have h1 : sInf {r : ℕ | hasModularCoordinateCover (complexZeroLocus Q) r} ≤ S.card := Nat.sInf_le hSCoversQ
    unfold modularCoordinateDefect
    rw [hQDimEq, hDimEq, ← hCardI]
    omega
  have hQEq : Q = q := by
    by_contra hNonzero
    have h1 := hPairAux Q hQp hpQ (lt_of_le_of_ne hQq hNonzero)
    exact absurd (lt_of_lt_of_le h1 hgd) (lt_irrefl _)
  have hDimEqXi : quotientTranscendenceDegree q = rangeTrDeg hK6 ξ := hQEq ▸ hQDimEq
  refine ⟨?_, ?_⟩
  · intro S' hS'
    rcases hD.2.2 S' with hFirstCase | ⟨G, hGNeZero2, hGDeg, hGIrred, hGSpec19⟩
    · have h1 := card_le_trdeg_of_indep2 hFirstCase
      omega
    · refine ⟨MvPolynomial.map (algebraMap hK6 ℂ) G, hQEq ▸ hMapMemQOfEvalZero G hGSpec19, ?_, ?_, ?_, fun _ => trivial⟩
      · exact fun h0 => hGNeZero2 (MvPolynomial.map_injective _ (RingHom.injective (algebraMap hK6 ℂ))
          (h0.trans (map_zero _).symm))
      · rw [totalDegree_map_algebraMap]
        exact hGDeg
      · rw [vars_map_algebraMap]
        intro i hi
        exact hGIrred i hi
  · rintro i k N ⟨theta_mem_projective_cone, hy1, y2, hy2, hNonzero⟩ hN
    have hNotMem30 : i ∉ J := fun hi => hNonzero ((hCoordFixedOnQ2 i hi theta_mem_projective_cone hy1).trans (hCoordFixedOnQ2 i hi y2 hy2).symm)
    have hXiMemQ : ξ ∈ complexZeroLocus q := hQEq ▸ hXiMemQ2
    exact hXiRelation i k N hNotMem30 (hN ξ hXiMemQ)

end

end EffectiveModularRelations.C
