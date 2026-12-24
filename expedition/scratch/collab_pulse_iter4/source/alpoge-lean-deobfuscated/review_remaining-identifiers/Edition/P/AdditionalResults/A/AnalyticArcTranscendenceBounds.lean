/- Reading edition
Develops transcendence degree facts for ultrapower germs and fraction fields of analytic
functions on the unit interval, then combines Möbius closure lemmas and j function
analyticity to bound coordinate transcendence along analytic arcs.
-/

import Mathlib
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.D.DifferentialFrameDefinitions
import P.AdditionalResults.J.JFunctionModularRelationSpecs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.Z.ArcTranscendence

open ModularUnlikelyIntersections (IsModularRelated IsCM2 AlgNumbers)

noncomputable section

abbrev germAlgebra3 (K0 : IntermediateField ℚ ℂ) : Algebra K0 (Germs ℂ) :=
  (constGerm.comp (algebraMap K0 ℂ)).toAlgebra

theorem germTrdeg_eq (K0 : IntermediateField ℚ ℂ) (s : Set (Germs ℂ)) :
    germTrdeg K0 s = @ModularFiniteness.growthRate K0 (Germs ℂ) _ _ (germAlgebra3 K0) s := rfl

theorem aeval_germPoint {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    @MvPolynomial.aeval K0 (Germs ℂ) (Fin n) _ _ (germAlgebra3 K0) (germPoint x) F =
      ((fun m => MvPolynomial.aeval (x m) F : ℕ → ℂ) : Germs ℂ) := by
  letI : Algebra K0 (Germs ℂ) := germAlgebra3 K0
  induction F using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

theorem coe_germ_eq_zero_iff (f : ℕ → ℂ) : ((f : Germs ℂ) = 0) ↔ ∀ᶠ m in hyp, f m = 0 :=
  Filter.Germ.coe_eq

theorem germTrdeg_eq_of_ideal_eq (hFieldStep : ModularFiniteness.S.TrdegInvariantUnderRelations) {n : ℕ} (K0 : IntermediateField ℚ ℂ)
    (x y : ℕ → Fin n → ℂ) (h : eventualVanishingIdeal K0 x = eventualVanishingIdeal K0 y) :
    germTrdeg K0 (Set.range (germPoint x)) = germTrdeg K0 (Set.range (germPoint y)) := by
  rw [germTrdeg_eq, germTrdeg_eq]
  letI : Algebra K0 (Germs ℂ) := germAlgebra3 K0
  have hxy : ∀ p : MvPolynomial (Fin n) K0,
      MvPolynomial.aeval (germPoint x) p = 0 ↔ MvPolynomial.aeval (germPoint y) p = 0 := by
    intro p
    rw [aeval_germPoint, aeval_germPoint, coe_germ_eq_zero_iff, coe_germ_eq_zero_iff]
    exact Set.ext_iff.1 h p
  have := hFieldStep K0 (Germs ℂ) (Germs ℂ) (Fin n) (germPoint x) (germPoint y) hxy Set.univ
  rwa [Set.image_univ, Set.image_univ] at this

theorem exists_eventually_eq {β : Type} [Finite β] (f : ℕ → β) : ∃ b, ∀ᶠ m in hyp, f m = b := by
  by_contra h
  have h' : ∀ b, ∀ᶠ m in hyp, f m ≠ b := fun b =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hb => h ⟨b, hb⟩)
  obtain ⟨m, hm⟩ := (Filter.eventually_all.2 h').exists
  exact hm (f m) rfl

theorem countable_adjoin {F : Type} [Field F] [Algebra F ℂ] [Countable F] (S : Set ℂ)
    (hS : S.Countable) : Countable (IntermediateField.adjoin F S) := by
  have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap F ℂ) ∪ S)
  have h2 : Cardinal.mk ↥(Set.range (algebraMap F ℂ) ∪ S) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 ((Set.countable_range _).union hS).to_subtype
  have h3 := Cardinal.mk_le_aleph0_iff.1 (h1.trans (max_le h2 le_rfl))
  exact h3

theorem trdeg_add_encard_le {C C' F : Type} [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F]
    [Algebra C F] [IsScalarTower C C' F] (A B : Set F)
    (hB : AlgebraicIndependent C ((↑) : B → F)) (hBA : B ⊆ A)
    (hRangeSubset7 : B ⊆ Set.range (algebraMap C' F)) :
    ModularFiniteness.growthRate C' A + B.encard ≤ ModularFiniteness.growthRate C A := by
  obtain ⟨J, hIndexJ⟩ := (AlgebraicIndependent.matroid C' F).exists_isBasis' A
  have hJi : AlgebraicIndependent C' ((↑) : J → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hIndexJ.indep
  have hU := hB.sumElim_of_tower (by rw [Subtype.range_coe]; exact hRangeSubset7) hJi
  have hrange : Set.range (Sum.elim ((↑) : J → F) ((↑) : B → F)) = J ∪ B := by
    rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  have hdisj : Disjoint J B := by
    rw [Set.disjoint_left]
    intro z hzJ hZMemB
    exact Sum.inl_ne_inr (hU.injective (show Sum.elim ((↑) : J → F) ((↑) : B → F)
      (Sum.inl ⟨z, hzJ⟩) = Sum.elim ((↑) : J → F) ((↑) : B → F) (Sum.inr ⟨z, hZMemB⟩) from rfl))
  have hind : (AlgebraicIndependent.matroid C F).Indep (J ∪ B) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hU.to_subtype_range' hrange
  have h1 := hind.encard_le_eRk_of_subset (Set.union_subset hIndexJ.subset hBA)
  rw [Set.encard_union_eq hdisj, hIndexJ.encard_eq_eRk] at h1
  exact h1

theorem isAlgebraic_of_trdeg_zero {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F)
    (h : ModularFiniteness.growthRate C A = 0) (a : F) (ha : a ∈ A) : IsAlgebraic C a := by
  by_contra hna
  have hind : (AlgebraicIndependent.matroid C F).Indep {a} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact algebraicIndependent_unique_type_iff.mpr hna
  have h1 := hind.encard_le_eRk_of_subset (Set.singleton_subset_iff.2 ha)
  rw [Set.encard_singleton] at h1
  have h2 : (1 : ℕ∞) ≤ 0 := h1.trans h.le
  exact absurd h2 (by norm_num)

theorem trdeg_image_le (K0 : IntermediateField ℚ ℂ) (σ : ℂ →ₐ[K0] ℂ) (s : Set ℂ) :
    ModularFiniteness.growthRate K0 (σ '' s) ≤ ModularFiniteness.growthRate K0 s := by
  have hinj : Function.Injective σ := σ.toRingHom.injective
  obtain ⟨J, hIndexJ⟩ := (AlgebraicIndependent.matroid K0 ℂ).exists_isBasis' (σ '' s)
  have hImageInterEqJ : σ '' (s ∩ σ ⁻¹' J) = J := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩
      exact hy
    · intro hz
      obtain ⟨y, hy, rfl⟩ := hIndexJ.subset hz
      exact ⟨y, ⟨hy, hz⟩, rfl⟩
  have hJi : AlgebraicIndependent K0 ((↑) : J → ℂ) :=
    AlgebraicIndependent.matroid_indep_iff.mp hIndexJ.indep
  rw [← hImageInterEqJ] at hJi
  have h1 : AlgebraicIndependent K0 (fun y : ↥(s ∩ σ ⁻¹' J) => σ (y : ℂ)) :=
    (algebraicIndependent_image hinj.injOn).2 hJi
  have h2 : AlgebraicIndependent K0 ((↑) : ↥(s ∩ σ ⁻¹' J) → ℂ) :=
    AlgebraicIndependent.of_comp σ h1
  have h3 : (AlgebraicIndependent.matroid K0 ℂ).Indep (s ∩ σ ⁻¹' J) :=
    AlgebraicIndependent.matroid_indep_iff.mpr h2
  show (AlgebraicIndependent.matroid K0 ℂ).eRk (σ '' s) ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk s
  rw [← hIndexJ.encard_eq_eRk, ← hImageInterEqJ, hinj.encard_image]
  exact h3.encard_le_eRk_of_subset Set.inter_subset_left

theorem algIndep_of_isBasis {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    AlgebraicIndependent K0 (fun i : I => y i) := by
  have h := hb.indep
  rw [Matroid.comap_indep_iff] at h
  exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)

theorem trdeg_range_eq_basis_encard {K0 : IntermediateField ℚ ℂ} {n : ℕ} {y : Fin n → ℂ} {I : Set (Fin n)}
    (hb : ((AlgebraicIndependent.matroid K0 ℂ).comap y).IsBasis' I Set.univ) :
    ModularFiniteness.growthRate K0 (Set.range y) = I.encard := by
  rw [hb.encard_eq_eRk, Matroid.eRk_comap, Set.image_univ]
  rfl

theorem exists_automorphism_extending (hAux41 : EmbedOverTranscendenceBasis) (outerBound : torsionPairBound) (K0 : IntermediateField ℚ ℂ) [Countable K0]
    {n : ℕ} (y : Fin n → ℂ) (I : Set (Fin n)) (hI : AlgebraicIndependent K0 (fun i : I => y i))
    (t : I → ℂ) (ht : AlgebraicIndependent K0 t) :
    ∃ σ : ℂ →ₐ[K0] ℂ, ∀ i : I, σ (y i) = t i := by
  let L : IntermediateField K0 ℂ := IntermediateField.adjoin K0 (y '' I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let b : Fin (Nat.card I) → L := fun j =>
    ⟨y (e.symm j), IntermediateField.subset_adjoin K0 _ ⟨_, (e.symm j).2, rfl⟩⟩
  have hb : AlgebraicIndependent K0 b :=
    AlgebraicIndependent.of_comp L.val (hI.comp e.symm e.symm.injective)
  have hrange : L.val '' Set.range b = y '' I := by
    ext z
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨e.symm j, (e.symm j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨b (e ⟨i, hi⟩), ⟨_, rfl⟩, ?_⟩
      show y ((e.symm (e ⟨i, hi⟩)) : Fin n) = y i
      rw [Equiv.symm_apply_apply]
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K0 (Set.range b)) L := by
    constructor
    intro a
    have ha : (a : ℂ) ∈ (IntermediateField.adjoin K0 (Set.range b)).map L.val := by
      rw [IntermediateField.adjoin_map, hrange]
      exact a.2
    obtain ⟨c, hc, hca⟩ := ha
    have hCEqA : c = a := Subtype.ext hca
    rw [← hCEqA]
    exact isAlgebraic_algebraMap (⟨c, hc⟩ : IntermediateField.adjoin K0 (Set.range b))
  have hL : Countable L := by
    have h := countable_adjoin (F := K0) (y '' I) ((Set.toFinite _).image y).countable
    exact h
  obtain ⟨ι, hι⟩ := hAux41 K0 L (Nat.card I) b hb halg (t ∘ e.symm) (ht.comp e.symm e.symm.injective)
  obtain ⟨σ, -, hσ, -⟩ := outerBound K0 L hL ι
  let σ' : ℂ →ₐ[K0] ℂ :=
    { σ with
      commutes' := fun c => by
        have h1 := hσ (algebraMap K0 L c)
        rw [ι.commutes] at h1
        exact h1 }
  refine ⟨σ', fun i => ?_⟩
  have h2 := hσ (b (e i))
  rw [hι (e i)] at h2
  have h3 : ((b (e i) : L) : ℂ) = y i := by
    show y ((e.symm (e i)) : Fin n) = y i
    rw [Equiv.symm_apply_apply]
  rw [h3] at h2
  show σ (y i) = t i
  rw [h2]
  show t (e.symm (e i)) = t i
  rw [Equiv.symm_apply_apply]

theorem adjoint_pairs_holds (hFieldStep : ModularFiniteness.S.TrdegInvariantUnderRelations) (hTuple : ExistsAlgIndepOverCountable) (hAux41 : EmbedOverTranscendenceBasis) (outerBound : torsionPairBound) (hCube3 : ConjugationInvariance) : AdjointPairs := by
  intro n hAlg K0 hFG x r w hC
  obtain ⟨S, hS⟩ := hFG
  have hKZeroCountable : Countable K0 := by
    rw [← hS]
    exact countable_adjoin _ S.countable_toSet
  have hBasisExists : ∀ m, ∃ I : Set (Fin n),
      ((AlgebraicIndependent.matroid K0 ℂ).comap (x m)).IsBasis' I Set.univ :=
    fun m => Matroid.exists_isBasis' _ _
  choose bas hBasisExists using hBasisExists
  obtain ⟨I, hI⟩ := exists_eventually_eq bas
  obtain ⟨tt, hMapEq50⟩ := hTuple K0 hKZeroCountable (Nat.card I)
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  let t : I → ℂ := tt ∘ e
  have ht : AlgebraicIndependent K0 t := hMapEq50.comp e e.injective
  have hSigmaExists : ∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, bas m = I → ∀ i : I, σ (x m i) = t i := by
    intro m
    by_cases hm : bas m = I
    · have hb := hBasisExists m
      rw [hm] at hb
      obtain ⟨σ, hσ⟩ := exists_automorphism_extending hAux41 outerBound K0 (x m) I (algIndep_of_isBasis hb) t ht
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨AlgHom.id K0 ℂ, fun h => absurd h hm⟩
  choose σ hσ using hSigmaExists
  obtain ⟨hC', hBindEq⟩ := hCube3 n K0 x r w σ
  have hC'' := hC' hC
  let x' : ℕ → Fin n → ℂ := fun m i => σ m (x m i)
  let adjoinField : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((S : Set ℂ) ∪ Set.range t)
  have hle : K0 ≤ adjoinField := by
    rw [← hS]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have hAdjoinFG : adjoinField.FG := by
    refine ⟨S ∪ (Set.finite_range t).toFinset, ?_⟩
    simp only [adjoinField, Finset.coe_union, Set.Finite.coe_toFinset]
  letI : Algebra K0 adjoinField := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower K0 adjoinField ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hTMemAdjoin : ∀ i : I, t i ∈ adjoinField := fun i =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have hRangeTSubset : Set.range t ⊆ Set.range (algebraMap adjoinField ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, hTMemAdjoin i⟩, rfl⟩
  have hBt : AlgebraicIndependent K0 ((↑) : Set.range t → ℂ) := ht.to_subtype_range
  have hTInjective : Function.Injective t := ht.injective
  have hRangeCard : (Set.range t).encard = I.encard := by
    rw [← Set.image_univ, hTInjective.encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  have hIfin : I.encard ≠ ⊤ := (Set.toFinite I).encard_lt_top.ne
  have halg : ∀ᶠ m in hyp, ∀ i, IsAlgebraic adjoinField (x' m i) := by
    filter_upwards [hI] with m hm
    intro i
    apply isAlgebraic_of_trdeg_zero (Set.range (x' m)) _ _ ⟨i, rfl⟩
    have hsub : Set.range t ⊆ Set.range (x' m) := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j, hσ m hm j⟩
    have h1 := trdeg_add_encard_le (C := K0) (C' := adjoinField) (Set.range (x' m)) (Set.range t) hBt hsub hRangeTSubset
    have hb := hBasisExists m
    rw [hm] at hb
    have h2 : ModularFiniteness.growthRate K0 (Set.range (x' m)) ≤ I.encard := by
      have hr : Set.range (x' m) = σ m '' Set.range (x m) := (Set.range_comp _ _)
      rw [hr, ← trdeg_range_eq_basis_encard hb]
      exact trdeg_image_le K0 (σ m) _
    rw [hRangeCard] at h1
    have h3 := h1.trans h2
    generalize ModularFiniteness.growthRate adjoinField (Set.range (x' m)) = a at h3 ⊢
    generalize I.encard = k at h3 hIfin
    induction a using ENat.recTopCoe with
    | top => rw [top_add] at h3; exact (hIfin (top_le_iff.1 h3)).elim
    | coe a =>
      induction k using ENat.recTopCoe with
      | top => exact absurd rfl hIfin
      | coe k =>
        norm_cast at h3 ⊢
        omega
  have hAdjoinCondition : isGenericRankSequence adjoinField x' r 0 :=
    ⟨by filter_upwards [hC''.1] with m hm; exact ⟨hm.1, by simp⟩, hC''.2⟩
  have hAlgResult := hAlg adjoinField hAdjoinFG x' r hAdjoinCondition halg
  have hrk := germTrdeg_eq_of_ideal_eq hFieldStep K0 x' x hBindEq
  rw [← hrk]
  rw [germTrdeg_eq] at hAlgResult ⊢
  letI iK : Algebra K0 (Germs ℂ) := germAlgebra3 K0
  letI iK' : Algebra adjoinField (Germs ℂ) := germAlgebra3 adjoinField
  have hScalarTower := @IsScalarTower.of_algebraMap_eq K0 adjoinField (Germs ℂ) _ _ _ _ (germAlgebra3 adjoinField) (germAlgebra3 K0)
    (fun _ => rfl)
  let complexAlgHom : ℂ →ₐ[K0] Germs ℂ := { constGerm with commutes' := fun _ => rfl }
  have hWidthInj : Function.Injective complexAlgHom := complexAlgHom.toRingHom.injective
  have hBs : AlgebraicIndependent K0 ((↑) : Set.range (complexAlgHom ∘ t) → Germs ℂ) :=
    (ht.map' hWidthInj).to_subtype_range
  have hBA : Set.range (complexAlgHom ∘ t) ⊆ Set.range (germPoint x') := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    show (Filter.Germ.ofFun (fun m => x' m i) : Germs ℂ) = (((fun _ => t i) : ℕ → ℂ) : Germs ℂ)
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hI] with m hm
    exact hσ m hm i
  have hRangeSubset7 : Set.range (complexAlgHom ∘ t) ⊆ Set.range (algebraMap adjoinField (Germs ℂ)) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨t i, hTMemAdjoin i⟩, rfl⟩
  have hTowerAux := @trdeg_add_encard_le K0 adjoinField (Germs ℂ) _ _ _ _ (germAlgebra3 adjoinField) (germAlgebra3 K0) hScalarTower
    (Set.range (germPoint x')) _ hBs hBA hRangeSubset7
  have hCompCard : (Set.range (complexAlgHom ∘ t)).encard = I.encard := by
    rw [← Set.image_univ, (hWidthInj.comp hTInjective).encard_image, Set.encard_univ, ENat.card_coe_set_eq]
  rw [hCompCard] at hTowerAux
  have hw : (w : ℕ∞) ≤ I.encard := by
    obtain ⟨m, hm1, hConditionAtM⟩ := (hI.and hC.1).exists
    have hb := hBasisExists m
    rw [hm1] at hb
    rw [← trdeg_range_eq_basis_encard hb]
    exact hConditionAtM.2
  calc ((n : ℕ) : ℕ∞) + w ≤ (r + ModularFiniteness.growthRate adjoinField (Set.range (germPoint x'))) + I.encard :=
        add_le_add hAlgResult hw
    _ = r + (ModularFiniteness.growthRate adjoinField (Set.range (germPoint x')) + I.encard) := add_assoc _ _ _
    _ ≤ r + ModularFiniteness.growthRate K0 (Set.range (germPoint x')) := add_le_add le_rfl hTowerAux

open Filter Topology

def evalAt3 (s : OpenUnitInterval) : EntrywiseAnalyticAt →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : OpenUnitInterval => ℂ) s).comp EntrywiseAnalyticAt.val

theorem evalAt_apply2 (s : OpenUnitInterval) (f : EntrywiseAnalyticAt) : evalAt3 s f = (f : OpenUnitInterval → ℂ) s := rfl

theorem analytic_eq_zero_iff (f : EntrywiseAnalyticAt) : f = 0 ↔ ∀ s, (f : OpenUnitInterval → ℂ) s = 0 := by
  constructor
  · rintro rfl s
    rfl
  · intro h
    exact Subtype.ext (funext h)

theorem aeval_apply_eq_eval4 {σ : Type} (f : σ → EntrywiseAnalyticAt) (H : MvPolynomial σ ℂ) (s : OpenUnitInterval) :
    (MvPolynomial.aeval f H : OpenUnitInterval → ℂ) s = MvPolynomial.eval (fun j => (f j : OpenUnitInterval → ℂ) s) H := by
  have h := MvPolynomial.comp_aeval_apply f (evalAt3 s) H
  rw [evalAt_apply2] at h
  rw [h]
  rfl

theorem aeval_algebraMap_fractionRing [IsDomain EntrywiseAnalyticAt] {σ : Type} (f : σ → EntrywiseAnalyticAt) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (f j)) H =
      algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (MvPolynomial.aeval f H) :=
  (MvPolynomial.comp_aeval_apply f (IsScalarTower.toAlgHom ℂ EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)) H).symm

theorem aeval_fractionRing_eq_zero_iff [IsDomain EntrywiseAnalyticAt] {σ : Type} (f : σ → EntrywiseAnalyticAt) (H : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (fun j => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (f j)) H = 0 ↔
      ∀ s : OpenUnitInterval, MvPolynomial.eval (fun j => (f j : OpenUnitInterval → ℂ) s) H = 0 := by
  rw [aeval_algebraMap_fractionRing, map_eq_zero_iff _ (IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)), analytic_eq_zero_iff]
  simp only [aeval_apply_eq_eval4]

theorem fin_two_eq_vec {β : Type} (u v : β) (f : Fin 2 → β) (hf0 : f 0 = u) (hf1 : f 1 = v) :
    f = ![u, v] := by
  funext j
  fin_cases j
  · exact hf0
  · exact hf1

theorem aeval_pair_eq_zero_iff [IsDomain EntrywiseAnalyticAt] (f1 f2 : EntrywiseAnalyticAt) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval ![algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f1, algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f2] H = 0 ↔
      ∀ s : OpenUnitInterval, MvPolynomial.eval ![(f1 : OpenUnitInterval → ℂ) s, (f2 : OpenUnitInterval → ℂ) s] H = 0 := by
  have h := aeval_fractionRing_eq_zero_iff ![f1, f2] H
  have e1 : (fun j => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (![f1, f2] j)) =
      ![algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f1, algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f2] :=
    fin_two_eq_vec _ _ _ rfl rfl
  rw [e1] at h
  rw [h]
  refine forall_congr' fun s => ?_
  have e2 : (fun j => ((![f1, f2] j : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) s) = ![(f1 : OpenUnitInterval → ℂ) s, (f2 : OpenUnitInterval → ℂ) s] :=
    fin_two_eq_vec _ _ _ rfl rfl
  rw [e2]

theorem mem_analyticAlgebra_of_analyticOn (f : ℝ → ℂ) (hf : AnalyticOnNhd ℝ f (Set.Ioo 0 1)) :
    (fun s : OpenUnitInterval => f s) ∈ EntrywiseAnalyticAt := by
  show ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : OpenUnitInterval, (fun s : OpenUnitInterval => f s) t = F t
  exact ⟨f, hf, fun _ => rfl⟩

theorem j_eq_of_im_pos {w : ℂ} (hw : 0 < w.im) : ModularFiniteness.jComplex w = ModularUnlikelyIntersections.jComplex w := by
  unfold ModularFiniteness.jComplex ModularUnlikelyIntersections.jComplex
  rw [dif_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem j_eq_scaled {w : ℂ} (hw : 0 < w.im) : ModularFiniteness.jComplex w = ModularUnlikelyIntersections.jScaled ⟨w, hw⟩ := by
  unfold ModularFiniteness.jComplex
  rw [dif_pos hw]

theorem modularRelated_one_self {w : ℂ} (hw : 0 < w.im) : IsModularRelated 1 (ModularFiniteness.jComplex w) (ModularFiniteness.jComplex w) := by
  rw [j_eq_scaled hw]
  exact ModularUnlikelyIntersections.isModularRelated_one_self _

theorem analyticAt_j (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ ModularFiniteness.jComplex w := by
  have hopen : IsOpen ModularUnlikelyIntersections.upperHalf := by
    show IsOpen {u : ℂ | 0 < u.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hmem : ModularUnlikelyIntersections.upperHalf ∈ 𝓝 w := hopen.mem_nhds hw
  have h1 : AnalyticAt ℂ ModularUnlikelyIntersections.jComplex w := hJ1.1.1.analyticAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with u hu
  exact (j_eq_of_im_pos hu).symm

theorem analyticAt_j_comp (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) (f : ℝ → ℂ) (t : ℝ) (hf : AnalyticAt ℝ f t)
    (hw : 0 < (f t).im) : AnalyticAt ℝ (fun s => ModularFiniteness.jComplex (f s)) t :=
  ((analyticAt_j hJ1 hw).restrictScalars (𝕜 := ℝ)).comp hf

theorem continuousOn_j_comp (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) (f : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hImPos6 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (f t).im) :
    ContinuousOn (fun t => ModularFiniteness.jComplex (f t)) (Set.Icc 0 1) :=
  fun t ht => ((analyticAt_j hJ1 (hImPos6 t ht)).continuousAt).comp_continuousWithinAt (hf t ht)

theorem eqOn_Icc_of_eqOn_Ioo {f g : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t :=
  Set.EqOn.of_subset_closure h hf hg Set.Ioo_subset_Icc_self
    (closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm.subset

theorem continuous_evalEval (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => p.evalEval z.1 z.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => (Polynomial.monomial n a).evalEval z.1 z.2) =
        fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [Polynomial.evalEval, Polynomial.eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem modularRelated_closure_Icc (hModularJ : ModularUnlikelyIntersections.J.ModularPolynomialExists) (N : ℕ) (f g : ℝ → ℂ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1)) (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, IsModularRelated N (f t) (g t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, IsModularRelated N (f t) (g t) := by
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (h (1 / 2) ⟨by norm_num, by norm_num⟩) (ModularUnlikelyIntersections.not_isModularRelated_zero _ _)
    · exact h0
  obtain ⟨Φ, -, hΦ⟩ := hModularJ N hN
  have hc : ContinuousOn (fun t => Φ.evalEval (f t) (g t)) (Set.Icc 0 1) :=
    (continuous_evalEval Φ).comp_continuousOn (hf.prodMk hg)
  have h2 := eqOn_Icc_of_eqOn_Ioo hc continuousOn_const (fun t ht => (hΦ _ _).2 (h t ht))
  intro t ht
  exact (hΦ _ _).1 (h2 t ht)

theorem const_on_Icc_of_const {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ s s' : OpenUnitInterval, f s = f s') : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
  have s0 : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := eqOn_Icc_of_eqOn_Ioo hf continuousOn_const (fun t ht => h ⟨t, ht⟩ s0)
  intro t ht
  rw [h2 t ht, h2 0 ⟨le_rfl, zero_le_one⟩]

theorem mem_closure_iff_isAlgebraic {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (a : F) :
    a ∈ (AlgebraicIndependent.matroid C F).closure S ↔
      IsAlgebraic (IntermediateField.adjoin C S) a := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  exact Iff.rfl

theorem mem_closure_of_mem_adjoin4 {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u : F)
    (hu : u ∈ IntermediateField.adjoin C S) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [mem_closure_iff_isAlgebraic]
  exact isAlgebraic_algebraMap (⟨u, hu⟩ : IntermediateField.adjoin C S)

theorem mem_closure_of_linear {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u A B : F)
    (hA : A ∈ IntermediateField.adjoin C S) (hB : B ∈ IntermediateField.adjoin C S)
    (hAB : A ≠ 0 ∨ B ≠ 0) (h : A * u = B) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  have hANe4 : A ≠ 0 := by
    intro h0
    rcases hAB with h' | h'
    · exact h' h0
    · exact h' (by rw [← h, h0, zero_mul])
  have hu : u = B / A := (eq_div_iff hANe4).2 (by rw [mul_comm]; exact h)
  apply mem_closure_of_mem_adjoin4
  rw [hu]
  exact div_mem hB hA

theorem mem_closure_of_quadratic {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F) (u c2 c1 c0 : F)
    (h2 : c2 ∈ IntermediateField.adjoin C S) (h1 : c1 ∈ IntermediateField.adjoin C S)
    (h0 : c0 ∈ IntermediateField.adjoin C S) (hC2Ne : c2 ≠ 0)
    (h : c2 * u ^ 2 + c1 * u + c0 = 0) : u ∈ (AlgebraicIndependent.matroid C F).closure S := by
  rw [mem_closure_iff_isAlgebraic]
  set E := IntermediateField.adjoin C S
  refine ⟨Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) * Polynomial.X +
    Polynomial.C (⟨c0, h0⟩ : E), ?_, ?_⟩
  · intro hp
    have h3 : (Polynomial.C (⟨c2, h2⟩ : E) * Polynomial.X ^ 2 + Polynomial.C (⟨c1, h1⟩ : E) *
        Polynomial.X + Polynomial.C (⟨c0, h0⟩ : E)).coeff 2 = (⟨c2, h2⟩ : E) := by
      simp
    rw [hp, Polynomial.coeff_zero] at h3
    exact hC2Ne (by simpa using congrArg Subtype.val h3.symm)
  · simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply]
    exact h

theorem false_of_indep_relation {C F : Type} [Field C] [Field F] [Algebra C F] {u v : F} (huv : u ≠ v)
    (hI : (AlgebraicIndependent.matroid C F).Indep {u, v}) (H : MvPolynomial (Fin 2) C)
    (hH : H ≠ 0) (h : MvPolynomial.aeval ![u, v] H = 0) : False := by
  have hi : AlgebraicIndependent C ((↑) : ({u, v} : Set F) → F) :=
    AlgebraicIndependent.matroid_indep_iff.mp hI
  let f : Fin 2 → ({u, v} : Set F) := ![⟨u, by simp⟩, ⟨v, by simp⟩]
  have hf : Function.Injective f := by
    intro a b hab
    have hWitness := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hWitness huv
    · exact absurd hWitness.symm huv
    · rfl
  have hcomp : ((↑) : ({u, v} : Set F) → F) ∘ f = ![u, v] := fin_two_eq_vec _ _ _ rfl rfl
  have h2 : MvPolynomial.aeval ((↑) : ({u, v} : Set F) → F) (MvPolynomial.rename f H) = 0 := by
    rw [MvPolynomial.aeval_rename, hcomp]
    exact h
  have h3 := (algebraicIndependent_iff.1 hi) _ h2
  exact hH (MvPolynomial.rename_injective f hf (by rw [h3, map_zero]))

theorem trdeg_le_one_of_pairwise_relations {C F : Type} [Field C] [Field F] [Algebra C F] (S : Set F)
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0) :
    ModularFiniteness.growthRate C S ≤ 1 := by
  by_contra hlt
  have h2 : (2 : ℕ∞) ≤ ModularFiniteness.growthRate C S := by
    have h1 : (1 : ℕ∞) < ModularFiniteness.growthRate C S := lt_of_not_ge hlt
    have h3 := Order.add_one_le_of_lt h1
    rwa [one_add_one_eq_two] at h3
  obtain ⟨I, hIS, hI, hIc⟩ := Matroid.le_eRk_iff.1 h2
  obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.1 hIc
  obtain ⟨H, hH, hHMem4⟩ := h u (hIS (by simp)) v (hIS (by simp)) huv
  exact false_of_indep_relation huv hI H hH hHMem4

theorem exists_relation_of_trdeg_le_one {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : ModularFiniteness.growthRate C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · subst huv
    refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → C)) h0
    simp at h1
  · by_contra hNonzero
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      exact hNonzero ⟨p, hp0, hp⟩
    have hr : Set.range ![u, v] = {u, v} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hI : (AlgebraicIndependent.matroid C F).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hind.to_subtype_range' hr
    have h1 := hI.encard_le_eRk_of_subset subset_rfl
    rw [Set.encard_pair huv] at h1
    have h2 : (2 : ℕ∞) ≤ 1 := h1.trans h
    exact absurd h2 (by norm_num)

theorem exists_relation_of_scaled {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (H : MvPolynomial (Fin 2) C) (hH : H ≠ 0)
    (h : MvPolynomial.aeval ![algebraMap C F c * u, algebraMap C F c * v] H = 0) :
    ∃ H' : MvPolynomial (Fin 2) C, H' ≠ 0 ∧ MvPolynomial.aeval ![u, v] H' = 0 := by
  refine ⟨MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) H, ?_, ?_⟩
  · intro h0
    apply hH
    have h1 := congrArg (MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ * MvPolynomial.X j)) h0
    rw [MvPolynomial.bind₁_bind₁, map_zero] at h1
    have hBindEq : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j : Fin 2 => MvPolynomial.C c⁻¹ *
        MvPolynomial.X j) (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
      funext j
      rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
        ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
    rw [hBindEq, MvPolynomial.bind₁_X_left, AlgHom.id_apply] at h1
    exact h1
  · rw [MvPolynomial.aeval_bind₁]
    have hf : (fun j : Fin 2 => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X j)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      apply fin_two_eq_vec <;> simp
    rw [hf]
    exact h

theorem exists_generic_point (limitApprox : countableZeros) (hK6 : IntermediateField ℚ ℂ) [Countable hK6] {n : ℕ}
    (coordFun4 : Fin n → EntrywiseAnalyticAt) :
    ∃ s0 : OpenUnitInterval, ∀ p : MvPolynomial (Fin n) hK6,
      MvPolynomial.aeval (fun i => (coordFun4 i : OpenUnitInterval → ℂ) s0) p = 0 →
        ∀ s : OpenUnitInterval, MvPolynomial.aeval (fun i => (coordFun4 i : OpenUnitInterval → ℂ) s) p = 0 := by
  let polyEval : MvPolynomial (Fin n) hK6 → EntrywiseAnalyticAt := fun p =>
    MvPolynomial.aeval coordFun4 (MvPolynomial.map (algebraMap hK6 ℂ) p)
  have hfp : ∀ p s, (polyEval p : OpenUnitInterval → ℂ) s = MvPolynomial.aeval (fun i => (coordFun4 i : OpenUnitInterval → ℂ) s) p := by
    intro p s
    simp only [polyEval]
    rw [aeval_apply_eq_eval4, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  haveI : Countable (MvPolynomial (Fin n) hK6) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let exceptionalSet : Set OpenUnitInterval := ⋃ p ∈ {p : MvPolynomial (Fin n) hK6 | polyEval p ≠ 0},
    {s | (polyEval p : OpenUnitInterval → ℂ) s = 0}
  have hExceptionalCountable : exceptionalSet.Countable :=
    Set.Countable.biUnion (Set.to_countable _) (fun p hp =>
      limitApprox (polyEval p : OpenUnitInterval → ℂ) (polyEval p).2 (fun h => hp (Subtype.ext h)))
  have hunc : ¬ (Set.univ : Set OpenUnitInterval).Countable := by
    intro h
    have h1 := Cardinal.mk_Ioo_real (a := 0) (b := 1) (by norm_num)
    have h2 : Cardinal.mk OpenUnitInterval ≤ Cardinal.aleph0 :=
      Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
    rw [h1] at h2
    exact absurd h2 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨s0, hs0⟩ : ∃ s0 : OpenUnitInterval, s0 ∉ exceptionalSet := by
    by_contra hc
    push_neg at hc
    exact hunc (hExceptionalCountable.mono (fun s _ => hc s))
  refine ⟨s0, fun p hp s => ?_⟩
  by_contra hNonzero
  have hp0 : polyEval p ≠ 0 := by
    intro h
    apply hNonzero
    rw [← hfp, h]
    rfl
  exact hs0 (Set.mem_biUnion hp0 (by show (polyEval p : OpenUnitInterval → ℂ) s0 = 0; rw [hfp]; exact hp))

theorem aeval_map_algebraMap4 [IsDomain EntrywiseAnalyticAt] (hK6 : IntermediateField ℚ ℂ) {n : ℕ}
    (y : Fin n → FractionRing EntrywiseAnalyticAt) (p : MvPolynomial (Fin n) hK6) :
    MvPolynomial.aeval y p = MvPolynomial.aeval y (MvPolynomial.map (algebraMap hK6 ℂ) p) :=
  (MvPolynomial.aeval_map_algebraMap ℂ y p).symm

theorem countable_baseFieldWithFixedCoords (K0 : IntermediateField ℚ ℂ) (hFG : K0.FG) {n : ℕ} (basePoint12 : Fin n → ℂ)
    (J : Finset (Fin n)) : Countable (baseFieldWithFixedCoords K0 basePoint12 J) := by
  obtain ⟨S, hS⟩ := hFG
  have hK0 : (K0 : Set ℂ).Countable := by
    have h := countable_adjoin (F := ℚ) (S : Set ℂ) S.countable_toSet
    rw [hS] at h
    exact Set.countable_coe_iff.1 h
  have hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ).Countable :=
    (Algebraic.countable ℚ ℂ).mono (fun x hx => (mem_algebraicClosure_iff).1 hx)
  exact countable_adjoin (F := ℚ) _ ((hQb.union hK0).union ((Set.toFinite _).image basePoint12).countable)

theorem isAlgebraic_mono_base (hK6 : IntermediateField ℚ ℂ)
    (hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ hK6) (x y : ℂ)
    (h : IsAlgebraic (IntermediateField.adjoin AlgNumbers ({x} : Set ℂ)) y) :
    IsAlgebraic (IntermediateField.adjoin hK6 ({x} : Set ℂ)) y := by
  have hle : ∀ u ∈ IntermediateField.adjoin AlgNumbers ({x} : Set ℂ),
      u ∈ IntermediateField.adjoin hK6 ({x} : Set ℂ) := by
    intro u hu
    have e1 := IntermediateField.restrictScalars_adjoin (F := ℚ)
      (algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) ({x} : Set ℂ)
    have e2 := IntermediateField.restrictScalars_adjoin (F := ℚ) hK6 ({x} : Set ℂ)
    have h1 : u ∈ IntermediateField.adjoin ℚ
        (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ {x}) := by
      rw [← e1]
      exact hu
    have h2 : u ∈ IntermediateField.adjoin ℚ ((hK6 : Set ℂ) ∪ {x}) := by
      refine IntermediateField.adjoin.mono _ _ _ ?_ h1
      intro v hWitness
      rcases hWitness with hWitness | hWitness
      · left
        exact hQb hWitness
      · right
        exact hWitness
    rw [← e2] at h2
    exact h2
  let φ : IntermediateField.adjoin AlgNumbers ({x} : Set ℂ) →+* IntermediateField.adjoin hK6 ({x} : Set ℂ) :=
    { toFun := fun u => ⟨u, hle u u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin AlgNumbers ({x} : Set ℂ))
      (IntermediateField.adjoin hK6 ({x} : Set ℂ)) := φ.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin AlgNumbers ({x} : Set ℂ))
      (IntermediateField.adjoin hK6 ({x} : Set ℂ)) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (IntermediateField.adjoin hK6 ({x} : Set ℂ))

theorem derivation_quotient_formula [IsDomain EntrywiseAnalyticAt] (D : Derivation ℂ (FractionRing EntrywiseAnalyticAt) (FractionRing EntrywiseAnalyticAt))
    (hD : ∀ f : EntrywiseAnalyticAt, ∃ g : EntrywiseAnalyticAt, (g : OpenUnitInterval → ℂ) = intervalDeriv f ∧
      D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f) = algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) g)
    (f u w : EntrywiseAnalyticAt) (h : ∀ s, intervalDeriv f s = intervalDeriv u s * (w : OpenUnitInterval → ℂ) s) :
    D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) f) =
      D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) u) * algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) w := by
  obtain ⟨factorF, hgf, hDf⟩ := hD f
  obtain ⟨factorU, hgu, hDU⟩ := hD u
  have hg : factorF = factorU * w := by
    apply Subtype.ext
    funext s
    show (factorF : OpenUnitInterval → ℂ) s = (factorU : OpenUnitInterval → ℂ) s * (w : OpenUnitInterval → ℂ) s
    rw [hgf, hgu]
    exact h s
  rw [hDf, hDU, hg, map_mul]

theorem jFormula_fractionRing [IsDomain EntrywiseAnalyticAt] (Q R X : EntrywiseAnalyticAt) (hQR : ∀ s, (Q : OpenUnitInterval → ℂ) s ^ 3 ≠ (R : OpenUnitInterval → ℂ) s ^ 2)
    (hX : ∀ s, 1728 * (Q : OpenUnitInterval → ℂ) s ^ 3 / ((Q : OpenUnitInterval → ℂ) s ^ 3 - (R : OpenUnitInterval → ℂ) s ^ 2) =
      (X : OpenUnitInterval → ℂ) s) (s0 : OpenUnitInterval) :
    1728 * algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) Q ^ 3 /
        (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) Q ^ 3 - algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) R ^ 2) =
      algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) X := by
  have hInjective7 := IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)
  have hden : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) Q ^ 3 - algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) R ^ 2 ≠ 0 := by
    rw [← map_pow, ← map_pow, ← map_sub]
    intro h0
    have h1 : Q ^ 3 - R ^ 2 = 0 := hInjective7 (by rw [h0, map_zero])
    have h2 := congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) s0) h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.sub_apply, Pi.pow_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply] at h2
    exact hQR s0 (sub_eq_zero.1 h2)
  rw [div_eq_iff hden]
  have h3 : (1728 : EntrywiseAnalyticAt) * Q ^ 3 = X * (Q ^ 3 - R ^ 2) := by
    apply Subtype.ext
    funext s
    have hs := hX s
    have hd : (Q : OpenUnitInterval → ℂ) s ^ 3 - (R : OpenUnitInterval → ℂ) s ^ 2 ≠ 0 := sub_ne_zero.2 (hQR s)
    rw [div_eq_iff hd] at hs
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, Pi.mul_apply,
      Pi.sub_apply, Pi.pow_apply]
    rw [← hs]
    rfl
  have h4 := congrArg (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)) h3
  simp only [map_mul, map_sub, map_pow, map_ofNat] at h4
  exact h4

theorem exists_maximal_independent_subset {n : ℕ} (U : Finset (Fin n)) (related : Fin n → Fin n → Prop)
    (hsymm : ∀ i k, related i k → related k i) (hrefl : ∀ i, related i i) :
    ∃ T1 : Finset (Fin n), T1 ⊆ U ∧ (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ¬ related i k) ∧
      ∀ i ∈ U, ∃ k ∈ T1, related i k := by
  classical
  let P : Finset (Finset (Fin n)) :=
    U.powerset.filter (fun A => ∀ i ∈ A, ∀ k ∈ A, i ≠ k → ¬ related i k)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T1, hTOneMem, hmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at hTOneMem
  refine ⟨T1, hTOneMem.1, hTOneMem.2, fun i hi => ?_⟩
  by_cases hIMem6 : i ∈ T1
  · exact ⟨i, hIMem6, hrefl i⟩
  by_contra hno
  push_neg at hno
  have hInsertMemP : insert i T1 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi hTOneMem.1, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun h => hno x hx (hsymm _ _ h)
    · exact hTOneMem.2 x hx y hy hxy
  have h1 := hmax _ hInsertMemP
  rw [Finset.card_insert_of_notMem hIMem6] at h1
  omega


section gen
variable [IsDomain EntrywiseAnalyticAt] [FaithfulSMul ℂ (FractionRing EntrywiseAnalyticAt)]

theorem mem_closure_of_mobius (S : Set (FractionRing EntrywiseAnalyticAt)) (p q r s w v : EntrywiseAnalyticAt) (s0 : OpenUnitInterval)
    (hp : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) s ∈ IntermediateField.adjoin ℂ S)
    (hw : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) w ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = v * (r * w + s))
    (hDetNe21 : (p : OpenUnitInterval → ℂ) s0 * (s : OpenUnitInterval → ℂ) s0 - (q : OpenUnitInterval → ℂ) s0 * (r : OpenUnitInterval → ℂ) s0 ≠ 0) :
    algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing EntrywiseAnalyticAt)).closure S := by
  have hInjective7 := IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)
  have hA : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (r * w + s) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hr hw) hs
  have hB : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (p * w + q) ∈ IntermediateField.adjoin ℂ S := by
    rw [map_add, map_mul]
    exact add_mem (mul_mem hp hw) hq
  refine mem_closure_of_linear S _ _ _ hA hB ?_ ?_
  · by_contra hc
    push_neg at hc
    obtain ⟨hANe4, hB0⟩ := hc
    have hA1 : (r : OpenUnitInterval → ℂ) s0 * (w : OpenUnitInterval → ℂ) s0 + (s : OpenUnitInterval → ℂ) s0 = 0 :=
      congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) s0) (hInjective7 (hANe4.trans (map_zero _).symm))
    have hB1 : (p : OpenUnitInterval → ℂ) s0 * (w : OpenUnitInterval → ℂ) s0 + (q : OpenUnitInterval → ℂ) s0 = 0 :=
      congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) s0) (hInjective7 (hB0.trans (map_zero _).symm))
    apply hDetNe21
    linear_combination ((p : OpenUnitInterval → ℂ) s0) * hA1 - ((r : OpenUnitInterval → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)) (by rw [hm]; exact mul_comm _ _)

theorem mem_closure_of_fixed_mobius (S : Set (FractionRing EntrywiseAnalyticAt)) (p q r s v : EntrywiseAnalyticAt) (s0 : OpenUnitInterval)
    (hp : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * v + q = v * (r * v + s)) (hr0 : (r : OpenUnitInterval → ℂ) s0 ≠ 0) :
    algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) v ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing EntrywiseAnalyticAt)).closure S := by
  have hInjective7 := IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)
  refine mem_closure_of_quadratic S _ (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) r)
    (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) s - algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) p)
    (- algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) q) hr (sub_mem hs hp) (neg_mem hq) ?_ ?_
  · intro h0
    exact hr0 (congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) s0) (hInjective7 (h0.trans (map_zero _).symm)))
  · have h2 := congrArg (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)) hm
    simp only [map_add, map_mul] at h2
    linear_combination (-1 : FractionRing EntrywiseAnalyticAt) * h2

theorem mem_closure_of_const_mobius (S : Set (FractionRing EntrywiseAnalyticAt)) (p q r s w : EntrywiseAnalyticAt) (c : ℂ) (s0 : OpenUnitInterval)
    (hp : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) p ∈ IntermediateField.adjoin ℂ S)
    (hq : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) q ∈ IntermediateField.adjoin ℂ S)
    (hr : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) r ∈ IntermediateField.adjoin ℂ S)
    (hs : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) s ∈ IntermediateField.adjoin ℂ S)
    (hm : p * w + q = algebraMap ℂ EntrywiseAnalyticAt c * (r * w + s))
    (hDetNe21 : (p : OpenUnitInterval → ℂ) s0 * (s : OpenUnitInterval → ℂ) s0 - (q : OpenUnitInterval → ℂ) s0 * (r : OpenUnitInterval → ℂ) s0 ≠ 0) :
    algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) w ∈
      (AlgebraicIndependent.matroid ℂ (FractionRing EntrywiseAnalyticAt)).closure S := by
  have hInjective7 := IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)
  have hc : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (algebraMap ℂ EntrywiseAnalyticAt c) ∈ IntermediateField.adjoin ℂ S := by
    rw [← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ _
  have hA : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (p - algebraMap ℂ EntrywiseAnalyticAt c * r) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem hp (mul_mem hc hr)
  have hB : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (algebraMap ℂ EntrywiseAnalyticAt c * s - q) ∈
      IntermediateField.adjoin ℂ S := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem hc hs) hq
  refine mem_closure_of_linear S _ _ _ hA hB ?_ ?_
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hANe4, hB0⟩ := hcon
    have hA1 : (p : OpenUnitInterval → ℂ) s0 - c * (r : OpenUnitInterval → ℂ) s0 = 0 :=
      congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) s0) (hInjective7 (hANe4.trans (map_zero _).symm))
    have hB1 : c * (s : OpenUnitInterval → ℂ) s0 - (q : OpenUnitInterval → ℂ) s0 = 0 :=
      congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) s0) (hInjective7 (hB0.trans (map_zero _).symm))
    apply hDetNe21
    linear_combination ((s : OpenUnitInterval → ℂ) s0) * hA1 + ((r : OpenUnitInterval → ℂ) s0) * hB1
  · rw [← map_mul]
    exact congrArg (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)) (by linear_combination hm)

end gen

theorem exists_small_closure_set [IsDomain EntrywiseAnalyticAt] [FaithfulSMul ℂ (FractionRing EntrywiseAnalyticAt)] {n : ℕ} (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n)
    (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (z : ℝ → Fin n → ℂ) (basePoint12 : Fin n → ℂ) (hRect2 : GradedPairingData T fiberTranslationCentralizer a basePoint12) (hAdapted16 : IsModularCurveFamily generators6 a fiberTranslationCentralizer g z)
    (J : Finset (Fin n)) (hIndexJ : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
    (Z : Fin n → EntrywiseAnalyticAt) (hDataZ : ∀ i s, (Z i : OpenUnitInterval → ℂ) s = z s i) :
    ∃ S : Set (FractionRing EntrywiseAnalyticAt),
      ModularFiniteness.growthRate ℂ S ≤ 1 + ((T.card - ((J \ fiberTranslationCentralizer).image a).card : ℕ) : ℕ∞) ∧
      ∀ i, algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z i) ∈
        (AlgebraicIndependent.matroid ℂ (FractionRing EntrywiseAnalyticAt)).closure S := by
  classical
  obtain ⟨hgA, -, -, hPath2, hH⟩ := hAdapted16
  obtain ⟨-, hOffZero2, -, hoff⟩ := hRect2
  have hIoo : ∀ s : OpenUnitInterval, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hInjective7 := IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing EntrywiseAnalyticAt)
  let controlMatrix : Fin n → Fin 2 → Fin 2 → EntrywiseAnalyticAt := fun i r s =>
    ⟨fun u => g u i r s, mem_analyticAlgebra_of_analyticOn _ (hgA i r s).2⟩
  let controlSet : Set (FractionRing EntrywiseAnalyticAt) :=
    Set.range (fun q : Fin n × Fin 2 × Fin 2 => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (controlMatrix q.1 q.2.1 q.2.2))
  let X := (J \ fiberTranslationCentralizer).image a
  let controlSet2 : Set (FractionRing EntrywiseAnalyticAt) := (fun k => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z k)) '' ↑(T \ X)
  have hSubsetT : X ⊆ T := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact (hoff j (Finset.mem_sdiff.1 hj).2).1
  have hControlEntries : ∀ S : Set (FractionRing EntrywiseAnalyticAt), controlSet ⊆ S → ∀ i r s,
      algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (controlMatrix i r s) ∈ IntermediateField.adjoin ℂ S :=
    fun S hS i r s => IntermediateField.subset_adjoin ℂ S (hS ⟨(i, r, s), rfl⟩)
  have hFractionalRelation : ∀ i, controlMatrix i 0 0 * Z (a i) + controlMatrix i 0 1 = Z i * (controlMatrix i 1 0 * Z (a i) + controlMatrix i 1 1) := by
    intro i
    apply Subtype.ext
    funext s
    show g s i 0 0 * (Z (a i) : OpenUnitInterval → ℂ) s + g s i 0 1 =
      (Z i : OpenUnitInterval → ℂ) s * (g s i 1 0 * (Z (a i) : OpenUnitInterval → ℂ) s + g s i 1 1)
    rw [hDataZ, hDataZ]
    exact ((hPath2 s (hIoo s)).2 i).2.2.1
  have hDetNe21 : ∀ i (s : OpenUnitInterval), g s i 0 0 * g s i 1 1 - g s i 0 1 * g s i 1 0 ≠ 0 := by
    intro i s
    rw [← Matrix.det_fin_two]
    exact ((hPath2 s (hIoo s)).2 i).2.1
  have hdet' : ∀ i, (controlMatrix i 0 0 : OpenUnitInterval → ℂ) s0 * (controlMatrix i 1 1 : OpenUnitInterval → ℂ) s0 -
      (controlMatrix i 0 1 : OpenUnitInterval → ℂ) s0 * (controlMatrix i 1 0 : OpenUnitInterval → ℂ) s0 ≠ 0 := fun i => hDetNe21 i s0
  have hClosureStep : ∀ i, ∀ S : Set (FractionRing EntrywiseAnalyticAt), controlSet ⊆ S →
      algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z (a i)) ∈ S →
        algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z i) ∈ M.closure S := fun i S hSSub3 hZS =>
    mem_closure_of_mobius S _ _ _ _ _ _ s0 (hControlEntries S hSSub3 _ _ _) (hControlEntries S hSSub3 _ _ _) (hControlEntries S hSSub3 _ _ _)
      (hControlEntries S hSSub3 _ _ _) (IntermediateField.subset_adjoin ℂ S hZS) (hFractionalRelation i) (hdet' i)
  have hClosureOnSet : ∀ i ∈ fiberTranslationCentralizer, ∀ S : Set (FractionRing EntrywiseAnalyticAt), controlSet ⊆ S →
      algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z i) ∈ M.closure S := by
    intro i hi S hSSub3
    have hm := hFractionalRelation i
    rw [hOffZero2 i hi] at hm
    exact mem_closure_of_fixed_mobius S _ _ _ _ _ s0 (hControlEntries S hSSub3 _ _ _) (hControlEntries S hSSub3 _ _ _) (hControlEntries S hSSub3 _ _ _)
      (hControlEntries S hSSub3 _ _ _) hm (((hPath2 s0 (hIoo s0)).2 i).2.2.2 hi)
  have hjc : ∀ j ∈ J, j ∉ fiberTranslationCentralizer → ∀ S : Set (FractionRing EntrywiseAnalyticAt), controlSet ⊆ S →
      algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z (a j)) ∈ M.closure S := by
    intro j hj _ S hSSub3
    have hconst : Z j = algebraMap ℂ EntrywiseAnalyticAt (z 0 j) := by
      apply Subtype.ext
      funext s
      show (Z j : OpenUnitInterval → ℂ) s = z 0 j
      rw [hDataZ]
      exact (hIndexJ j).1 hj s (hIoo s)
    have hm := hFractionalRelation j
    rw [hconst] at hm
    exact mem_closure_of_const_mobius S _ _ _ _ _ _ s0 (hControlEntries S hSSub3 _ _ _) (hControlEntries S hSSub3 _ _ _) (hControlEntries S hSSub3 _ _ _)
      (hControlEntries S hSSub3 _ _ _) hm (hdet' j)
  have hZMemClosure : ∀ i, algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z i) ∈ M.closure (controlSet ∪ controlSet2) := by
    intro i
    by_cases hi : i ∈ fiberTranslationCentralizer
    · exact hClosureOnSet i hi _ Set.subset_union_left
    · obtain ⟨hOffSpec, -, -⟩ := hoff i hi
      have hParentMemClosure : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z (a i)) ∈ M.closure (controlSet ∪ controlSet2) := by
        by_cases hX : a i ∈ X
        · obtain ⟨j, hj, hImageEq⟩ := Finset.mem_image.1 hX
          rw [Finset.mem_sdiff] at hj
          rw [← hImageEq]
          exact hjc j hj.1 hj.2 _ Set.subset_union_left
        · exact M.subset_closure _ (Set.subset_univ _)
            (Or.inr ⟨a i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hOffSpec, hX⟩), rfl⟩)
      have h1 := hClosureStep i (controlSet ∪ {algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z (a i))})
        Set.subset_union_left (Or.inr rfl)
      exact M.closure_subset_closure_of_subset_closure
        (Set.union_subset (Set.subset_union_left.trans (M.subset_closure _ (Set.subset_univ _)))
          (Set.singleton_subset_iff.2 hParentMemClosure)) h1
  have hGrowthLeOne : ModularFiniteness.growthRate ℂ controlSet ≤ 1 := by
    apply trdeg_le_one_of_pairwise_relations
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    obtain ⟨H, hHMem4, hHSpec15⟩ := hH p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
    exact ⟨H, hHMem4, (aeval_pair_eq_zero_iff _ _ H).2 (fun s => hHSpec15 s (hIoo s))⟩
  have hGrowthLeCardDiff : ModularFiniteness.growthRate ℂ controlSet2 ≤ ((T.card - X.card : ℕ) : ℕ∞) := by
    refine (M.eRk_le_encard controlSet2).trans ((Set.encard_image_le _ _).trans ?_)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset hSubsetT]
  refine ⟨controlSet ∪ controlSet2, ?_, hZMemClosure⟩
  calc ModularFiniteness.growthRate ℂ (controlSet ∪ controlSet2) ≤ ModularFiniteness.growthRate ℂ controlSet + ModularFiniteness.growthRate ℂ controlSet2 := M.eRk_union_le_eRk_add_eRk _ _
    _ ≤ 1 + ((T.card - X.card : ℕ) : ℕ∞) := add_le_add hGrowthLeOne hGrowthLeCardDiff

theorem card_le_trdeg_add_defect [IsDomain EntrywiseAnalyticAt] [FaithfulSMul ℂ (FractionRing EntrywiseAnalyticAt)] (hModularFin : ModularFiniteness.DifferentialModularRankDichotomy) (hZInput : AnalyticFractionDerivation)
    (hTangentDim : eisensteinAnalyticity) (hHeightSize2 : HeightSizeComparisons) (hModularJ : ModularUnlikelyIntersections.J.ModularPolynomialExists) (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) {n : ℕ} (T fiberTranslationCentralizer : Finset (Fin n))
    (a : Fin n → Fin n) (generators6 : Finset (MvPolynomial (Fin n) ℂ))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (basePoint12 : Fin n → ℂ)
    (hRect2 : GradedPairingData T fiberTranslationCentralizer a basePoint12) (hAdapted16 : IsModularCurveFamily generators6 a fiberTranslationCentralizer g z) (J : Finset (Fin n))
    (hIndexJ : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) (T1 : Finset (Fin n))
    (hDisjoint12 : Disjoint T1 J) (hTOneNonempty : T1.Nonempty)
    (hUnrelated : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsModularRelated N (ModularFiniteness.jComplex (z t i)) (ModularFiniteness.jComplex (z t k)))
    (Z coordFun4 : Fin n → EntrywiseAnalyticAt) (hDataZ : ∀ i s, (Z i : OpenUnitInterval → ℂ) s = z s i)
    (hJAuxStep : ∀ i s, (coordFun4 i : OpenUnitInterval → ℂ) s = ModularFiniteness.jComplex (z s i)) :
    (T1.card : ℕ∞) ≤ ((T.card - ((J \ fiberTranslationCentralizer).image a).card : ℕ) : ℕ∞) +
      ModularFiniteness.growthRate ℂ ((fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 i)) '' ↑T1) := by
  classical
  have hCSpecCopy := hAdapted16
  obtain ⟨-, hLiftCont, -, hPath2, -⟩ := hAdapted16
  have hImPos6 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((hPath2 t ht).2 i).1
  have hIoo : ∀ s : OpenUnitInterval, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  let s0 : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hInjective7 := IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)
  let M := AlgebraicIndependent.matroid ℂ (FractionRing EntrywiseAnalyticAt)
  have hz : ∀ i (s : OpenUnitInterval), 0 < ((Z i : OpenUnitInterval → ℂ) s).im := fun i s => by
    rw [hDataZ]
    exact hImPos6 s (hIoo s) i
  have hNonconst : ∀ i, i ∉ J → ∃ s s' : OpenUnitInterval, (Z i : OpenUnitInterval → ℂ) s ≠ (Z i : OpenUnitInterval → ℂ) s' := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [hIndexJ]
    exact const_on_Icc_of_const (hLiftCont i).1 (fun s s' => by
      show z s i = z s' i
      rw [← hDataZ, ← hDataZ]
      exact hc s s')
  have hRFourSpec := fun i => hTangentDim (Z i : OpenUnitInterval → ℂ) (Z i).2 (hz i)
  let firstEntry : Fin n → EntrywiseAnalyticAt := fun i => ⟨_, (hRFourSpec i).1⟩
  let secondEntry : Fin n → EntrywiseAnalyticAt := fun i => ⟨_, (hRFourSpec i).2.1⟩
  let thirdEntry : Fin n → EntrywiseAnalyticAt := fun i => ⟨_, (hRFourSpec i).2.2.1⟩
  let fourthEntry : Fin n → EntrywiseAnalyticAt := fun i => ⟨_, (hRFourSpec i).2.2.2.1⟩
  have heqs : ∀ i (s : OpenUnitInterval),
      intervalDeriv (secondEntry i) s = intervalDeriv (firstEntry i) s * ((secondEntry i : OpenUnitInterval → ℂ) s ^ 2 - (thirdEntry i : OpenUnitInterval → ℂ) s) ∧
      intervalDeriv (thirdEntry i) s = intervalDeriv (firstEntry i) s * (4 * ((secondEntry i : OpenUnitInterval → ℂ) s * (thirdEntry i : OpenUnitInterval → ℂ) s -
        (fourthEntry i : OpenUnitInterval → ℂ) s)) ∧
      intervalDeriv (fourthEntry i) s = intervalDeriv (firstEntry i) s * (6 * ((secondEntry i : OpenUnitInterval → ℂ) s * (fourthEntry i : OpenUnitInterval → ℂ) s -
        (thirdEntry i : OpenUnitInterval → ℂ) s ^ 2)) ∧
      (thirdEntry i : OpenUnitInterval → ℂ) s ^ 3 ≠ (fourthEntry i : OpenUnitInterval → ℂ) s ^ 2 ∧
      1728 * (thirdEntry i : OpenUnitInterval → ℂ) s ^ 3 / ((thirdEntry i : OpenUnitInterval → ℂ) s ^ 3 - (fourthEntry i : OpenUnitInterval → ℂ) s ^ 2) =
        (coordFun4 i : OpenUnitInterval → ℂ) s := by
    intro i s
    have h := (hRFourSpec i).2.2.2.2.1 s
    dsimp only at h
    obtain ⟨e1, e2, hPairingBound, hProjection, hCentralizerBounds⟩ := h
    refine ⟨e1, e2, hPairingBound, hProjection, ?_⟩
    rw [hJAuxStep, ← hDataZ]
    exact hCentralizerBounds
  set c0 : ℂ := 2 * ↑Real.pi * Complex.I / 12 with hc0Def
  have hc0 : c0 ≠ 0 := by
    rw [hc0Def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) (by norm_num)
  have htA : ∀ j, firstEntry j = algebraMap ℂ EntrywiseAnalyticAt c0 * Z j := by
    intro j
    apply Subtype.ext
    funext s
    show 2 * ↑Real.pi * Complex.I * (Z j : OpenUnitInterval → ℂ) s / 12 = c0 * (Z j : OpenUnitInterval → ℂ) s
    rw [hc0Def]
    ring
  have hMapEq50 : ∀ j, algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (firstEntry j) =
      algebraMap ℂ (FractionRing EntrywiseAnalyticAt) c0 * algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z j) := by
    intro j
    rw [htA, map_mul, ← IsScalarTower.algebraMap_apply]
  unfold AnalyticFractionDerivation at hZInput
  obtain ⟨D, hD1, hDSpec⟩ := @hZInput inferInstance
  haveI : Nonempty T1 := ⟨⟨hTOneNonempty.choose, hTOneNonempty.choose_spec⟩⟩
  have hDNonzero : ∀ i : T1, D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (firstEntry i)) ≠ 0 := by
    intro i h0
    obtain ⟨c, hc⟩ := hDSpec _ h0
    rw [IsScalarTower.algebraMap_apply ℂ EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)] at hc
    have hC2Ne := hInjective7 hc
    obtain ⟨s, s', hss⟩ := hNonconst i (Finset.disjoint_left.1 hDisjoint12 i.2)
    have e1 : c = 2 * ↑Real.pi * Complex.I * (Z i : OpenUnitInterval → ℂ) s / 12 :=
      congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) s) hC2Ne
    have e2 : c = 2 * ↑Real.pi * Complex.I * (Z i : OpenUnitInterval → ℂ) s' / 12 :=
      congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) s') hC2Ne
    apply hss
    have h3 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at h3
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) h3
  have hQR : ∀ i : T1, algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (thirdEntry i) ^ 3 ≠
      algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (fourthEntry i) ^ 2 := by
    intro i h0
    rw [← map_pow, ← map_pow] at h0
    have h1 := hInjective7 h0
    have h2 : (thirdEntry i : OpenUnitInterval → ℂ) s0 ^ 3 = (fourthEntry i : OpenUnitInterval → ℂ) s0 ^ 2 :=
      congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) s0) h1
    exact (heqs i s0).2.2.2.1 h2
  have hDProduct : ∀ i : T1,
      D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (secondEntry i)) = D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (firstEntry i)) *
        (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (secondEntry i) ^ 2 - algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (thirdEntry i)) ∧
      D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (thirdEntry i)) = D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (firstEntry i)) *
        (4 * (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (secondEntry i) * algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (thirdEntry i) -
          algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (fourthEntry i))) ∧
      D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (fourthEntry i)) = D (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (firstEntry i)) *
        (6 * (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (secondEntry i) * algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (fourthEntry i) -
          algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (thirdEntry i) ^ 2)) := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [derivation_quotient_formula D hD1 (secondEntry i) (firstEntry i) (secondEntry i ^ 2 - thirdEntry i) (fun s => (heqs i s).1), map_sub, map_pow]
    · rw [derivation_quotient_formula D hD1 (thirdEntry i) (firstEntry i) (algebraMap ℂ EntrywiseAnalyticAt 4 * (secondEntry i * thirdEntry i - fourthEntry i))
        (fun s => (heqs i s).2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul]
    · rw [derivation_quotient_formula D hD1 (fourthEntry i) (firstEntry i) (algebraMap ℂ EntrywiseAnalyticAt 6 * (secondEntry i * fourthEntry i - thirdEntry i ^ 2))
        (fun s => (heqs i s).2.2.1), map_mul, ← IsScalarTower.algebraMap_apply, map_ofNat,
        map_sub, map_mul, map_pow]
  have hxx : ∀ i : T1, ModularFiniteness.jInvariantFromQR (fun j : T1 => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (thirdEntry j))
      (fun j : T1 => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (fourthEntry j)) i =
        algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 i) := fun i =>
    jFormula_fractionRing (thirdEntry i) (fourthEntry i) (coordFun4 i) (fun s => (heqs i s).2.2.2.1) (fun s => (heqs i s).2.2.2.2) s0
  rcases hModularFin ℂ (FractionRing EntrywiseAnalyticAt) D hDSpec T1 (fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (firstEntry i))
      (fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (secondEntry i)) (fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (thirdEntry i))
      (fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (fourthEntry i)) hDNonzero hQR hDProduct with hA | ⟨i, k, hik, hr1, hRelSnd⟩
  · have hrx : Set.range (ModularFiniteness.jInvariantFromQR (fun j : T1 => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (thirdEntry j))
        (fun j : T1 => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (fourthEntry j))) =
          (fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 i)) '' ↑T1 := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, i.2, (hxx i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, hxx ⟨i, hi⟩⟩
    obtain ⟨S, hS, hZS⟩ := exists_small_closure_set T fiberTranslationCentralizer a generators6 g z basePoint12 hRect2 hCSpecCopy J hIndexJ Z hDataZ
    have htS : Set.range (fun i : T1 => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (firstEntry i)) ⊆ M.closure S := by
      rintro _ ⟨i, rfl⟩
      have h1 : algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (firstEntry i) ∈
          M.closure {algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (Z i)} := by
        apply mem_closure_of_mem_adjoin4
        rw [hMapEq50]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin _ _ rfl)
      exact M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.2 (hZS i)) h1
    have hRangeGrowthBound : ModularFiniteness.growthRate ℂ (Set.range fun i : T1 => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (firstEntry i)) ≤
        1 + ((T.card - ((J \ fiberTranslationCentralizer).image a).card : ℕ) : ℕ∞) :=
      ((M.eRk_mono htS).trans (M.eRk_closure_eq S).le).trans hS
    rw [hrx, Fintype.card_coe] at hA
    have h := hA.trans (add_le_add hRangeGrowthBound le_rfl)
    generalize ModularFiniteness.growthRate ℂ ((fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 i)) '' ↑T1) = r at h ⊢
    induction r using ENat.recTopCoe with
    | top => simp
    | coe r =>
      norm_cast at h ⊢
      omega
  · exfalso
    have hik' : (i : Fin n) ≠ k := fun h => hik (Subtype.ext h)
    beta_reduce at hr1 hRelSnd
    obtain ⟨H, hHMem4, hHSpec15⟩ := exists_relation_of_trdeg_le_one _ _ hr1
    rw [hMapEq50, hMapEq50] at hHSpec15
    obtain ⟨H', hHBound, hHSpec⟩ := exists_relation_of_scaled c0 hc0 _ _ H hHMem4 hHSpec15
    rw [aeval_pair_eq_zero_iff] at hHSpec
    obtain ⟨G, hGSpec, hGDivE⟩ := exists_relation_of_trdeg_le_one _ _ hRelSnd
    rw [hxx, hxx, aeval_pair_eq_zero_iff] at hGDivE
    obtain ⟨N, -, hN⟩ := hHeightSize2 (Z i) (Z k) (Z i).2 (Z k).2 (hz i) (hz k)
      (hNonconst i (Finset.disjoint_left.1 hDisjoint12 i.2)) (hNonconst k (Finset.disjoint_left.1 hDisjoint12 k.2))
      H' G hHBound hGSpec hHSpec (fun s => by rw [hDataZ, hDataZ, ← hJAuxStep, ← hJAuxStep]; exact hGDivE s)
    refine hUnrelated i i.2 k k.2 hik' N (modularRelated_closure_Icc hModularJ N _ _
      (continuousOn_j_comp hJ1 _ (hLiftCont i).1 (fun t ht => hImPos6 t ht i))
      (continuousOn_j_comp hJ1 _ (hLiftCont k).1 (fun t ht => hImPos6 t ht k)) (fun t ht => ?_))
    have h5 := hN ⟨t, ht⟩
    rw [hDataZ, hDataZ] at h5
    exact h5

theorem main_lemma_holds (hDiff13Eq02 : ModularFiniteness.S.TrdegBaseExtensionLe) (hFieldStep : ModularFiniteness.S.TrdegInvariantUnderRelations) (limitInput : AnalyticAlgebraIsDomain) (limitApprox : countableZeros) (hZInput : AnalyticFractionDerivation)
    (hTransc : NonconstantAnalyticTranscendental) (hTangentDim : eisensteinAnalyticity) (hHeightSize2 : HeightSizeComparisons) (hTranscendence2 : relationAxioms) (hJ1 : ModularUnlikelyIntersections.P.JInvariantProperties) (hModularJ : ModularUnlikelyIntersections.J.ModularPolynomialExists)
    (hRelation9 : ModularUnlikelyIntersections.J.IsogenyRelationSymmetric) : ProductExpansionNormBounds := by
  intro hModularFin n K0 hFG T fiberTranslationCentralizer a generators6 g z basePoint12 hRect2 hAdapted16 hInputBound
  classical
  haveI : IsDomain EntrywiseAnalyticAt := limitInput
  haveI : FaithfulSMul ℂ (FractionRing EntrywiseAnalyticAt) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (FractionRing EntrywiseAnalyticAt)).2
      (algebraMap ℂ (FractionRing EntrywiseAnalyticAt)).injective
  have hCSpecCopy := hAdapted16
  obtain ⟨-, hLiftCont, hnc, hPath2, -⟩ := hAdapted16
  have hImPos6 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < (z t i).im := fun t ht i => ((hPath2 t ht).2 i).1
  have hIoo : ∀ s : OpenUnitInterval, (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s => Set.Ioo_subset_Icc_self s.2
  have hInjective7 := IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt)
  let Z : Fin n → EntrywiseAnalyticAt := fun i => ⟨fun s => z s i, mem_analyticAlgebra_of_analyticOn _ (hLiftCont i).2⟩
  have hDataZ : ∀ i s, (Z i : OpenUnitInterval → ℂ) s = z s i := fun _ _ => rfl
  let coordFun4 : Fin n → EntrywiseAnalyticAt := fun i => ⟨fun s => ModularFiniteness.jComplex (z s i), mem_analyticAlgebra_of_analyticOn _ (fun t ht =>
    analyticAt_j_comp hJ1 _ t ((hLiftCont i).2 t ht) (hImPos6 t (Set.Ioo_subset_Icc_self ht) i))⟩
  have hJAuxStep : ∀ i s, (coordFun4 i : OpenUnitInterval → ℂ) s = ModularFiniteness.jComplex (z s i) := fun _ _ => rfl
  let J : Finset (Fin n) :=
    Finset.univ.filter (fun i => ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i)
  have hIndexJ : ∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i := fun i => by simp [J]
  have hJNeUniv : J ≠ Finset.univ := by
    intro h
    obtain ⟨t, ht, hNonzero⟩ := hnc
    apply hNonzero
    funext i
    exact (hIndexJ i).1 (h ▸ Finset.mem_univ i) t ht
  have hNonconstPt : ∀ i, i ∉ J → ∃ s s' : OpenUnitInterval, z s i ≠ z s' i := by
    intro i hi
    by_contra hc
    push_neg at hc
    apply hi
    rw [hIndexJ]
    exact const_on_Icc_of_const (hLiftCont i).1 hc
  let related : Fin n → Fin n → Prop := fun i k =>
    ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsModularRelated N (ModularFiniteness.jComplex (z t i)) (ModularFiniteness.jComplex (z t k))
  obtain ⟨T1, hTSubset, hTOneSub, hTOneSpec⟩ := exists_maximal_independent_subset (Finset.univ \ J) related
    (fun i k ⟨N, h⟩ => ⟨N, fun t ht => hRelation9 _ _ _ (h t ht)⟩)
    (fun i => (⟨1, fun t ht => modularRelated_one_self (hImPos6 t ht i)⟩ :
      ∃ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsModularRelated N (ModularFiniteness.jComplex (z t i)) (ModularFiniteness.jComplex (z t i))))
  have hDisjoint12 : Disjoint T1 J := by
    rw [Finset.disjoint_left]
    intro i hi hMemJ
    exact (Finset.mem_sdiff.1 (hTSubset hi)).2 hMemJ
  have hTOneNonempty : T1.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ J := by
      by_contra h
      push_neg at h
      exact hJNeUniv (Finset.eq_univ_of_forall h)
    obtain ⟨k, hk, -⟩ := hTOneSpec i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk⟩
  have hUnrelated : ∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsModularRelated N (ModularFiniteness.jComplex (z t i)) (ModularFiniteness.jComplex (z t k)) :=
    fun i hi k hk hik N hN => hTOneSub i hi k hk hik ⟨N, hN⟩
  have hTBound := card_le_trdeg_add_defect hModularFin hZInput hTangentDim hHeightSize2 hModularJ hJ1 T fiberTranslationCentralizer a generators6 g z basePoint12 hRect2 hCSpecCopy J hIndexJ T1 hDisjoint12
    hTOneNonempty hUnrelated Z coordFun4 hDataZ hJAuxStep
  haveI : Countable (baseFieldWithFixedCoords K0 basePoint12 J) := countable_baseFieldWithFixedCoords K0 hFG basePoint12 J
  obtain ⟨s0, hs0⟩ := exists_generic_point limitApprox (baseFieldWithFixedCoords K0 basePoint12 J) coordFun4
  let x0 : Fin n → ℂ := fun i => ModularFiniteness.jComplex (z s0 i)
  have hiff : ∀ p : MvPolynomial (Fin n) (baseFieldWithFixedCoords K0 basePoint12 J), MvPolynomial.aeval x0 p = 0 ↔
      MvPolynomial.aeval (fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 i)) p = 0 := by
    intro p
    rw [aeval_map_algebraMap4, aeval_fractionRing_eq_zero_iff]
    constructor
    · intro h s
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hs0 p h s
    · intro h
      have h1 := h s0
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at h1
      exact h1
  have hFieldSpec4 := hFieldStep (baseFieldWithFixedCoords K0 basePoint12 J) ℂ (FractionRing EntrywiseAnalyticAt) (Fin n) x0
    (fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 i)) hiff ↑T1
  have hFieldBase2 := hDiff13Eq02 (baseFieldWithFixedCoords K0 basePoint12 J) ℂ (FractionRing EntrywiseAnalyticAt)
    ((fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 i)) '' ↑T1)
  obtain ⟨I', hI'⟩ :=
    ((AlgebraicIndependent.matroid (baseFieldWithFixedCoords K0 basePoint12 J) ℂ).comap x0).exists_isBasis' (↑T1 : Set (Fin n))
  obtain ⟨I, rfl⟩ : ∃ I : Finset (Fin n), (↑I : Set (Fin n)) = I' :=
    ⟨(Set.toFinite I').toFinset, Set.Finite.coe_toFinset _⟩
  have hISubset : I ⊆ T1 := fun i hi => Finset.mem_coe.1 (hI'.subset (Finset.mem_coe.2 hi))
  have hCardEqGrowth : (I.card : ℕ∞) = ModularFiniteness.growthRate (baseFieldWithFixedCoords K0 basePoint12 J) (x0 '' ↑T1) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, hI'.encard_eq_eRk, Matroid.eRk_comap]
    rfl
  have hGrowthLe4 : ModularFiniteness.growthRate ℂ ((fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 i)) '' ↑T1) ≤ (I.card : ℕ∞) :=
    hFieldBase2.trans (hFieldSpec4.symm.trans hCardEqGrowth.symm).le
  have hindep : AlgebraicIndependent (baseFieldWithFixedCoords K0 basePoint12 J) (fun i : I => x0 i) := by
    have h := hI'.indep
    rw [Matroid.comap_indep_iff] at h
    exact (algebraicIndependent_image h.2).2 (AlgebraicIndependent.matroid_indep_iff.mp h.1)
  have hMemClosure : ∀ k ∈ T1, x0 k ∈ (AlgebraicIndependent.matroid (baseFieldWithFixedCoords K0 basePoint12 J) ℂ).closure (x0 '' ↑I) := by
    intro k hk
    have h1 : (↑T1 : Set (Fin n)) ⊆
        ((AlgebraicIndependent.matroid (baseFieldWithFixedCoords K0 basePoint12 J) ℂ).comap x0).closure ↑I := by
      rw [hI'.closure_eq_closure]
      exact Matroid.subset_closure _ _ (by simp)
    have h := h1 (Finset.mem_coe.2 hk)
    rw [Matroid.comap_closure_eq] at h
    exact h
  have hINonempty : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hI0
    obtain ⟨k, hk⟩ := hTOneNonempty
    have hKNotMemJ : k ∉ J := Finset.disjoint_left.1 hDisjoint12 hk
    have hRFourLast := (hTangentDim (Z k : OpenUnitInterval → ℂ) (Z k).2 (fun s => hImPos6 s (hIoo s) k)).2.2.2.2.2
    obtain ⟨s, s', hss⟩ := hRFourLast (hNonconstPt k hKNotMemJ)
    have hTranscendental : Transcendental ℂ (coordFun4 k) := hTransc (coordFun4 k) ⟨s, s', hss⟩
    have hMappedTranscendental : Transcendental ℂ (algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 k)) :=
      (transcendental_algebraMap_iff hInjective7).2 hTranscendental
    have hind : (AlgebraicIndependent.matroid ℂ (FractionRing EntrywiseAnalyticAt)).Indep
        {algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 k)} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact algebraicIndependent_unique_type_iff.mpr hMappedTranscendental
    have hsub : {algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 k)} ⊆
        (fun i => algebraMap EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (coordFun4 i)) '' ↑T1 :=
      Set.singleton_subset_iff.2 ⟨k, hk, rfl⟩
    have h1 := hind.encard_le_eRk_of_subset hsub
    rw [Set.encard_singleton] at h1
    have h2 : (1 : ℕ∞) ≤ (I.card : ℕ∞) := h1.trans hGrowthLe4
    rw [hI0] at h2
    exact absurd h2 (by simp)
  have hAlgClosureSub : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ baseFieldWithFixedCoords K0 basePoint12 J :=
    fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl hx))
  have hMemField : ∀ i ∈ J, basePoint12 i ∈ baseFieldWithFixedCoords K0 basePoint12 J := fun i hi =>
    IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨i, Finset.mem_coe.2 hi, rfl⟩)
  have hXEqOnJ : ∀ i ∈ J, x0 i = basePoint12 i := by
    intro i hi
    show ModularFiniteness.jComplex (z s0 i) = basePoint12 i
    rw [(hIndexJ i).1 hi s0 (hIoo s0)]
    exact congrFun hInputBound i
  have halg : ∀ i, x0 i ∈ (AlgebraicIndependent.matroid (baseFieldWithFixedCoords K0 basePoint12 J) ℂ).closure (x0 '' ↑I) := by
    intro i
    by_cases hMemJ : i ∈ J
    · rw [mem_closure_iff_isAlgebraic]
      have hmem : x0 i ∈ IntermediateField.adjoin (baseFieldWithFixedCoords K0 basePoint12 J) (x0 '' ↑I) := by
        rw [hXEqOnJ i hMemJ]
        exact IntermediateField.algebraMap_mem _ (⟨basePoint12 i, hMemField i hMemJ⟩ : baseFieldWithFixedCoords K0 basePoint12 J)
      exact isAlgebraic_algebraMap
        (⟨x0 i, hmem⟩ : IntermediateField.adjoin (baseFieldWithFixedCoords K0 basePoint12 J) (x0 '' ↑I))
    · obtain ⟨k, hk, N, hN⟩ := hTOneSpec i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hMemJ⟩)
      have h1 : IsModularRelated N (x0 k) (x0 i) := hRelation9 _ _ _ (hN s0 (hIoo s0))
      have h2 := isAlgebraic_mono_base (baseFieldWithFixedCoords K0 basePoint12 J) hAlgClosureSub _ _ (hTranscendence2 N _ _ h1)
      have h3 : x0 i ∈ (AlgebraicIndependent.matroid (baseFieldWithFixedCoords K0 basePoint12 J) ℂ).closure {x0 k} :=
        (mem_closure_iff_isAlgebraic _ _).2 h2
      exact (AlgebraicIndependent.matroid (baseFieldWithFixedCoords K0 basePoint12 J) ℂ).closure_subset_closure_of_subset_closure
        (Set.singleton_subset_iff.2 (hMemClosure k hk)) h3
  have hF : ∀ F : MvPolynomial (Fin n) (baseFieldWithFixedCoords K0 basePoint12 J),
      MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval basePoint12 F = 0 := by
    intro F hF0
    have hFAtZero := hs0 F hF0
    let y : ℝ → Fin n → ℂ := fun t i => ModularFiniteness.jComplex (z t i)
    have hc : ContinuousOn y (Set.Icc 0 1) :=
      continuousOn_pi.2 (fun i => continuousOn_j_comp hJ1 _ (hLiftCont i).1 (fun t ht => hImPos6 t ht i))
    have he : (fun t => MvPolynomial.aeval (y t) F) =
        fun t => MvPolynomial.eval (y t) (MvPolynomial.map (algebraMap (baseFieldWithFixedCoords K0 basePoint12 J) ℂ) F) := by
      funext t
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
    have hyc : ContinuousOn (fun t => MvPolynomial.aeval (y t) F) (Set.Icc 0 1) := by
      rw [he]
      exact (MvPolynomial.continuous_eval _).comp_continuousOn hc
    have h0 := eqOn_Icc_of_eqOn_Ioo hyc continuousOn_const (fun t ht => hFAtZero ⟨t, ht⟩) 0 ⟨le_rfl, zero_le_one⟩
    have hxm : basePoint12 = y 0 := hInputBound.symm
    exact (congrArg (fun v : Fin n → ℂ => MvPolynomial.aeval v F) hxm).trans h0
  refine ⟨J, T1, I, x0, hIndexJ, hJNeUniv, hDisjoint12, ?_, hUnrelated, hISubset, hINonempty, ?_, (hPath2 s0 (hIoo s0)).1, hXEqOnJ,
    hindep, fun i => (mem_closure_iff_isAlgebraic _ _).1 (halg i), hF⟩
  · intro i hi
    obtain ⟨k, hk, N, hN⟩ := hTOneSpec i (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi⟩)
    exact ⟨k, hk, N, hN, hN s0 (hIoo s0)⟩
  · have hSubsetT : ((J \ fiberTranslationCentralizer).image a) ⊆ T := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      exact (hRect2.2.2.2 j (Finset.mem_sdiff.1 hj).2).1
    have hCardLe := Finset.card_le_card hSubsetT
    have h1 := hTBound.trans (add_le_add le_rfl hGrowthLe4)
    norm_cast at h1
    omega

end

end ModularFiniteness.Z.ArcTranscendence
