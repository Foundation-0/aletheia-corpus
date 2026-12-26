/- Reading edition
States a modular level bound and a weak differential specialization, proves monotonicity
and transcendence transfer for specializations plus transcendence degree comparisons, and
combines them into a bounded theta comparison result.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.C.ConditionalDifferentialRankDichotomy
import P.AdditionalResults.A.AlgebraicMatroidTranscendenceDegree
import P.AdditionalResults.M.ModularDefectInductionAndCover
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.T.TranscendenceDegreeComparisonLemmas
import P.AdditionalResults.T.TranscendenceDegreeGermLemmas
import P.AdditionalResults.C.CountableFieldsAndModularBases
import P.AdditionalResults.M.ModularLevelsAndAlgebraicDependence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.C

open ModularUnlikelyIntersections ModularFiniteness EffectiveZilberPink MvPolynomial
open TorusUnlikelyIntersections (rangeTrDeg)

noncomputable section

def ModularLevelBound : Prop :=
  ∀ (K : IntermediateField ℚ ℂ), Countable K → ∀ (ι : Type) (δ : ℕ) (ξ : ι → ℂ), 1 ≤ δ →
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ UniformPowerComparison K δ ξ S) → ∀ i a : ι,
      Transcendental K (ξ i) → ∀ N : ℕ, IsModularRelated N (ξ i) (ξ a) → N ≤ δ

def WeakDifferentialSpecialization : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ)
    (J T1 I : Finset (Fin n)), K ≤ k → SlotIndex k x J T1 I → 2 ≤ δ →
    ∃ (degreeBound25 : ℕ) (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin n → ℂ)
      (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n)) (ξ : Fin n → ℂ),
      degreeBound25 ≤ δ ^ ex n ∧ (∀ z, z ∈ C ↔ D z = 0) ∧ IsAlgClosed C ∧ (∀ c : K, (c : ℂ) ∈ C) ∧
      BoundedRelationSpecialization K degreeBound25 δ ξ x ∧ ξ = jInvariantFromQR Q R ∧ (∀ i, i ∉ J → D (t i) ≠ 0) ∧ (∀ i, Q i ^ 3 ≠ R i ^ 2) ∧
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) ∧
      (∀ i, i ∈ J → ξ i ∈ C) ∧
      ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)}

theorem dual_bound_of_inputs (rat : RationalImageAndCanonicalHeightBound) (log : LogarithmExistence) (phi : ExistsFrobFrameOperator) : ModularLevelBound :=
  fun K hK _ _ _ h1 c i a tr N h => @EffectiveModularRelations.R.hDual4 rat log phi K hK _ _ _ h1 c i a tr N h

theorem boundedSpecialization_mono {K : IntermediateField ℚ ℂ} {n : ℕ} {d d' e : ℕ} {ξ x : Fin n → ℂ} (h : BoundedRelationSpecialization K d e ξ x)
    (hd : d ≤ d') : BoundedRelationSpecialization K d' e ξ x := by
  refine ⟨h.1, h.2.1, fun S => (h.2.2 S).imp id fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2.trans hd, h3, h4⟩⟩

theorem transcendental_of_specialization {n : ℕ} {K k : IntermediateField ℚ ℂ} (hFieldLe2 : K ≤ k) {x ξ : Fin n → ℂ} {d e : ℕ}
    (h : BoundedRelationSpecialization K d e ξ x) {i : Fin n} (hi : ¬ IsAlgebraic k (x i)) : Transcendental K (ξ i) := by
  rintro ⟨p, hp0, hp⟩
  apply hi
  have h1 : aeval ξ (Polynomial.aeval (X i : MvPolynomial (Fin n) K) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact hp
  have h2 := h.1 _ h1
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at h2
  let φ : K →+* k := IntermediateField.inclusion hFieldLe2
  exact isAlgebraic_of_compatible_ringHom φ (fun _ => rfl) ⟨p, hp0, h2⟩

theorem exists_relation_of_trdeg_le_one2 {C : IntermediateField ℚ ℂ} {u v : ℂ} (h : growthRate C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · refine ⟨X 0 - X 1, ?_, by simp [huv]⟩
    intro h0
    have h2 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : C) else 0)) h0
    simp at h2
  · by_contra hno
    push Not at hno
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro H hH
      by_contra h0
      exact hno H h0 hH
    have h1 : (AlgebraicIndependent.matroid C ℂ).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      have := hind.to_subtype_range
      have e : Set.range ![u, v] = {u, v} := by
        ext z
        simp [Matrix.range_cons, Set.mem_insert_iff, eq_comm]
        exact or_comm
      rw [e] at this
      exact this
    have h2 := h1.eRk_eq_encard
    rw [Set.encard_pair huv] at h2
    have h3 : growthRate C {u, v} = 2 := h2
    rw [h3] at h
    exact absurd h (by decide)

theorem trdeg_le_of_field_map {L1 L2 : Type} [Field L1] [Field L2] [Algebra L1 ℂ] [Algebra L2 ℂ] (φ : L1 →+* L2)
    (hφ : ∀ c, algebraMap L2 ℂ (φ c) = algebraMap L1 ℂ c) (A : Set ℂ) : growthRate L2 A ≤ growthRate L1 A := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid L2 ℂ).exists_isBasis' A
  show (AlgebraicIndependent.matroid L2 ℂ).eRk A ≤ (AlgebraicIndependent.matroid L1 ℂ).eRk A
  rw [← hB.encard_eq_eRk]
  have h1 := hB.indep
  rw [AlgebraicIndependent.matroid_indep_iff] at h1
  have hind : (AlgebraicIndependent.matroid L1 ℂ).Indep B := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    unfold AlgebraicIndepOn at h1 ⊢
    rw [algebraicIndependent_iff] at h1 ⊢
    intro p hp
    have e : (algebraMap L2 ℂ).comp φ = algebraMap L1 ℂ := RingHom.ext hφ
    have h2 := h1 (MvPolynomial.map φ p) (by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, e, ← MvPolynomial.aeval_def]
      exact hp)
    exact MvPolynomial.map_injective φ φ.injective (by rw [h2, map_zero])
  exact hind.encard_le_eRk_of_subset hB.subset

theorem card_add_trdeg_le_card_add_trdeg {n : ℕ} {K C : IntermediateField ℚ ℂ} (hKC : ∀ c : K, (c : ℂ) ∈ C) {J T1 I S : Finset (Fin n)}
    (hISubset3 : I ⊆ T1) (hDisjoint22 : Disjoint S J) {t ξ : Fin n → ℂ} {w : Option (Fin n) → ℂ} {a : Fin n → Option (Fin n)}
    (hJC : ∀ i, i ∈ J → ξ i ∈ C)
    (hAbsPos3 : ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)})
    (h : (S.card : ℕ∞) + 1 ≤ growthRate C (Set.range fun i : S => t i) + growthRate C (Set.range fun i : S => ξ i)) :
    S.card + rangeTrDeg K (fun i : J => ξ i) + I.card ≤ T1.card + rangeTrDeg K ξ := by
  classical
  let remainingIndices : Finset (Option (Fin n)) := insert none ((T1 \ I).image some)
  have hRangeRankLe : growthRate C (Set.range fun i : S => t i) ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
    have hsub : ∀ z ∈ Set.range (fun i : S => t i),
        IsAlgebraic (IntermediateField.adjoin C (w '' (remainingIndices : Set (Option (Fin n))))) z := by
      rintro _ ⟨i, rfl⟩
      have hi : (i : Fin n) ∉ J := fun h => Finset.disjoint_left.mp hDisjoint22 i.2 h
      obtain ⟨ha, hti⟩ := hAbsPos3 i hi
      have hw : w (a i) ∈ w '' (remainingIndices : Set (Option (Fin n))) := by
        refine ⟨a i, ?_, rfl⟩
        cases hai : a i with
        | none => simp [remainingIndices]
        | some b => simpa [remainingIndices] using ha b hai
      have hmem : t i ∈ IntermediateField.adjoin C (w '' (remainingIndices : Set (Option (Fin n)))) :=
        IntermediateField.adjoin.mono C _ _ (Set.singleton_subset_iff.mpr hw) hti
      exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (w '' (remainingIndices : Set (Option (Fin n)))))
        (A := ℂ) ⟨t i, hmem⟩
    have h1 := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_union_algebraic_holds C ℂ _ _ hsub
    calc growthRate C (Set.range fun i : S => t i)
        ≤ growthRate C ((Set.range fun i : S => t i) ∪ w '' (remainingIndices : Set (Option (Fin n)))) :=
          (AlgebraicIndependent.matroid C ℂ).eRk_mono Set.subset_union_left
      _ = growthRate C (w '' (remainingIndices : Set (Option (Fin n)))) := h1
      _ ≤ (w '' (remainingIndices : Set (Option (Fin n)))).encard := (AlgebraicIndependent.matroid C ℂ).eRk_le_encard _
      _ ≤ (remainingIndices : Set (Option (Fin n))).encard := Set.encard_image_le _ _
      _ = (remainingIndices.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
        have h2 : remainingIndices.card ≤ (T1 \ I).card + 1 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
        exact_mod_cast h2
  set A : Set ℂ := Set.range ξ with hADef
  set B : Set ℂ := Set.range fun i : J => ξ i with hBDef
  have hBA : A ∪ B = A := Set.union_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
  have hc := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_tower_formula_holds K ℂ A B
  rw [hBA] at hc
  have hsub : ∀ z ∈ IntermediateField.adjoin K B, z ∈ C := by
    intro z hz
    have h1 : (IntermediateField.adjoin K B).toSubfield ≤ C.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact hKC c
      · exact hJC j j.2
    exact h1 hz
  let φ : IntermediateField.adjoin K B →+* C :=
    { toFun := fun c => ⟨c, hsub c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 : growthRate C A ≤ growthRate (IntermediateField.adjoin K B) A := trdeg_le_of_field_map φ (fun _ => rfl) A
  have h3 : growthRate C (Set.range fun i : S => ξ i) ≤ growthRate C A :=
    (AlgebraicIndependent.matroid C ℂ).eRk_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hξ : ((rangeTrDeg K ξ : ℕ) : ℕ∞) = growthRate K A := TorusUnlikelyIntersections.TranscendenceDegreeComparison.trDeg_toNat_cast ξ
  have hCastRankEq : ((rangeTrDeg K (fun i : J => ξ i) : ℕ) : ℕ∞) = growthRate K B := TorusUnlikelyIntersections.TranscendenceDegreeComparison.trDeg_toNat_cast _
  have key : ((S.card + 1 + rangeTrDeg K (fun i : J => ξ i) : ℕ) : ℕ∞) ≤
      (((T1 \ I).card + 1 + rangeTrDeg K ξ : ℕ) : ℕ∞) := by
    have e1 : ((S.card + 1 + rangeTrDeg K (fun i : J => ξ i) : ℕ) : ℕ∞) = (S.card : ℕ∞) + 1 + growthRate K B := by
      push_cast
      rw [hCastRankEq]
    have e2 : (((T1 \ I).card + 1 + rangeTrDeg K ξ : ℕ) : ℕ∞) = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + growthRate K A := by
      push_cast
      rw [hξ]
    rw [e1, e2]
    calc (S.card : ℕ∞) + 1 + growthRate K B
        ≤ growthRate C (Set.range fun i : S => t i) + growthRate C (Set.range fun i : S => ξ i) + growthRate K B := add_le_add h le_rfl
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) + growthRate (IntermediateField.adjoin K B) A + growthRate K B :=
          add_le_add (add_le_add hRangeRankLe (h3.trans h2)) le_rfl
      _ = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + growthRate K A := by
          rw [hc]
          ring
  have hCardAddRankLe : S.card + 1 + rangeTrDeg K (fun i : J => ξ i) ≤ (T1 \ I).card + 1 + rangeTrDeg K ξ := by exact_mod_cast key
  have hCardSdiff : (T1 \ I).card = T1.card - I.card := Finset.card_sdiff_of_subset hISubset3
  have hle : I.card ≤ T1.card := Finset.card_le_card hISubset3
  omega

theorem boundedThetaComparison_of_components (hL : ModularLevelBound) (hW : WeakDifferentialSpecialization) (hReduce11 : RationalImageAndCanonicalHeightBound) : boundedThetaComparisonData := by
  intro n δ K k x J T1 I hFieldLe2 pos hδ
  classical
  have hKc : Countable K := by
    have := pos.left_independent_input_proof
    exact Function.Injective.countable (f := fun c : K => (⟨c, hFieldLe2 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨degreeBound25, C, D, t, P, Q, R, w, a, ξ, hDeltaAux13, hCD, hCDAux, hKC, hXiAux7, hξ, hXiSpec, hQR, hQRAux, hJC, hAbsPos3⟩ :=
    hW n δ K k x J T1 I hFieldLe2 pos hδ
  have hXiApprox : BoundedRelationSpecialization K (δ ^ ex n) δ ξ x := boundedSpecialization_mono hXiAux7 hDeltaAux13
  refine ⟨ξ, hXiApprox, ?_, ?_⟩
  · intro i a' N hi h
    have hi' : ¬ IsAlgebraic k (x i) := fun h' => hi ((pos.mem i).mpr h')
    exact hL K hKc (Fin n) (δ ^ ex n) ξ (Nat.one_le_pow _ _ (by omega)) hXiApprox.2.2 i a'
      (transcendental_of_specialization hFieldLe2 hXiApprox hi') N h
  · intro S hDisjoint22 hSInput
    by_cases hS : S = ∅
    · subst hS
      have h1 : rangeTrDeg K (fun i : J => ξ i) ≤ rangeTrDeg K ξ :=
        EllipticZilberPink.TranscendenceDegreeAndGerms.trDeg_le_of_isAlgebraic_adjoin _ _ fun j => isAlgebraic_algebraMap (R := IntermediateField.adjoin K (Set.range ξ))
          (A := ℂ) ⟨ξ j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
      have h2 : I.card ≤ T1.card := Finset.card_le_card pos.sub
      simp only [Finset.card_empty]
      omega
    · have hSNonempty : Nonempty S := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact ⟨⟨i, hi⟩⟩
      have hNotMemJ : ∀ i ∈ S, i ∉ J := fun i hi hMemJ => Finset.disjoint_left.mp hDisjoint22 hi hMemJ
      have hconst : ∀ f : ℂ, D f = 0 → ∃ c : C, algebraMap C ℂ c = f := fun f hf =>
        ⟨⟨f, (hCD f).mpr hf⟩, rfl⟩
      have hA := ModularFiniteness.AlgIndependence.differential_rank_dichotomy_holds C ℂ D hconst S (fun i : S => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
        (fun i => hXiSpec i (hNotMemJ i i.2)) (fun i => hQR i) (fun i => hQRAux i)
      rcases hA with hrk | ⟨i, k', hik, hMemImage6, hx2⟩
      · apply card_add_trdeg_le_card_add_trdeg hKC pos.sub hDisjoint22 hJC hAbsPos3
        have e : (jInvariantFromQR (fun i : S => Q i) (fun i : S => R i)) = fun i : S => ξ i := by
          funext i
          rw [hξ]
          rfl
        rw [e] at hrk
        simpa using hrk
      · exfalso
        obtain ⟨H, hHSpec, hH⟩ := exists_relation_of_trdeg_le_one2 hMemImage6
        obtain ⟨G, hGSpec, hG⟩ := exists_relation_of_trdeg_le_one2 hx2
        have hR := hReduce11 C D ![t i, t k'] ![P i, P k'] ![Q i, Q k'] ![R i, R k'] H G
          (fun j => by
            fin_cases j
            · exact ⟨hXiSpec i (hNotMemJ i i.2), hQR i, (hQRAux i).1, (hQRAux i).2.1, (hQRAux i).2.2⟩
            · exact ⟨hXiSpec k' (hNotMemJ k' k'.2), hQR k', (hQRAux k').1, (hQRAux k').2.1, (hQRAux k').2.2⟩)
          hHSpec hGSpec (by simpa using hH) (by
            have e : jInvariantFromQR ![Q i, Q k'] ![R i, R k'] = ![jInvariantFromQR Q R i, jInvariantFromQR Q R k'] := by
              funext j
              fin_cases j <;> rfl
            rw [e]
            exact hG)
        obtain ⟨N, -, hN⟩ := hR
        have e0 : jInvariantFromQR ![Q i, Q k'] ![R i, R k'] 0 = ξ i := by rw [hξ]; rfl
        have e1 : jInvariantFromQR ![Q i, Q k'] ![R i, R k'] 1 = ξ k' := by rw [hξ]; rfl
        rw [e0, e1] at hN
        exact hSInput i i.2 k' k'.2 (fun h => hik (Subtype.ext h)) N hN

theorem boundedThetaComparison_of_weak (hW : BoundedDifferentialLift → LogarithmExistence → WeakDifferentialSpecialization) : BoundedDifferentialLift → RationalImageAndCanonicalHeightBound → LogarithmExistence → ExistsFrobFrameOperator → boundedThetaComparisonData :=
  fun d r l p => boundedThetaComparison_of_components (dual_bound_of_inputs r l p) (hW d l) r

end

end EffectiveModularRelations.C
