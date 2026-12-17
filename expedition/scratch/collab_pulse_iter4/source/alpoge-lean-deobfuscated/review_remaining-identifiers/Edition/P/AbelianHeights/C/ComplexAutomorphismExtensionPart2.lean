/- Reading edition
Uses equal cardinality of transcendence bases of ℂ over countable subfields to extend
Q̄-embeddings of countable fields to automorphisms of ℂ, and identifies the image as the
fixed elements.
-/

module
public import P.AbelianHeights.A.AutomorphismExtensionProof

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace ComplexAutExtension
open Cardinal Polynomial IntermediateField

variable [Algebra AlgebraicNumbers3 ℂ]

def equivFieldRange2 {X : Type} [Field X] [Algebra AlgebraicNumbers3 X] (j : X →ₐ[AlgebraicNumbers3] ℂ) : X ≃ₐ[AlgebraicNumbers3] j.fieldRange :=
  AlgEquiv.ofBijective (j.codRestrict j.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    ⟨fun _ _ h => j.toRingHom.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

theorem transcendenceBasis_card_eq {A : IntermediateField AlgebraicNumbers3 ℂ} [Countable A] {s : Set ℂ}
    (hs : IsTranscendenceBasis A ((↑) : s → ℂ)) : #s = #ℂ :=
  (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs Cardinal.mk_le_aleph0
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)).symm

theorem extend2 (hX : ExtendsAlongTranscendence) (B : IntermediateField AlgebraicNumbers3 ℂ) [Countable B] (j : B →ₐ[AlgebraicNumbers3] ℂ) :
    ∃ σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ, ∀ x : B, σ x = j x := by
  haveI : Countable j.fieldRange := Countable.of_equiv B (equivFieldRange2 j).toEquiv
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis j.fieldRange ℂ
  obtain ⟨e⟩ := Cardinal.eq.1 ((transcendenceBasis_card_eq hs).trans (transcendenceBasis_card_eq ht).symm)
  obtain ⟨σ, hσ, -⟩ := hX B j.fieldRange (equivFieldRange2 j) s t _ _ hs ht e
  exact ⟨σ, fun x => hσ x⟩

theorem exists_automorphism_conjugating_embeddings (hX : ExtendsAlongTranscendence) (E : Type) [Field E] [Algebra AlgebraicNumbers3 E] [Countable E] (i i' : E →ₐ[AlgebraicNumbers3] ℂ) :
    ∃ σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ, ∀ y, σ (i y) = i' y := by
  haveI : Countable i.fieldRange := Countable.of_equiv E (equivFieldRange2 i).toEquiv
  obtain ⟨σ, hσ⟩ := extend2 hX i.fieldRange (i'.comp (equivFieldRange2 i).symm.toAlgHom)
  refine ⟨σ, fun y => ?_⟩
  have h := hσ (equivFieldRange2 i y)
  rw [show ((equivFieldRange2 i y : i.fieldRange) : ℂ) = i y from rfl] at h
  simpa using h

theorem mem_range_of_fixed_by_stabilizer (hX : ExtendsAlongTranscendence) (E : Type) [Field E] [Algebra AlgebraicNumbers3 E] [Countable E]
    (i : E →ₐ[AlgebraicNumbers3] ℂ) (a : ℂ) (ha : ∀ σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ, (∀ y, σ (i y) = i y) → σ a = a) : a ∈ Set.range i := by
  by_contra hna
  set A := i.fieldRange
  haveI : Countable A := Countable.of_equiv E (equivFieldRange2 i).toEquiv
  have hA : ∀ x : ℂ, x ∈ A → x ∈ Set.range i := fun x hx => AlgHom.mem_fieldRange.1 hx
  have hmem : ∀ y, i y ∈ A := fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩
  by_cases halg : IsAlgebraic A a
  ·
    have hint : IsIntegral A a := halg.isIntegral
    have hDegGtOne : 1 < (minpoly A a).natDegree := by
      refine lt_of_le_of_ne (minpoly.natDegree_pos hint) fun h => hna ?_
      obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h.symm
      exact hA a (hy ▸ y.2)
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ (minpoly A a).aroots ℂ, b ≠ a := by
      by_contra h
      push_neg at h
      have hnd : ((minpoly A a).aroots ℂ).Nodup :=
        nodup_roots ((minpoly.irreducible hint).separable.map)
      have hcard : ((minpoly A a).aroots ℂ).card = (minpoly A a).natDegree := by
        rw [aroots_def, IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      have h1 := Multiset.nodup_iff_count_le_one.1 hnd a
      rw [Multiset.count_eq_card.2 fun x hx => (h x hx).symm, hcard] at h1
      omega
    have hCountable : Countable (adjoin A {a}) := by
      have h := cardinalMk_adjoin_le A {a}
      refine Cardinal.mk_le_aleph0_iff.1 (h.trans ?_)
      simp [Cardinal.mk_le_aleph0]
    let j := (algHomAdjoinIntegralEquiv A hint).symm ⟨b, hb⟩
    obtain ⟨σ, hσ⟩ := exists_automorphism_conjugating_embeddings hX (adjoin A {a}) ((adjoin A {a}).val.restrictScalars AlgebraicNumbers3) (j.restrictScalars AlgebraicNumbers3)
    have hSigmaEq14 : σ a = b := by
      have h := hσ (AdjoinSimple.gen A a)
      simpa [j, algHomAdjoinIntegralEquiv_symm_apply_gen] using h
    refine hba (hSigmaEq14 ▸ ha σ fun y => ?_)
    have h := hσ (algebraMap A (adjoin A {a}) ⟨i y, hmem y⟩)
    simpa using h
  ·
    obtain ⟨t, hat, hTBasis⟩ := exists_isTranscendenceBasis_superset (R := A) (s := {a})
      (algebraicIndependent_unique_type_iff.2 (by unfold Transcendental; simpa using halg))
    obtain ⟨a₂, ha₂, hNe⟩ : ∃ a₂ ∈ t, a₂ ≠ a := by
      by_contra h
      push_neg at h
      have hc : t.Countable := (Set.countable_singleton a).mono fun x hx => h x hx
      haveI := hc.to_subtype
      have h1 : #t ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [transcendenceBasis_card_eq hTBasis, Cardinal.mk_complex] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨σ, hSigmaEq, hSigmaBasis⟩ := hX A A (AlgEquiv.refl) t t _ _ hTBasis hTBasis
      (Equiv.swap ⟨a, hat (Set.mem_singleton a)⟩ ⟨a₂, ha₂⟩)
    have hSigmaEq14 : σ a = a₂ := by
      have h := hSigmaBasis ⟨a, hat (Set.mem_singleton a)⟩
      simpa using h
    refine hNe (hSigmaEq14 ▸ ha σ fun y => ?_)
    exact hSigmaEq ⟨i y, hmem y⟩

theorem complex_aut_extension_of_basis (hX : ExtendsAlongTranscendence) : galoisCountableStatement := by
  unfold galoisCountableStatement ComplexAutExtension
  intro _ E _ _ _ i
  exact ⟨fun a ha => mem_range_of_fixed_by_stabilizer hX E i a ha, fun i' => exists_automorphism_conjugating_embeddings hX E i i'⟩

end ComplexAutExtension

public theorem complex_aut_extension : galoisCountableStatement :=
  ComplexAutExtension.complex_aut_extension_of_basis ComplexAutExtension.extends_along_transcendence

end ArithmeticCore.AbelianHeights2.Dual
