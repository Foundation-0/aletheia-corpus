/- Reading edition
Identifies equivariant maps with blocks of direct sum endomorphisms. A bound for
generators in reduced form yields bounded generators for the equivariant maps.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.DirectSumHomBlocks
open Matrix
open Fintype (card)
open Siegel2 (LaurentPoly)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem weighted_condition_direct_sum {c : ℝ} {Q : Matrix ι ι ℝ} {Q' : Matrix κ κ ℝ} {w : ι → ℝ} {w' : κ → ℝ}
    (h : LaurentPoly c Q w) (h' : LaurentPoly c Q' w') : LaurentPoly c (fromBlocks Q 0 0 Q') (Sum.elim w w') := by
  obtain ⟨s, p, e, q⟩ := h
  obtain ⟨s', p', e', q'⟩ := h'
  refine ⟨s.fromBlocks (by simp) s', ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact p i
    · exact p' i
  · rintro (i | i) (j | j)
    · simpa using e i j
    · simpa using (p i).le
    · simpa using (p' i).le
    · simpa using e' i j
  · intro m
    have hm := q (m ∘ Sum.inl)
    have hm' := q' (m ∘ Sum.inr)
    have key : m ⬝ᵥ fromBlocks Q 0 0 Q' *ᵥ m =
        (m ∘ Sum.inl) ⬝ᵥ Q *ᵥ (m ∘ Sum.inl) + (m ∘ Sum.inr) ⬝ᵥ Q' *ᵥ (m ∘ Sum.inr) := by
      simp only [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec,
        add_zero, zero_add, Function.comp_apply]
    rw [key, Fintype.sum_sum_type, mul_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hm hm'

theorem lower_left_intertwines {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : M * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * M) :
    M.toBlocks₂₁ * A = D' * M.toBlocks₂₁ := by
  have := congrArg toBlocks₂₁ h
  rw [← fromBlocks_toBlocks M] at this
  simpa [fromBlocks_multiply] using this

theorem intertwines_of_lower_left {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (C : Matrix κ ι R) (h : C * A = D' * C) :
    fromBlocks 0 0 C 0 * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * fromBlocks 0 0 C 0 := by
  simp [fromBlocks_multiply, h]

variable {Γ : Type} [Group Γ] {L : LatticeRepresentationData Γ ι} {L' : LatticeRepresentationData Γ κ} {Δ : Subgroup Γ}

theorem cast_lower_left_block {R : Type} [Ring R] (b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : intMatrixCast4 R b.toBlocks₂₁ = (intMatrixCast4 R b).toBlocks₂₁ := by
  ext; rfl

theorem cast_lower_left_embedding {R : Type} [Ring R] (a : Matrix κ ι ℤ) :
    intMatrixCast4 R (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = fromBlocks 0 0 (intMatrixCast4 R a) 0 := by
  simp [intMatrixCast4, fromBlocks_map]

theorem lower_left_mem_hom {b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hb : b ∈ Hom (L.sum2 L') (L.sum2 L') Δ) :
    b.toBlocks₂₁ ∈ Hom L L' Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [cast_lower_left_block]; exact lower_left_intertwines (intMatrixCast4 ℝ b) hb.1
  · rw [cast_lower_left_block]; exact lower_left_intertwines (intMatrixCast4 ProfiniteIntegers b) (hb.2 s hs)

theorem lower_left_embedding_mem_hom {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' Δ) :
    (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) ∈ Hom (L.sum2 L') (L.sum2 L') Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [cast_lower_left_embedding]; exact intertwines_of_lower_left (intMatrixCast4 ℝ a) ha.1
  · rw [cast_lower_left_embedding]; exact intertwines_of_lower_left (intMatrixCast4 ProfiniteIntegers a) (ha.2 s hs)

def low : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ →+ Matrix κ ι ℤ where
  toFun M := M.toBlocks₂₁
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem direct_sum_transpose_mul_form (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ) :
    (L.sum2 L').jᵀ * intMatrixCast4 ℝ (fromBlocks E 0 0 E') = fromBlocks (L.jᵀ * intMatrixCast4 ℝ E) 0 0 (L'.jᵀ * intMatrixCast4 ℝ E') := by
  simp [LatticeRepresentationData.sum2, intMatrixCast4, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_map]

end TorsionPoints2.P.DirectSumHomBlocks

open TorsionPoints2 Matrix in
theorem TorsionPoints2.P.joint_consequence_of_inputs (hBase23 : TorsionPoints2.HomSaturationAndIsometricMatchLaws) (hThird4 : TorsionPoints2.IntegralAdjointsAndTraceNondegeneracy) (hJoint7 : TorsionPoints2.ReducedFormGeneratorBound) : TorsionPoints2.SmallHomSetStatement := by
  unfold SmallHomSetStatement ForallSchemePairs
  intro Γ ι κ _ _ _ _ _ L L' R N c χ E E' w w' Δ hR hcard hc hc' hE hEProp hw hw' hP
  have hRel := (hBase23 Γ ι κ L L').2.2.2.2 χ E E' hE hEProp
  have hA := (hThird4 Γ (ι ⊕ κ) (L.sum2 L') χ _ Δ hRel).1
  have hS := hJoint7 (ι ⊕ κ) R N c ((L.sum2 L').jᵀ * intMatrixCast4 ℝ (fromBlocks E 0 0 E')) (Sum.elim w w')
    (Hom (L.sum2 L') (L.sum2 L') Δ) hR (by rw [Fintype.card_sum]; exact hcard) hc hc'
    (by rw [TorsionPoints2.P.DirectSumHomBlocks.direct_sum_transpose_mul_form]; exact TorsionPoints2.P.DirectSumHomBlocks.weighted_condition_direct_sum hw hw') hA hP
  intro a ha
  have h2 := AddSubgroup.mem_map_of_mem TorsionPoints2.P.DirectSumHomBlocks.low (hS (TorsionPoints2.P.DirectSumHomBlocks.lower_left_embedding_mem_hom ha))
  rw [AddMonoidHom.map_closure] at h2
  have h3 : TorsionPoints2.P.DirectSumHomBlocks.low (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = a := toBlocks_fromBlocks₂₁ _ _ _ _
  rw [h3] at h2
  refine AddSubgroup.closure_mono ?_ h2
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  exact ⟨TorsionPoints2.P.DirectSumHomBlocks.lower_left_mem_hom hb, fun i j => hb' (Sum.inr i) (Sum.inl j)⟩
