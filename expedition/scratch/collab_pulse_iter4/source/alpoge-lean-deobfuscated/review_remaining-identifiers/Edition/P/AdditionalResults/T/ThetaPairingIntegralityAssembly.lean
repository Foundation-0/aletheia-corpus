/- Reading edition
Identifies the real pairing of integer vectors with the integer bilinear form and shows
half lattice points are dual, then combines these with several analytic inputs into a
pairing integrality statement.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

namespace ThetaMatrixArithmetic
open Matrix

private lemma pairing_intCast_eq_dotProduct {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    logDeriv2 E (augmentedCoords a) (augmentedCoords b) = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
  simp [logDeriv2, augmentedCoords, dotProduct, mulVec, Matrix.map_apply]

private lemma dual_half_of_even_lattice {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ))
    (hL : ∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) (a : ι → ℤ) : Dual E L (survives 2 a) := by
  intro b hb
  obtain ⟨b', rfl⟩ := hL b hb
  refine ⟨a ⬝ᵥ E *ᵥ b', ?_⟩
  rw [← pairing_intCast_eq_dotProduct]
  have h1 : survives 2 a = (1 / 2 : ℝ) • augmentedCoords a := by
    ext i; simp [survives, augmentedCoords]; ring
  have h2 : augmentedCoords (2 • b') = (2 : ℝ) • augmentedCoords b' := by
    ext i; simp [augmentedCoords]
  rw [h1, h2]
  simp only [logDeriv2, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem pairing_integrality_of_inputs : FirstAuxIndex → hTwoLeC → FieldEmbeddingTransfer → DiagonalAbsoluteValueEstimates → ValuativeCertificate → DualPairingDenominatorBound := by
  intro hA1 hAProp hCLe hCompat hDBound ι _ _
  obtain ⟨c, hc⟩ := hCLe (Fintype.card ι)
  refine ⟨c, ?_⟩
  intro E J θ k _ η L N' ω W hθ hdom hN' hLogBound hTwoLogLe hω hOmegaAux hWAux hW
  have hOmegaNe : augmentedCoords ω ≠ 0 := by
    intro h
    apply hOmegaAux
    funext i
    simpa [augmentedCoords] using congrFun h i
  have hs : 0 < normSq2 E J (augmentedCoords ω) := hθ.right_base_of_compatible_forms.pos _ hOmegaNe
  obtain ⟨M, hM, hineq, hbound⟩ :=
    hc (Module.finrank ℚ k) η (normSq2 E J (augmentedCoords ω)) hdom.nonneg hs
  have hDualSeq : ∀ y : Fin (2 * M ^ Fintype.card ι + 1) → ι → ℝ, (∀ i, Dual E L (y i)) →
      ∃ ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ, ξ ≠ 0 ∧
        ∀ x ∈ W, ∑ i, ξ i * twistedTranslate E (y i) θ x = 0 := by
    intro y hy
    exact hCompat ι E J _ (fun i => twistedTranslate E (y i) θ) L N' ω W hN' hLogBound
      (fun i => (hA1 ι E J).2.1 (y i) θ hθ.holomorphic) hW
      (hAProp ι E J θ k η L N' M ω y hθ hdom hN' hLogBound hω hOmegaAux hWAux hM hy hineq)
  obtain ⟨a, ha⟩ := hdom.ne
  obtain ⟨δ, hDeltaPos, hδr, hδ⟩ :=
    hDBound ι E θ L W _ hθ.right_base_of_compatible_forms.fiberPerm ⟨survives 2 a, dual_half_of_even_lattice E L hTwoLogLe a, ha⟩ hDualSeq
  refine ⟨δ, hDeltaPos, ?_, hδ⟩
  have hle : δ ≤ 2 * M ^ Fintype.card ι := by omega
  calc (δ : ℝ) ≤ ((2 * M ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hle
    _ = 2 * (M : ℝ) ^ Fintype.card ι := by push_cast; ring
    _ ≤ _ := hbound

end ThetaMatrixArithmetic
