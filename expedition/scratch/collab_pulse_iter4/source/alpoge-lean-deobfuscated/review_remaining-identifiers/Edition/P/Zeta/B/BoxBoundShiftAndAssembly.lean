/- Reading edition
Proves monotonicity and weight-transport lemmas for the box bound predicate, identifies
bounded steps of reversed shifted profiles with rescaled heights, and assembles box bounds
over all labels.
-/

module

public import P.Zeta.P.ProfileLabelBucketing
public import P.Zeta.S.SigmaBoxBoundCombination
public import P.Zeta.G.GridWeightShiftIdentities
public import P.Zeta.B.BoxBoundReindexing

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open ZeroEstimates ZeroEstimates.Field.Quantitative2
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem boxBound_mono {w : Setup2 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : InfiniteDepthScaling} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.VanishingWeightsFamily sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (hIndexJ : conjugateBoxSumApprox w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    conjugateBoxSumApprox w J R' D' ε' := by
  intro X hX
  obtain ⟨y, hy, hd⟩ := hIndexJ X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hD⟩,
    hd.trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩

noncomputable def shiftedHeight3 (h η : ℝ) (K s depth2 : ℕ) : ℝ :=
  h * Real.exp ((((K : ℤ) - s - depth2 : ℤ) : ℝ) * η)

theorem toBoundedStep_reversedProfile_eq {K s depth2 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (G : ℤ → ℕ)
    (hG : ∀ k, G k ≠ 0 → 0 ≤ k ∧ k < depth2) (hs : s + depth2 ≤ K) :
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile K s (reverseShift depth2 G))) h η =
      WeightSystem.toBoundedStep (WeightSystem.indicatorBelow G) (shiftedHeight3 h η K s depth2) η := by
  have e : reverseShift depth2 G = fun j : ℕ => G ((depth2 : ℤ) - 1 - j) := rfl
  rw [e, reversedProfile_reverse_eq_shift K s depth2 G hG hs, shiftedHeight3, ← to_bounded_step_shift (WeightSystem.indicatorBelow G) hh hη]
  rfl

theorem toBoundedStep_profileAssignment_eq (D : ProfileCodeData F) (e : ι → F) (num start : ι → ℕ) (component2 : ι → (L ≃ₐ[ℚ] L))
    {K depth2 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < depth2) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < depth2)
    (hs : ∀ k, start k + depth2 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k)))
    (ν : Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k))) (τ' : L ≃ₐ[ℚ] L) :
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile K (start k) (profileAssignment L D num component2 depth2 ⟨k, a, r, ν⟩ τ'))) h η =
      WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ'))
        (shiftedHeight3 h η K (start k) depth2) η := by
  have hG : ∀ i, combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ' i ≠ 0 → 0 ≤ i ∧ i < depth2 := by
    intro i hi
    rcases ν with t | t
    · simp only [combineProfiles] at hi
      split_ifs at hi with hτ
      · exact hg _ _ _ hi
      · exact absurd rfl hi
    · exact hg' _ _ _ _ hi
  have hIndexJ : profileAssignment L D num component2 depth2 ⟨k, a, r, ν⟩ τ' =
      reverseShift depth2 (combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ') := by
    rcases ν with t | t
    · simp only [profileAssignment, combineProfiles]
      split_ifs <;> rfl
    · rfl
  rw [hIndexJ]
  exact toBoundedStep_reversedProfile_eq hh hη _ hG (hs k)

def sigmaLabelEquiv (D : ProfileCodeData F) (num : ι → ℕ) :
    (Σ b : (Σ k : ι, F × Fin (D.Q (num k))), Fin (D.rowCount (num b.1)) ⊕ Fin (D.GaloisTransferData (num b.1))) ≃ LabelIndex D num where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  invFun n := ⟨⟨n.1, n.2.1, n.2.2.1⟩, n.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem boxBound_of_eq_weights {w : Setup2 L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : InfiniteDepthScaling} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (haEq2 : a = a') {R D ε : ℝ}
    (hP : ∀ J' : ∀ α, w.VanishingWeightsFamily sc (q α) (a' α), conjugateBoxSumApprox w J' R D ε) (J : ∀ α, w.VanishingWeightsFamily sc (q α) (a α)) :
    conjugateBoxSumApprox w J R D ε := by
  subst haEq2
  exact hP J

theorem boxBound_labels_assemble (D : ProfileCodeData F) (e : ι → F) (num start : ι → ℕ) (component2 : ι → (L ≃ₐ[ℚ] L))
    {K depth2 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < depth2) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < depth2)
    (hs : ∀ k, start k + depth2 ≤ K) (w : Setup2 L) (sc : InfiniteDepthScaling) (q : ℕ) [NeZero q] {R ε : ℝ}
    (columnBound2 : ι → ℝ)
    (hcol : ∀ k, ∀ J : ∀ ν : Fin (D.rowCount (num k)) ⊕ Fin (D.GaloisTransferData (num k)), w.VanishingWeightsFamily sc ((fun _ => q) ν)
        fun τ' => WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ'))
          (shiftedHeight3 h η K (start k) depth2) η,
      conjugateBoxSumApprox w J R (columnBound2 k) ε)
    (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * R ≤ sc.T)
    (hN : (Fintype.card (LabelIndex D num) : ℝ) ≤ sc.T) (hExpNonneg3 : w.supportedSet ^ 10 ≤ sc.T)
    (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (J : ∀ n : LabelIndex D num, w.VanishingWeightsFamily sc ((fun _ => q) n) fun τ' =>
      WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (reversedProfile K (start n.1) (profileAssignment L D num component2 depth2 n τ'))) h η) :
    conjugateBoxSumApprox w J (2 * w.supportedSet * Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) * R + 1)
      (∑ k, (Fintype.card F * D.Q (num k) : ℕ) * columnBound2 k + w.supportedSet * sc.T ^ 3)
      (4 * w.supportedSet * (ε + 1 / sc.T)) := by
  have hb : ∀ b : (Σ k : ι, F × Fin (D.Q (num k))),
      conjugateBoxSumApprox w (fun ν : Fin (D.rowCount (num b.1)) ⊕ Fin (D.GaloisTransferData (num b.1)) => J (sigmaLabelEquiv D num ⟨b, ν⟩)) R (columnBound2 b.1) ε := by
    rintro ⟨k, x, r⟩
    refine boxBound_of_eq_weights L (a' := fun ν τ' => WeightSystem.toBoundedStep (WeightSystem.indicatorBelow
      (combineProfiles L (D.g (num k)) (D.g' (num k)) (component2 k) ν τ')) (shiftedHeight3 h η K (start k) depth2) η) ?_ (hcol k) _
    funext ν τ'
    exact toBoundedStep_profileAssignment_eq L D e num start component2 hh hη hg hg' hs k x r ν τ'
  have hN' : (Fintype.card (Σ b : (Σ k : ι, F × Fin (D.Q (num k))),
      Fin (D.rowCount (num b.1)) ⊕ Fin (D.GaloisTransferData (num b.1))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_congr (sigmaLabelEquiv D num)]
    exact hN
  have hS := boxBound_sigma_combine w (fun b ν => J (sigmaLabelEquiv D num ⟨b, ν⟩)) (fun b => columnBound2 b.1) hR hε hRT hN' hExpNonneg3 hΛ hb
  have hsum : ∑ b : (Σ k : ι, F × Fin (D.Q (num k))), columnBound2 b.1 =
      ∑ k, ((Fintype.card F * D.Q (num k) : ℕ) : ℝ) * columnBound2 k := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hS
  exact BoxBoundReindex.boxBound_of_equiv (sigmaLabelEquiv D num) J hS

end ZetaTheory.ParameterEstimates
