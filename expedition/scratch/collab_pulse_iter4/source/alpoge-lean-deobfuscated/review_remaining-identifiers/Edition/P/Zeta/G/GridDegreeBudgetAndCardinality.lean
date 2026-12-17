/- Reading edition
Shows nonnegativity and a two-part split of the stage degree budget for grid profiles and
bounds the combined index cardinality by the full product and by the special part alone.
-/

module

public import P.Zeta.C.CombinedShiftedGridProfiles
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

theorem stage_degree_bound_nonneg {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) {E : ℝ} (hh : 0 ≤ h)
    (hη : 0 < η) (hE : 0 ≤ E) : 0 ≤ stageDegreeBound2 h η m f e E := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) := fun α =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  unfold stageDegreeBound2
  refine add_nonneg (mul_nonneg hh (Finset.sum_nonneg fun α _ => ?_)) (mul_nonneg (mul_nonneg hh (Nat.cast_nonneg _)) hE)
  exact mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))

theorem stage_degree_bound_split {h η : ℝ} {m r : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ)
    (E : ℝ) (hf : ∀ ℓ k, f ℓ k ≤ m) (hr : r < m) :
    stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E =
      h * (∑ α : Setup3 m r Λ, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α)) η m 0 (topScaleIndex η)) * (side * Real.log 2) +
        h * (∑ i : InteriorBandIndex m r Λ, WeightSystem.wt (WeightSystem.indicatorBelow (hPSpec5 f (Sum.inr i))) η m 0 (topScaleIndex η)) *
          (side * Real.log 2) +
        h * Fintype.card (Λ × Fin (m + 1)) * E := by
  have hWeightProduct : ∀ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (if m ≤ (α.2 : ℕ) + r then WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (side * Real.log 2) else 0) +
      (if 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m then
        WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (side * Real.log 2) else 0) := by
    intro α
    by_cases h0 : (α.2 : ℕ) = 0
    · have hd : ∀ k, shiftedProfile3 m f α k = 0 := fun k => by
        simp only [shiftedProfile3]
        have := hf α.1 k
        omega
      have hz : WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) = 0 := by
        unfold shiftedWeightSystem
        simp only [WeightSystem.wt, WeightSystem.indicatorBelow, hd]
        simp
      rw [hz]
      simp
    · rw [if_neg h0]
      by_cases hk : m ≤ (α.2 : ℕ) + r
      · rw [if_pos hk, if_neg (by omega)]
        ring
      · rw [if_neg hk, if_pos (by omega)]
        ring
  have hK : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r),
      WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (side * Real.log 2) =
      (∑ α : Setup3 m r Λ, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α)) η m 0 (topScaleIndex η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r) _
      (fun α => by simp)]
    rfl
  have hD : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m),
      WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) * (side * Real.log 2) =
      (∑ i : InteriorBandIndex m r Λ, WeightSystem.wt (WeightSystem.indicatorBelow (hPSpec5 f (Sum.inr i))) η m 0 (topScaleIndex η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m) _
      (fun α => by simp)]
    rfl
  have hsum : ∑ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (∑ α : Setup3 m r Λ, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α)) η m 0 (topScaleIndex η)) * (side * Real.log 2) +
      (∑ i : InteriorBandIndex m r Λ, WeightSystem.wt (WeightSystem.indicatorBelow (hPSpec5 f (Sum.inr i))) η m 0 (topScaleIndex η)) * (side * Real.log 2) := by
    rw [Finset.sum_congr rfl (fun α _ => hWeightProduct α), Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, hK, hD]
  unfold stageDegreeBound2
  rw [hsum]
  ring

theorem card_sum_le_card_prod (m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] :
    Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
  refine Fintype.card_le_of_injective (Sum.elim Subtype.val Subtype.val) ?_
  rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
  · subst hab
    rfl
  · subst hab
    omega
  · subst hab
    omega
  · subst hab
    rfl

theorem card_sum_le_mul_card_special {cp : ℝ} (hcp : 0 < cp) {m r : ℕ} (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (hm : cp * m ≤ 3 * r) (hr : r < m) :
    (Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ) : ℝ) ≤ 3 / cp * Fintype.card (Setup3 m r Λ) := by
  have hL : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
  have h1 : (Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ) : ℝ) ≤ (m + 1) * Fintype.card Λ := by
    have h := card_sum_le_card_prod m r Λ
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : (Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ) : ℝ) ≤ ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  have h2 : ((r : ℝ) + 1) * Fintype.card Λ ≤ Fintype.card (Setup3 m r Λ) := by
    have hinj : Function.Injective (fun p : Λ × Fin (r + 1) =>
        (⟨(p.1, ⟨m - r + p.2, by have := p.2.isLt; omega⟩), by
          show m ≤ m - r + (p.2 : ℕ) + r
          omega⟩ : Setup3 m r Λ)) := by
      intro p q h
      have h1 := congrArg (fun x : Setup3 m r Λ => x.1.1) h
      have h2 := congrArg (fun x : Setup3 m r Λ => (x.1.2 : ℕ)) h
      simp only at h1 h2
      exact Prod.ext h1 (Fin.ext (by omega))
    have h := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : ((Fintype.card Λ * (r + 1) : ℕ) : ℝ) ≤ Fintype.card (Setup3 m r Λ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hrm : (r : ℝ) < m := by exact_mod_cast hr
  have hCpLtThree : cp < 3 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc hm0.le
    linarith
  have h3 : cp * ((m + 1) * Fintype.card Λ) ≤ 3 * ((r + 1) * Fintype.card Λ) := by
    have h4 : cp * (m + 1) ≤ 3 * (r + 1) := by linarith
    have := mul_le_mul_of_nonneg_right h4 hL
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hcp]
  have h5 := mul_le_mul_of_nonneg_right h1 hcp.le
  linarith

end ZetaTheory.DefectVanishesOn.GridAssembly
