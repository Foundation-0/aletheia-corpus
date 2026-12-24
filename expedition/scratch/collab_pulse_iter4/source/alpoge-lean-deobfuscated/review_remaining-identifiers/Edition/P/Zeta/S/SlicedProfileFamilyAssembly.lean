/- Reading edition
Treats a family of weight tables agreeing with shifted profiles on good slices and with
zero or slice-count profiles elsewhere, and derives a conclusion for that sliced
decomposition under admissibility hypotheses.
-/

module

public import P.Analytic.F.FiveModulePublicReexport

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.SliceAssembly

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

open Classical in
theorem sliced_profile_assembly {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}
    (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) {D : ℕ} (hD : 0 < D) (hEtaLeInvD : η ≤ 1 / D)
    (p n : ℕ) [Fact p.Prime] (hUpper13 : k ≤ n) {T : Type} [Fintype T] [DecidableEq T] (τ : T)
    (A : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D → T → ℕ → ℝ → ℝ≥0)
    (hA : ∀ x, (x.1.2, x.2) ∈ goodSliceSet k r D (64 * k) → A x τ = profile2 f h η x.1.1)
    (hA₀ : ∀ x τ', (x.1.2, x.2) ∈ goodSliceSet k r D (64 * k) → τ' ≠ τ →
      A x τ' = WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun _ => 0) h η)
    (hA₁ : ∀ x τ', (x.1.2, x.2) ∉ goodSliceSet k r D (64 * k) →
      A x τ' = WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k)
        (tiltedProfileWeights (n := k) f h η r h x.1.1 (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) :
    ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, ZeroEstimates.Cone.logDistanceSq p n
        (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h x.1.1.1
          (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) (A x.1 x.2) ≤
      (N : ℝ) * k * M * (r + 1) * Fintype.card T * 4 * k := by
  classical
  have hz : fullSliceCount (0 : ℕ → ℝ → ℝ≥0) h η n = fun _ => 0 := by
    funext k'
    simp only [fullSliceCount]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    have hlt : h * Real.exp (k' * η) < h * Real.exp ((k' + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hh
    have h1 := hj _ hlt le_rfl
    simp at h1
  have hnn : ∀ a b : ℕ → ℝ → ℝ≥0, 0 ≤ ZeroEstimates.Cone.logDistanceSq p n a b := fun a b =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hSelfZero : ∀ a : ℕ → ℝ → ℝ≥0, ZeroEstimates.Cone.logDistanceSq p n a a = 0 := fun a =>
    Finset.sum_eq_zero fun _ _ => by simp [AuxiliaryTheory.CoordinateModels.logDistSq]
  have hPointwise : ∀ (x : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) (τ' : T),
      ZeroEstimates.Cone.logDistanceSq p n (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) (A x τ') ≤
        ZeroEstimates.Cone.logDistanceSq p n (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2)
          (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h x.1.1
            (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) := by
    intro x τ'
    by_cases hx : (x.1.2, x.2) ∈ goodSliceSet k r D (64 * k)
    · have hx' := hx
      simp only [goodSliceSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      obtain ⟨hi, hα, hα'⟩ := hx'
      by_cases ht : τ' = τ
      · rw [if_pos ht, ht, hA x hx,
          slice_tilted_eq_one f hAdmissible22 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα hα', hSelfZero]
        exact hnn _ _
      · rw [if_neg ht, hA₀ x τ' hx ht,
          slice_tilted_of_lower_bound f hAdmissible22 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα, hz]
    · rw [hA₁ x τ' hx]
  calc _ ≤ ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, ZeroEstimates.Cone.logDistanceSq p n
          (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2)
          (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) h η n)) h η) :=
        Finset.sum_le_sum fun x _ => hPointwise x.1 x.2
    _ = ∑ y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ τ' : T, ∑ α : Fin D, ZeroEstimates.Cone.logDistanceSq p n
          (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) α)
          (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) α) h η n)) h η) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ ≤ ∑ _y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ elem2 : T, (4 * k : ℝ) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun τ' _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun a : ℕ => ZeroEstimates.Cone.logDistanceSq p n
          (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) a)
          (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) a) h η n)) h η)) D).le.trans
          (sum_slice_subspaceDist_bound f hAdmissible22 hβ₀ hh hη hr hk y.1 _ hD hEtaLeInvD p n hUpper13).1
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end ZetaTheory.GridApproximation.SliceAssembly
