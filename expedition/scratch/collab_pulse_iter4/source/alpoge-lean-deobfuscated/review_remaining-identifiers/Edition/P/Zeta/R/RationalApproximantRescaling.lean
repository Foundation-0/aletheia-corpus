/- Reading edition
Extends rational approximant families to greater depths without changing their values and
rescales decreasing profiles with explicit adjustments to approximation bounds.
-/

module

public import P.ZeroEstimates.W.WeightedBoxSumsOfApproximants
public import P.ZeroEstimates.F.FiltrationHeightAndDiscretization

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ApproximantRescaling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem exists_approximant_of_depth_le {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {j n : ℕ}
    (ha : IsDecreasingProfile j a) (hjn : j ≤ n) {R B e τ ε : ℝ} (J : w.RationalApproximantFamily ω β q j a R B e τ ε) :
    ∃ J' : w.RationalApproximantFamily ω β q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, outputNode := J.outputNode, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  have hNames := J.names X hX
  unfold ZeroEstimates.Field.Quantitative2.Setup2.EncodesPermutation at hNames ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hNames le_rfl fun P _ hP E hE => ?_
  have hENondegAndError : Uniform2 E ∧ prob (fun o => E o ≠ w.evalOrZero P n (lift2 (w.galoisConjugateBasis β) (X o))) ≤ τ := hE
  have hCompNondeg : Uniform2 (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j ∘ E) := hENondegAndError.1.comp (balanced_reduce (p := (P : ℕ)) hjn)
  have hGatherLiftEqImp : ∀ o, E o = w.evalOrZero P n (lift2 (w.galoisConjugateBasis β) (X o)) →
      (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j ∘ E) o = w.evalOrZero P j (lift2 (w.galoisConjugateBasis β) (X o)) := by
    intro o h
    simp only [Function.comp_apply, h, AuxiliaryTheory.PrimeCoordinates.reduce2]
    rw [ZMod.natCast_val]
    by_cases hP' : P ∈ w.SubFamily
    · rw [← w.castHom_gatherAt hP' hjn, ZMod.castHom_apply]
    · simp [ZeroEstimates.Field.Quantitative2.Setup2.evalOrZero, hP']
  have hpr : prob (fun o => (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j ∘ E) o ≠ w.evalOrZero P j (lift2 (w.galoisConjugateBasis β) (X o))) ≤
      prob (fun o => E o ≠ w.evalOrZero P n (lift2 (w.galoisConjugateBasis β) (X o))) :=
    MeasureTheory.measureReal_mono (fun o h h' => h (hGatherLiftEqImp o h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.toBase5.cone2 P n a E = w.toBase5.cone2 P j a (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j ∘ E) := by
    unfold ZeroEstimates.Setup2.cone2
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.layered_digit_sum_truncate (w.toBase5.sys P h7) ha hjn hENondegAndError.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  have hH : w.nearResidues P j τ (AuxiliaryTheory.PrimeCoordinates.reduce2 (P : ℕ) j ∘ E) (fun o => lift2 (w.galoisConjugateBasis β) (X o)) :=
    ⟨hCompNondeg, hpr.trans hENondegAndError.2⟩
  exact hP _ hH

theorem transport_profile_y_eq {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.RationalApproximantFamily ω β q n a R B e τ ε) :
    (h ▸ J : w.RationalApproximantFamily ω β q n a' R B e τ ε).Y = J.Y := by
  subst h
  rfl

theorem exists_scaled_approximant {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q n : ℕ} [NeZero q] {b : ℕ → ℝ → ℝ≥0}
    {R B e τ ε e₁ : ℝ} (J : w.RationalApproximantFamily ω β q n b R B e τ ε) (hb : IsDecreasingProfile n b) (κ : ℝ≥0) (hκ : κ ≤ 1)
    (hω : w.Support2 ω) (hε : 0 ≤ ε) (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (he₁ : 0 < e₁)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (R + 2) * (B + w.supportedSet * (R + 2) * Real.log (2 * (R + 2) / e))) /
      e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.RationalApproximantFamily ω β q n (κ • b) (2 * (R + 2)) (B + w.supportedSet * (R + 2) * Real.log (2 * (R + 2) / e))
        (30 * e + e₁) τ (ε + e₁), ∀ X, J'.Y X = κ • J.Y X := by
  classical
  obtain ⟨J', hJ'⟩ := w.exists_weighted_sum_approximant (Finset.univ : Finset Unit) (N := 1) (by simp) le_rfl (fun _ => b)
    (fun _ => κ) (fun _ => J) hω hε (fun _ _ => hb) (fun _ _ => hκ) hR hB he he1 he₁ rfl
    (by simpa using hΛ)
  have hst : (fun m μ => ∑ i ∈ (Finset.univ : Finset Unit), (fun _ => κ) i * (fun _ => b) i m μ) = κ • b := by
    funext m μ
    simp
  obtain ⟨hMonoLeft, hMonoRight⟩ := ZeroEstimates.Field.Quantitative2.Setup2.RationalApproximantFamily.mono w (R' := 2 * (R + 2))
    (B' := B + w.supportedSet * (R + 2) * Real.log (2 * (R + 2) / e)) (e' := 30 * e + e₁) (τ' := τ) (ε' := ε + e₁) (hst ▸ J')
    (le_of_eq (by simp)) (le_of_eq (by simp)) (le_of_eq (by simp)) le_rfl (le_of_eq (by simp))
  refine ⟨hMonoLeft, fun X => ?_⟩
  rw [hMonoRight, transport_profile_y_eq w hst J', hJ' X]
  show ((Finset.univ : Finset Unit).toList.map fun _ => κ • J.Y X).foldr (· ⊞₂ ·) 0 = κ • J.Y X
  simp [AuxiliaryTheory.MetricCone.box_zero]

theorem zero_approximation {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.PathApproximation (0 : w.W.M.F) R B e := by
  have hr : IsBoundedBy (0 : w.W.M.F) 0 := ⟨(gridBounded_zero one_pos).2.1, (gridBounded_zero one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).center2, (Ext.IsRat.center2 (Discretization.is_finite_basic_zero _) hr).mono ?_ ?_, ?_⟩
  · simp [Filtration2.first_moment_eq_zero2]; linarith
  · rw [Discretization.height_zero2]; linarith
  · have hSubMassOne : AuxiliaryTheory.mass2 (w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.W.mass
    rw [LevelStepLifting.dist_centered_eq_abs_first_moment hSubMassOne, Filtration2.first_moment_eq_zero2, abs_zero];   exact he

end ZetaTheory.RealizationSystem.ApproximantRescaling
