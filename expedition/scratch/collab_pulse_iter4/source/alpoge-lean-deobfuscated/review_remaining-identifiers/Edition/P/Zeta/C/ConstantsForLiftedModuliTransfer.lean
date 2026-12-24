/- Reading edition
States existence of universal constants so that, under the standing parameter hypotheses
on moduli and bounds, a transfer statement holds for the lifted modulus family and block
data.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.LiftTransfer2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_constants_lift_transfer (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : SampleDomain → weightedSimplex 𝓔 N) (D : SampleDomain → (CoordIndex2 κ m → ZMod N₁)) (B' : SampleDomain → ResidueBox (κ := κ) Q),
      Uniform2 (fun o => (X₀ o, D o, B' o)) →
      ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => residualShiftAct (X₀ o) (D o)).mean2 = 0 ∧ InFixedPolar ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => residualShiftAct (X₀ o) (D o)) ∧ Invariant2 (pair2 X₀ D) ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y fun o => residualShiftAct (X₀ o) (D o)) ∧
      ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y
            (fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o))).mean2 = 0 ∧
      Invariant2 (pair2 (fun o => shiftModVector 1 (B' o) (X₀ o)) D) ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y
            (fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (shiftModVector 1 (B' o) (X₀ o)) (D o))) := by
  refine ⟨0, 0, ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl logTwoSteps _ 𝓔 _ radius9 _ _ Q _ _ _ J N₁ _ _ _ X₀ D B' hU
  have hU' : Uniform2 (pair2 B' (pair2 X₀ D)) := by
    let e : weightedSimplex 𝓔 N × ((CoordIndex2 κ m → ZMod N₁) × ResidueBox (κ := κ) Q) ≃ ResidueBox (κ := κ) Q × (weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact TransferCertificate.nondegenerate_comp_balanced (is_balanced_map_of_bijective e.bijective) _ hU
  obtain ⟨-, hXD, -⟩ := (nondegenerate_pair_iff).1 hU'
  have hf : Function.Bijective (fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁) => (residualShiftAct p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 : x.2 = x'.2 := by
        funext α
        have h3 := congrFun (congrArg Prod.snd h1) α
        simp only [residualShiftAct, liftAdd] at h3
        exact add_right_cancel h3
      have hFstEq : (residualShiftAct x d).1 = (residualShiftAct x' d).1 := congrArg Prod.fst h1
      have h0 : x.1 = x'.1 := hFstEq
      exact Prod.ext (Prod.ext h0 h2) rfl
    · rintro ⟨z, d⟩
      refine ⟨((z.1, fun α => z.2 α - (((d α).val : ℕ) : ZMod N)), d), ?_⟩
      refine Prod.ext (Prod.ext rfl (funext fun α => ?_)) rfl
      simp only [residualShiftAct, liftAdd]
      exact sub_add_cancel _ _
  have hCombinedNondeg : Uniform2 (fun o => residualShiftAct (X₀ o) (D o)) :=
    Locality.nondegenerate_fst_of_pair (E := (fun o => residualShiftAct (X₀ o) (D o))) (E' := D)
      (Uniform2.comp hXD (is_balanced_map_of_bijective hf))
  let B'' : SampleDomain → ResidueBox (κ := κ) Q := fun o => shiftModVector 1 (B' o) (X₀ o)
  have hV : Uniform2 (pair2 B'' (pair2 X₀ D)) := by
    have h := Uniform2.pair_add_function_of_snd hU' (fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * gridLiftInt 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : ResidueBox (κ := κ) Q))
    exact h
  obtain ⟨hNondegB, hNondegXDiffPair, hIndep⟩ := (nondegenerate_pair_iff).1 hV
  obtain ⟨-, hNondegD, -⟩ := (nondegenerate_pair_iff).1 hNondegXDiffPair
  have hIndepBD : Indep B'' D := hIndep.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [pair2, Prod.mk.injEq] at h; exact h.2)
  have hPairBDNondeg : Uniform2 (pair2 B'' D) := (nondegenerate_pair_iff).2 ⟨hNondegB, hNondegD, hIndepBD⟩
  let F : ∀ α : CoordIndex2 κ m, StructuralData w (ZMod (Q α.2)) := fun α => (J α).toRationalApproximantFamily.toStructuralData
  let combinedMap : SampleDomain → ResidueBox (κ := κ) Q := fun o => liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have hCombinedMapNondeg : Uniform2 combinedMap := by
    have h := Uniform2.pair_add_function_of_snd hPairBDNondeg (fun d : CoordIndex2 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : ResidueBox (κ := κ) Q))
    exact ((nondegenerate_pair_iff).1 h).1
  refine ⟨(pushForward (N := N) 𝓔 F).mean _ hCombinedNondeg, polar_of_firstMoment_eq_zero ((pushForward (N := N) 𝓔 F).mean _ hCombinedNondeg),
    Invariant2.mono ((pushForward (N := N) 𝓔 F).fix _ hCombinedNondeg) ?_, (StructuralData.stack F).mean combinedMap hCombinedMapNondeg, Invariant2.mono ((StructuralData.stack F).fix combinedMap hCombinedMapNondeg) ?_⟩
  · intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    show residualShiftAct (X₀ ω) (D ω) = residualShiftAct (X₀ ω') (D ω')
    rw [h.1, h.2]
  · intro ω ω' h
    have hPairFstEq : (pair2 B'' D ω).1 = (pair2 B'' D ω').1 := congrArg Prod.fst h
    have h2' : (pair2 B'' D ω).2 = (pair2 B'' D ω').2 := congrArg Prod.snd h
    have h1 : B'' ω = B'' ω' := hPairFstEq
    have h2 : D ω = D ω' := h2'
    show liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (B'' ω) (D ω) =
      liftAdd (Q := fun α : CoordIndex2 κ m => Q α.2) (q := fun _ => N₁) (B'' ω') (D ω')
    rw [h1, h2]

end ZetaTheory.Filter.LiftTransfer2
