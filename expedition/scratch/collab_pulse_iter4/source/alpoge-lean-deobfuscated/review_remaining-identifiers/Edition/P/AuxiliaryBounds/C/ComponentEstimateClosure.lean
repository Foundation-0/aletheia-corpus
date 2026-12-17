/- Reading edition
Shows fixed polar and stabilizer-fixed properties persist under finite box sums, and
derives per-prime component bounds from sphere cap input and a prime stage context.
-/

module
public import P.AuxiliaryBounds.P.PrimeStageContextExistence
public import P.AuxiliaryBounds.C.CapPairingAndErrorBudget
public import P.AuxiliaryBounds.I.IndependentPartitionBusemannCost
import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
import P.AuxiliaryBounds.F.FixedProjectionDistanceBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.Effective2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem inFixedPolar_boxSum (w : Setup2 L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, InFixedPolar (u i)) : InFixedPolar (coneSum s u) := by
  unfold coneSum
  have key : ∀ l : List σ, (∀ i ∈ l, InFixedPolar (u i)) → InFixedPolar ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.isDense
      exact AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.zero_inFixedPolar
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.polar_weighted_box w.toLocalExpansionData.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem fixedByStabilizer_boxSum (w : Setup2 L) {Δ : Type} {Z : SampleDomain → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, PrimeCoordinates.Invariant2 Z (u i)) : PrimeCoordinates.Invariant2 Z (coneSum s u) := by
  unfold coneSum
  have key : ∀ l : List σ, (∀ i ∈ l, PrimeCoordinates.Invariant2 Z (u i)) →
      PrimeCoordinates.Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact action_zero g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact TowerApproximation.fixed_box (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

open Classical in
theorem prime_component_bound {w : Setup2 L} {c c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA tA : κ → ℕ} {S : κ → RectangleRepresentation g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
    {X : ∀ α, SampleDomain → ResidueVector w.D (q α)} {V : ∀ α, SampleDomain → Θ α} {Ps : Finset (Place2 L)} {s : κ → Place2 L → ℝ}
    (hyp : SphereCapInput w c sc g σ iA tA S q X V Ps s) (U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps)
    (p : Place2 L) (hp : p ∈ Ps) :
    letI := U.lv.modulusNeZero
    capPairingValue w J X V U.lv.basePoint6 s p ≤
      (w.stageFactor p).b (U.lv.Λ.point2 U.lv.copyPoints)
          ((w.stageFactor p).nu2 (mixedLiftPoint w p (fun α => U.lv.copyPoints (copyIndex3 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.modulusNeZero
  set W₁ : SampleDomain → ∀ γ, ResidueVector w.D (copyModulus (Ps := Ps) g sc.T sc.n q γ) := fun o γ => U.lv.copyPoints γ o with hMapDef2
  have hPairNondegParts := (nondegenerate_pair_iff (E := W₁) (E' := fun o α => V α o)).mp U.lv.nondegenerate
  obtain ⟨hPointFamilyNondeg, hVFamilyNondeg, hVW⟩ := hPairNondegParts
  have hPointNondegParts := (nondegenerate_family_iff (E := U.lv.copyPoints)).mp hPointFamilyNondeg
  have hPointDeterminedByW : ∀ γ, determinedBy (U.lv.copyPoints γ) W₁ := fun γ o o' h => congrFun h γ
  have hΛ : InFixedPolar (U.lv.Λ.point2 U.lv.copyPoints) :=
    inFixedPolar_boxSum w _ fun γ _ => U.lv.Λ.outputNode γ (U.lv.copyPoints γ) (hPointNondegParts.1 γ)
  have hPointFixedByStabilizer : PrimeCoordinates.Invariant2 W₁ (U.lv.Λ.point2 U.lv.copyPoints) :=
    fixedByStabilizer_boxSum w _ fun γ _ => Invariant2.mono (U.lv.Λ.fix γ (U.lv.copyPoints γ) (hPointNondegParts.1 γ)) (hPointDeterminedByW γ)
  set E : ∀ _ : κ, SampleDomain → algClosureZMod p.1.P := fun α o => p.1.ι (w.galoisIntegerLift 1 (X α) o) with hEEq
  have hE : ∀ α, determinedBy (E α) W₁ := by
    intro α o o' h
    have h1 := congrFun h (Sum.inl α)
    simp only [hMapDef2, U.lv.pointMap_inl] at h1
    simp only [hEEq, Setup2.galoisIntegerLift, h1]
  have hXVMutuallyIndep := ((nondegenerate_family_iff (E := fun α o => (X α o, V α o))).mp hyp.exists_uniform_multiplier_of_lifts).2
  have hEMutuallyIndep : mutuallyIndep E := mutuallyIndep_comp hXVMutuallyIndep (fun α outsidePoint => p.1.ι (lift2 (w.galoisConjugateBasis 1) outsidePoint.1))
  have key := w.busemann_add_indep_le_add_log_card p hPointFamilyNondeg.1 hVFamilyNondeg hVW.symm hΛ hPointFixedByStabilizer hE hEMutuallyIndep (fun α => (s α p).toNNReal)
  have hPointFamilyEq : mixedLiftPoint w p (fun α => U.lv.copyPoints (copyIndex3 ⟨p, hp⟩ 0 α)) (fun α => (s α p).toNNReal) =
      ZeroEstimates.mixRows w.W E (fun α => (s α p).toNNReal) := by
    have hLiftedPointEqE : (fun α o => p.1.ι (w.galoisIntegerLift 1 (U.lv.copyPoints (copyIndex3 (n := sc.n) ⟨p, hp⟩ 0 α)) o)) = E := by
      funext α o
      exact congrArg (fun Y : SampleDomain → ResidueVector w.D (copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inl α)) =>
        p.1.ι (w.galoisIntegerLift 1 Y o)) (U.lv.pointMap_inl α)
    unfold mixedLiftPoint
    exact congrArg (fun Z => ZeroEstimates.mixRows w.W Z (fun α => (s α p).toNNReal)) hLiftedPointEqE
  have hsum : ∑ α, ((s α p).toNNReal : ℝ) * Real.log (Fintype.card (Θ α)) =
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hyp.weights α p).1]
  rw [hPointFamilyEq, ← hsum]
  unfold capPairingValue
  rw [← U.lv.pointMap_decomposition]
  exact key

end ZeroEstimates.Field.Quantitative2.Effective2
