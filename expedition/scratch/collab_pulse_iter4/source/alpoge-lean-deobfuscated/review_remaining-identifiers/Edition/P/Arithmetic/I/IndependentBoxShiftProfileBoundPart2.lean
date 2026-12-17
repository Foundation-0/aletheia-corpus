/- Reading edition
Uses independence from disjoint coordinate sets to bound the profile error when adjoining
uniformly sampled box coordinates perturbed by random shifts.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLawsPart2
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.GrowthScaleModels.ModularEquidistribution

theorem depends_on_family_of_coordinates {ρ : Type} {Z : ρ → IntegerObservable} {I : Finset CoordSlot} (h : ∀ α, DependsOn (Z α) (I : Set CoordSlot)) :
    DependsOn (fun ω α => Z α ω) (I : Set CoordSlot) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem map_pair_eq_prod_of_disjoint {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ] [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : SampleDomain → Γ} {g : SampleDomain → Δ} {I I' : Finset CoordSlot}
    (hf : DependsOn f (I : Set CoordSlot)) (hg : DependsOn g (I' : Set CoordSlot)) (hd : Disjoint I I') :
    pairConsistencyIndicator.map (fun ω => (f ω, g ω)) = (pairConsistencyIndicator.map f).prod (pairConsistencyIndicator.map g) :=
  (indepFun_of_indep (AuxiliaryTheory.PrimeCoordinates.indep_of_disjoint_supports hf hg hd)).map_prod_eq_prod_map_map
    (measurable_of_local ⟨I, hf⟩).aemeasurable (measurable_of_local ⟨I', hg⟩).aemeasurable

theorem joint_shift_dist_le_sum_add_tail {σ τ : Type} [Fintype σ] [Fintype τ] (coordX : SampleDomain → σ → ℤ) (coordY coordZ : SampleDomain → τ → ℤ) (w N : τ → ℝ)
    (hLocX7 : Loc coordX) (secondIndex : Loc coordY) (hLocZ6 : Loc coordZ) (hN : ∀ β, 0 ≤ N β)
    (hind : pairConsistencyIndicator.map (fun ω => (coordZ ω, (coordX ω, coordY ω))) =
      (Measure.pi fun β => uniformExpIntervalMeasure (w β)).prod (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω))) :
    totalVariationDistance (pairConsistencyIndicator.map fun ω => (coordZ ω + coordY ω, (coordX ω, coordY ω)))
             ((Measure.pi fun β => uniformExpIntervalMeasure (w β)).prod (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + pairConsistencyIndicator.real {ω | ∃ β, N β < |(coordY ω β : ℝ)|} := by
  have hLocPair8 : Loc fun ω => (coordX ω, coordY ω) := hLocX7.pair2 secondIndex
  have hLocTriple : Loc fun ω => (coordZ ω, (coordX ω, coordY ω)) := hLocZ6.pair2 hLocPair8
  have hm : (pairConsistencyIndicator.map fun ω => (coordZ ω + coordY ω, (coordX ω, coordY ω))) =
      ((Measure.pi fun β => uniformExpIntervalMeasure (w β)).prod (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (measurable_of_local hLocTriple)]
    rfl
  have hProb3 : (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      pairConsistencyIndicator.real {ω | ∃ β, N β < |(coordY ω β : ℝ)|} := by
    rw [map_measureReal_apply (measurable_of_local hLocPair8) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← hProb3]
  refine tvDist_skew_prod_le (Measure.pi fun β => uniformExpIntervalMeasure (w β)) (Measure.pi fun β => uniformExpIntervalMeasure (w β))
    (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hVMem => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => hVMem ⟨β, h⟩
  have e : (Measure.pi fun β => uniformExpIntervalMeasure (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (uniformExpIntervalMeasure (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (total_variation_pi_le_sum _ _).trans (Finset.sum_le_sum fun β _ => (tvDist_box_translate_le (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

theorem tv_sum_family_shifted_box_le {σ τ : Type} [Fintype σ] [Fintype τ] (coordX : SampleDomain → σ → ℤ) (coordY coordZ : SampleDomain → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (hLocX7 : Loc coordX) (secondIndex : Loc coordY) (hLocZ6 : Loc coordZ) (hN : ∀ β, 0 ≤ N β)
    (hind : pairConsistencyIndicator.map (fun ω => (coordZ ω, (coordX ω, coordY ω))) =
      (Measure.pi fun β => uniformExpIntervalMeasure (w β)).prod (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω)))
    (hc : totalVariationDistance (pairConsistencyIndicator.map coordX) (Measure.pi fun α => uniformExpIntervalMeasure (z α)) ≤ π)
    (hProb3 : pairConsistencyIndicator.real {ω | ∃ β, N β < |(coordY ω β : ℝ)|} ≤ π') :
    totalVariationDistance (pairConsistencyIndicator.map fun ω i => Sum.elim (coordX ω) (coordZ ω + coordY ω) i) (Measure.pi fun i => uniformExpIntervalMeasure (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have hLocPair8 : Loc fun ω => (coordX ω, coordY ω) := hLocX7.pair2 secondIndex
  have hLocSumTriple : Loc fun ω => (coordZ ω + coordY ω, (coordX ω, coordY ω)) := (hLocZ6.pair2 hLocPair8).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => uniformExpIntervalMeasure (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := joint_shift_dist_le_sum_add_tail coordX coordY coordZ w N hLocX7 secondIndex hLocZ6 hN hind
  have h2 := total_variation_map_le (pairConsistencyIndicator.map fun ω => (coordZ ω + coordY ω, (coordX ω, coordY ω))) (P.prod (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω))) g
  have e1 : (pairConsistencyIndicator.map fun ω => (coordZ ω + coordY ω, (coordX ω, coordY ω))).map g =
      pairConsistencyIndicator.map fun ω i => Sum.elim (coordX ω) (coordZ ω + coordY ω) i := by
    rw [Measure.map_map Measurable.of_discrete (measurable_of_local hLocSumTriple)]
    rfl
  have e2 : (P.prod (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω))).map g = ((pairConsistencyIndicator.map coordX).prod P).map h := by
    calc (P.prod (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω))).map g
        = ((P.prod (pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((pairConsistencyIndicator.map fun ω => (coordX ω, coordY ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((pairConsistencyIndicator.map coordX).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (measurable_of_local hLocPair8)]
          rfl
  have hPiEqMapProd : Measure.pi (fun i => uniformExpIntervalMeasure (Sum.elim z w i)) = ((Measure.pi fun α => uniformExpIntervalMeasure (z α)).prod P).map h := by
    rw [hh, hP, PiMeasureBox.map_sum_elim_pi]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := total_variation_map_le ((pairConsistencyIndicator.map coordX).prod P) ((Measure.pi fun α => uniformExpIntervalMeasure (z α)).prod P) h
  have h4 := total_variation_prod_le (pairConsistencyIndicator.map coordX) (Measure.pi fun α => uniformExpIntervalMeasure (z α)) P P
  rw [total_variation_self, add_zero] at h4
  rw [e1, e2] at h2
  rw [hPiEqMapProd]
  have h5 := total_variation_triangle (pairConsistencyIndicator.map fun ω i => Sum.elim (coordX ω) (coordZ ω + coordY ω) i) (((pairConsistencyIndicator.map coordX).prod P).map h)
    (((Measure.pi fun α => uniformExpIntervalMeasure (z α)).prod P).map h)
  linarith

theorem box_approx_extend_shifted_family : profileExtensionByShiftedFamily := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZ hc hN hProb3
  have hZDependsOn := depends_on_family_of_coordinates hZ
  have hYDependsOn := depends_on_family_of_coordinates hY
  have hVDependsOn := depends_on_family_of_coordinates hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set CoordSlot) := by
    intro x y hxy
    exact Prod.ext (hZDependsOn hxy) (hYDependsOn hxy)
  have hind := map_pair_eq_prod_of_disjoint hVDependsOn dA hd.symm
  have hVl : (pairConsistencyIndicator.map fun ω β => V β ω) = Measure.pi fun β => uniformExpIntervalMeasure (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (PrimeCoordinates.Loc.pair2 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : extendedGroupLaw (Sum.elim Z fun β ω => V β ω + Y β ω) =
        pairConsistencyIndicator.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold extendedGroupLaw
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact tv_sum_family_shifted_box_le (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π' ⟨I, hZDependsOn⟩ ⟨I, hYDependsOn⟩
      ⟨I', hVDependsOn⟩ hN hind hc.2 hProb3

end ArithmeticCore.E.CoordIndex
