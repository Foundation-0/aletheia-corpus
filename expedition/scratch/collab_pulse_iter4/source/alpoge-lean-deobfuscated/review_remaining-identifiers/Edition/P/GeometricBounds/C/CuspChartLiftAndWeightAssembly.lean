/- Reading edition
Extracts adapted cusp lifts from cusp chart data and combines analytic family,
normalization, and cusp L² bounds to prove the assembled cusp weight criterion.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

theorem isAdaptedLift_of_hasCuspCharts {B : Type} [TopologicalSpace B] {U : BranchedDomain B 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → B} {r : ℝ} (hE : U.HasCuspCharts β e σ r)
    (i : Fin k) : U.IsMeromorphicPuncturedDisk (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := hE
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hopen : IsOpen (puncturedRootDisc (e i) r) :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
  have hEvMemDisc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedRootDisc (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ (e i) < r :=
      ((continuous_norm.pow (e i)).continuousAt).eventually_lt continuousAt_const
        (by simpa [zero_pow he.ne'] using hr)
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs', hs⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hEvMemDisc] with s hs
    exact ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩
  · intro j
    rw [Fin.fin_one_eq_zero j]
    have hMero : MeromorphicAt (fun s => puiseuxCoord (β i) (e i) s) 0 := by
      cases hb : β i with
      | none =>
        simp only [puiseuxCoord, Option.elim]
        exact ((analyticAt_id.pow (e i)).meromorphicAt).inv
      | some b =>
        simp only [puiseuxCoord, Option.elim]
        exact (analyticAt_const.add (analyticAt_id.pow (e i))).meromorphicAt
    refine hMero.congr ?_
    filter_upwards [hEvMemDisc] with s hs
    exact ((hmem s hs).2).symm

theorem cusp_growth_bound_assembly : CuspGrowthOfDeterminantEstimates := by
  intro _ hInputA hInputB hAB hInputC hPos exists_bounded_basis g B _ U C G ψ k β e σ r hU hE hNF
  have hEModel := isAdaptedLift_of_hasCuspCharts hE
  choose N E C' hCongr3 hModel33 using fun i => hNF.model (σ i) (hEModel i)
  choose v hvMem19 hCoeffBound c hc0 hEstimate2 using fun i =>
    hAB g (N i) (E i) (C ∘ σ i) (C' i) hNF.pos (hCongr3 i) (fun s =>
      ⟨(hNF.fibre (σ i s)).1, (hNF.fibre (σ i s)).2.1, (hNF.fibre (σ i s)).2.2.1,
        ((hNF.fibre (σ i s)).2.2.2.1.trans (hNF.fibre (σ i 0)).2.2.2.1.symm),
        (hNF.fibre (σ i s)).2.2.2.2⟩)
  choose H hH using fun x => ((hInputB g (C x) (hNF.fibre x).1 (hNF.fibre x).2.2.2.2).1)
  have hwt : ∀ x, ((∑ a, nthGap (C x) a : ℕ) : ℝ) = ((∑ i ∈ G, i : ℕ) : ℝ) := by
    intro x
    rw [(hInputA g (C x) (hNF.fibre x).1).2.2.1.1, (hNF.fibre x).2.2.2.1]
  obtain ⟨T, h, hT, hhBound, hbasis⟩ := exists_bounded_basis g B U C G hNF.pos hU
    (fun x => ⟨(hNF.fibre x).1, (hNF.fibre x).2.2.1, (hNF.fibre x).2.2.2.1,
      (hNF.fibre x).2.2.2.2⟩) hNF.hData27
  have hBump : ∀ (l : ℕ) t, ∃ ξ, U.IsRegularAlong ξ ∧ (∀ x ∈ U.stableLead t, ξ x = 1) ∧
      U.mass2 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + normSq2 (U.p x)) ^ 2)) < ⊤ :=
    fun l => hInputC g l B (B × ℂ × ℂ) U T Prod.fst h H hT hhBound (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have hLocalBound : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [hEstimate2 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := hPos B U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i) hU hE hLocalBound hBump
  refine ⟨b, v, ?_, fun i => ⟨hvMem19 i, ?_, fun j w => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    linarith
  · have := hModel33 i
    simpa [hb, neg_div] using this
  · simpa [hb] using hCoeffBound i j w

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
