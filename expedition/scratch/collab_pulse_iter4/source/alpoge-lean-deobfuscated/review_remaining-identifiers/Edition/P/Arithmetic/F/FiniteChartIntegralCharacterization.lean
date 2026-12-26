/- Reading edition
Proves an element is in all valuation rings containing constants and t exactly when it is
integral over k[t], using intersections of valuation rings and integral closure.
-/

module
public import P.Arithmetic.I.IntegralBasisStatements
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves

namespace FiniteChartIntegralCharacterization

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem constants_and_t_subset_iff (t : K) (O : ValuationSubring K) :
    Set.range (algebraMap k K) ∪ {t} ⊆ (O.toSubring : Set K) ↔ ContainsConstants k K O ∧ t ∈ O := by
  simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
  rfl

theorem mem_finite_chart_iff_expansion (t x : K) :
    x ∈ finiteIntegralRing k K t ↔ x ∈ integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {t})) K := by
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  refine ⟨fun h V ↦ ?_, fun h O hO ht ↦ ?_⟩
  · obtain ⟨hc, ht⟩ := (constants_and_t_subset_iff t V.1).1 V.2
    exact h V.1 hc ht
  · exact h ⟨O, (constants_and_t_subset_iff t O).2 ⟨hO, ht⟩⟩

end FiniteChartIntegralCharacterization

open FiniteChartIntegralCharacterization in
theorem finite_chart_integral_char : FiniteChartIntegralCharacterization := by
  intro k K _ _ _ t x
  rw [mem_finite_chart_iff_expansion, ← Algebra.adjoin_eq_ring_closure, mem_integralClosure_iff]
  exact Iff.rfl

end ArithmeticCore.HankelDeterminantsAndCurves
