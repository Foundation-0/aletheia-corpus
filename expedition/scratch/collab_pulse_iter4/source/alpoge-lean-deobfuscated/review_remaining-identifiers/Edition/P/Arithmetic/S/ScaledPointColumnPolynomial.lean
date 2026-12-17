/- Reading edition
Proves a property of scaled points relative to an element of the base field by choosing a
finite-dimensional intermediate field from the hypotheses and extracting a witness, with
the exact conclusion depending on abstract predicates.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField

theorem product_formula_criterion : ProductFormulaCriterion := by
  intro hc hL hR _ _ hS L Ω _ _ _ t hb a ha
  obtain ⟨N, -, haN, -⟩ := hL L Ω t hb FiniteIntermediateField.baseField9 {a}
  obtain ⟨hRSpec, π, hπ⟩ := hR L Ω t hb N
  have := hRSpec
  have hPiCover := hπ.2.2
  set a' : N.1 := ⟨a, haN a (Finset.mem_singleton_self a)⟩
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  set ψ : Place5 L N.1 →₀ ℝ := (principalDivisor L a').mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero with hψ
  have hFunEq : (fun b : NormalizedPlace L t => size2 (b.1 a)) = fun b => ψ (π b) * b.positiveOrderInf N := by
    funext b
    rw [hψ, Finsupp.mapRange_apply, principal_divisor_apply2 hc.finiteSupport2 ha', ← hPiCover b a']
  obtain ⟨hSDecomp, hSEq⟩ := hS L Ω t hb N π hπ ψ
  rw [hFunEq]
  refine ⟨hSDecomp, ?_⟩
  rw [hSEq]
  have hsum : ψ.sum (fun _ x => x) = ((principalDivisor L a').indexWeight : ℝ) := by
    rw [hψ, Finsupp.sum_mapRange_index (fun _ => rfl), Divisor2.indexWeight, Finsupp.sum, Finsupp.sum,
      Int.cast_sum]
  rw [hsum, hc.gluingBound L N.1 a' ha']
  simp

end ArithmeticCore.ValuedFunctionFields
