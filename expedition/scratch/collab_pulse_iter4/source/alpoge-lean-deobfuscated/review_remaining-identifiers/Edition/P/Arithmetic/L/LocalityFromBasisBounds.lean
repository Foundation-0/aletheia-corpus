/- Reading edition
Proves the locality property from the basis bounds bundle, using basic generation data at
the places of a transcendental function.
-/

import P.Arithmetic.P.PolynomialEvaluationCentres

namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing ParameterLocalRing ValuationCovers PolynomialEvaluationCentres

theorem locality_of_basis_bounds (h : HypBasisBounds) : LocalRingIntersection := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m x
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, hPhiSpec, hPhiAux, hPhiExtra, el⟩ := exists_transcendental_replacement hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [GoodReductionData.localizedCoordinateSubring, hPhiExtra, el]
  intro hb hQ
  obtain ⟨fin, -, -, top, cl, -, -, fr, -⟩ := h.closure K L W hW φ hPhiSpec
  obtain ⟨-, -, hPhiThird, hLeImp⟩ := h.basisBounds K L W hW φ hPhiSpec U hU hPhiAux
  obtain ⟨s, hsMem, hs⟩ := clear (W := W) (x := x) hφ top fun Q le => hQ Q (hLeImp Q le)
  have hB : ∀ V ∈ residualTranscendenceLocus W φ, hScaleBound10 W.toSubring φ ≤ V.V.toSubring := fun V hPhiMem15 => integral_closure_le_valuation_subring V.above hPhiMem15.1
  obtain ⟨t, htMem, ht⟩ := exists_common_denominator13 (den W U φ) fin.toFinset (fun V => V.V.toSubring) (fun _ => x)
    (fun V hPhiMem15 s hs => hB V (fin.mem_toFinset.1 hPhiMem15) hs.1) fun V hPhiMem15 => by
      have hPhiMem15 := fin.mem_toFinset.1 hPhiMem15
      obtain ⟨T, hTMem, le, hT⟩ := exists_cover_dominating_denominators h.structureValue hU hφ V hPhiMem15
        (exists_content_valuation V hPhiMem15.1 hPhiSpec (hV V).2.1 fun p => (((hV V).2.2.2 φ hPhiMem15).2 p).1)
      obtain ⟨P, hP⟩ := hPhiThird T hTMem le
      obtain ⟨t, a, b, c⟩ := fr T hTMem x (hb ⟨T, P⟩ hTMem hP)
      obtain ⟨r, hrMem, hr⟩ := hT t ⟨a, b⟩
      refine ⟨r, hrMem, (V.V.valuation_le_one_iff _).1 (le_trans ?_ ((V.V.valuation_le_one_iff _).2 (hB V hPhiMem15 c)))⟩
      rw [map_mul, map_mul]
      exact mul_le_mul_left hr _
  refine (mem_approxClosure_iff hφ).2 ⟨s * t, mul_mem hsMem htMem, (cl _).2 ⟨?_, fun V hPhiMem15 => ?_⟩⟩
  · rw [mul_right_comm]; exact mul_mem hs (integral_closure_of_generator_mono le_top htMem.1)
  · rw [mul_assoc]; exact mul_mem (hB V hPhiMem15 hsMem.1) (ht V (fin.mem_toFinset.2 hPhiMem15))

end ArithmeticCore.Pipeline
