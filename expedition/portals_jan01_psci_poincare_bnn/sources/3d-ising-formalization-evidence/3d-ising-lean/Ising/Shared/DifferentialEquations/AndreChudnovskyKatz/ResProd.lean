import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.ResDefs

/-!
# André–Chudnovsky–Katz over `ℚ`, stage D: the resultant is a product of indicial polynomials

`ack_eval_indicialRes_eq_prod` (L-D4, which contains L-D2): over any field `K` in which the
leading coefficient of `m` is nonzero, `m` splits, and `ord_α (c n) = e` at every root `α` of
`m`, the polynomial `R = ackIndicialRes m c n e` satisfies, pointwise,
`R(β) = lc(m) ^ dΦ · ∏_{α ∈ roots m} Φ_α(β)` with `Φ_α` the indicial polynomial at `α`.
-/

open Polynomial

namespace Ising3D

/-- **L-D4 (pointwise product identity; over `K = ℂ` it gives L-D2).** Let `K` be a field in
which `lc(m) ≠ 0` and `m` splits, and assume `ord_α (c n) = e` at every root `α` of `m` in `K`.
Then for every `β ∈ K`,
`R(β) = lc(m) ^ (ackIndicialDeg c n) · ∏_{α ∈ roots m} (ackIndicialPolyK c n α)(β)`,
where `R = ackIndicialRes m c n e` and everything is read in `K`.

Proof: `Polynomial.resultant_map_map` for the ring homomorphism `ℤ[x] → K`, `x ↦ β` (the formal
sizes are fixed, and `natDegree m` is preserved because `lc(m) ≠ 0` in `K`), then
`Polynomial.resultant_eq_prod_eval`; the image of `ackIndicialBiv c n e` evaluated at `T = α`
is `(ackIndicialPolyK c n α)(β)` because `ord_α (c n) = e` (`Polynomial.hasseDeriv_map`). -/
theorem ack_eval_indicialRes_eq_prod (m : ℤ[X]) (c : ℕ → ℤ[X]) (n e : ℕ) {K : Type*} [Field K]
    (hlc : ((m.leadingCoeff : ℤ) : K) ≠ 0) (hsplit : (m.map (Int.castRingHom K)).Splits)
    (he : ∀ α ∈ (m.map (Int.castRingHom K)).roots,
      ((c n).map (Int.castRingHom K)).rootMultiplicity α = e) (β : K) :
    eval β ((ackIndicialRes m c n e).map (Int.castRingHom K)) =
      ((m.leadingCoeff : ℤ) : K) ^ ackIndicialDeg c n *
        ((m.map (Int.castRingHom K)).roots.map fun α ↦
          eval β (ackIndicialPolyK (fun i ↦ (c i).map (Int.castRingHom K)) n α)).prod := by
  classical
  have hφC : ((evalRingHom β).comp (mapRingHom (Int.castRingHom K))).comp (C : ℤ →+* ℤ[X]) =
      Int.castRingHom K := RingHom.ext_int _ _
  have h1 : eval β ((ackIndicialRes m c n e).map (Int.castRingHom K)) =
      ((evalRingHom β).comp (mapRingHom (Int.castRingHom K))) (ackIndicialRes m c n e) := rfl
  have hm : (m.map (C : ℤ →+* ℤ[X])).map ((evalRingHom β).comp (mapRingHom (Int.castRingHom K))) =
      m.map (Int.castRingHom K) := by rw [Polynomial.map_map, hφC]
  have hlc0 : Int.castRingHom K m.leadingCoeff ≠ 0 := by simpa using hlc
  have hdeg : (m.map (Int.castRingHom K)).natDegree = m.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ hlc0
  have hlc' : (m.map (Int.castRingHom K)).leadingCoeff = ((m.leadingCoeff : ℤ) : K) := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc0, eq_intCast]
  have hΦdeg : ((ackIndicialBiv c n e).map
      ((evalRingHom β).comp (mapRingHom (Int.castRingHom K)))).natDegree ≤ ackIndicialDeg c n :=
    natDegree_map_le.trans (ackIndicialBiv_natDegree_le c n e)
  have hres := resultant_eq_prod_eval (m.map (Int.castRingHom K)) ((ackIndicialBiv c n e).map
      ((evalRingHom β).comp (mapRingHom (Int.castRingHom K)))) (ackIndicialDeg c n) hΦdeg hsplit
  rw [hdeg, hlc'] at hres
  rw [h1, ackIndicialRes, ← resultant_map_map, hm, hres]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun α hα ↦ ?_)
  rw [ackIndicialBiv, ackIndicialPolyK, he α hα, Polynomial.map_sum, eval_finsetSum,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [Polynomial.map_mul, Polynomial.map_map, hφC, map_C, eval_mul, eval_C, eval_mul, eval_C,
      hasseDeriv_map]
    congr 1
    show eval β ((descPochhammer ℤ i).map (Int.castRingHom K)) = _
    rw [descPochhammer_map]
  · simp

end Ising3D
