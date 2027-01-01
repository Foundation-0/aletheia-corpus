import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.FieldDefs

/-!
# André–Chudnovsky–Katz over `ℚ`: resultant data at an algebraic point (definitions)

For an operator `Σ_{i ≤ n} c i ∂ ^ i` over `ℤ[X]`, a point `a ∈ ℂ` and an irreducible `m ∈ ℤ[X]`
with `m(a) = 0`:

* `ackOrdRes m g a` — the integer `Res(m, g^{[e]})`, `e = ord_a g`; the primes not dividing it
  (nor the leading coefficient of `m`) are those at which `ord g` is preserved at every root of
  `m` modulo `p`;
* `ackIndicialBiv c n e` — the bivariate indicial polynomial `Φ(T, x)`, outer variable `T`;
* `ackIndicialDeg c n` — a formal bound for the `T`-degree of `Φ`;
* `ackIndicialRes m c n e` — `R(x) = Res_T(m(T), Φ(T, x)) ∈ ℤ[x]`, with explicit formal sizes.
-/

open Polynomial

namespace Ising3D

/-- `Res(m, g^{[e]})` with `e = ord_a g` and the natural formal sizes; an integer which is
nonzero when `m` is irreducible with `m(a) = 0` and `g ≠ 0` (`ackOrdRes_ne_zero`). -/
noncomputable def ackOrdRes (m g : ℤ[X]) (a : ℂ) : ℤ :=
  resultant m (hasseDeriv ((g.map (Int.castRingHom ℂ)).rootMultiplicity a) g) m.natDegree
    (hasseDeriv ((g.map (Int.castRingHom ℂ)).rootMultiplicity a) g).natDegree

/-- The bivariate indicial polynomial
`Φ(T, x) = Σ_{i ≤ n, n ≤ e + i} (c i)^{[e + i - n]}(T) · x (x - 1) ⋯ (x - i + 1)`:
the OUTER variable is `T`, the coefficients lie in `ℤ[x]`. -/
noncomputable def ackIndicialBiv (c : ℕ → ℤ[X]) (n e : ℕ) : (ℤ[X])[X] :=
  ∑ i ∈ Finset.range (n + 1),
    if n ≤ e + i then
      (hasseDeriv (e + i - n) (c i)).map (C : ℤ →+* ℤ[X]) * C (descPochhammer ℤ i)
    else 0

/-- A formal bound for the `T`-degree of `ackIndicialBiv c n e`: the largest degree of the
coefficients `c 0, …, c n`. -/
def ackIndicialDeg (c : ℕ → ℤ[X]) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun i ↦ (c i).natDegree

/-- `R(x) = Res_T(m(T), Φ(T, x)) ∈ ℤ[x]`, the resultant being taken with the EXPLICIT formal
sizes `m.natDegree` and `ackIndicialDeg c n` (so that it commutes with every ring
homomorphism, `Polynomial.resultant_map_map`). -/
noncomputable def ackIndicialRes (m : ℤ[X]) (c : ℕ → ℤ[X]) (n e : ℕ) : ℤ[X] :=
  resultant (m.map (C : ℤ →+* ℤ[X])) (ackIndicialBiv c n e) m.natDegree (ackIndicialDeg c n)

/-- The `T`-degree of the bivariate indicial polynomial is at most `ackIndicialDeg c n`. -/
theorem ackIndicialBiv_natDegree_le (c : ℕ → ℤ[X]) (n e : ℕ) :
    (ackIndicialBiv c n e).natDegree ≤ ackIndicialDeg c n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  split_ifs
  · refine (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans ?_)
    exact (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans
      (Finset.le_sup (f := fun i ↦ (c i).natDegree) hi))
  · simp

end Ising3D
