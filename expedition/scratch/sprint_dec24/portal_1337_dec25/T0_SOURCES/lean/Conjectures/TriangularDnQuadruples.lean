import Conjectures.TriangularDnQuadruples.Link
import Conjectures.TriangularDnQuadruples.Small

/-!
# Triangular `D(n)`-quadruples (Filipin–Fujita–Jurasić, Conjecture 1.3)

For odd `k ≥ 1` and a prime `p = 4k ± 1`, with `n = (p² - 1)/8`, there is no Triangular
`D(n)`-quadruple containing `n` and `2n` (`prime_obstruction`).

Outline (sections of the written proof `PROOF.md`):
* `pellSolution_of_quadruple` (`Reduction.lean`, Section 3): such a quadruple gives a solution of
  the Pell system (1), `PellSolution p n c' d' Z' l j`;
* `no_small` (`Small.lean`, Section 6): no solution with `l ≤ 4`;
* `no_large` (`Link.lean`, Sections 4, 5, 7, 8): no solution with `l ≥ 5`.
-/

namespace TriangularDnQuadruples

/-- The Pell system (1) has no solution for a prime `p ≡ 3, 5 (mod 8)`. -/
theorem no_pellSolution (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 3 ∨ p % 8 = 5)
    (c' d' Z' l j : ℕ) : ¬ PellSolution p ((p ^ 2 - 1) / 8) c' d' Z' l j := by
  intro hsol
  have hn := eight_mul_add_one p hp8
  rcases le_or_gt l 4 with hl | hl
  · exact no_small p _ c' d' Z' l j hp hp8 hn hsol hl
  · exact no_large p _ c' d' Z' l j hp hp8 hn hsol hl

/-- **Conjecture 1.3 of Filipin–Fujita–Jurasić.** -/
theorem prime_obstruction (k p : ℕ) (hk : 0 < k) (odd : Odd k)
    (hp : p.Prime) (h : p = 4*k-1 ∨ p = 4*k+1) :
    let n := (p^2-1)/8
    ¬ ∃ s : Finset ℕ, n ∈ s ∧ 2*n ∈ s ∧ quadruple n s := by
  intro n ⟨s, hn1, hn2, hq⟩
  have hp8 := p_mod_eight k p hk odd h
  obtain ⟨c', d', Z', l, j, hsol⟩ := pellSolution_of_quadruple p hp hp8 s hn1 hn2 hq
  exact no_pellSolution p hp hp8 c' d' Z' l j hsol

end TriangularDnQuadruples
