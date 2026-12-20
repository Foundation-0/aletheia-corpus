# LPI-162 Strike C — Effective Hall and Pillai
Lean 4.36.0, namespace `HallPillai`; `D n = 2 ^ 2 ^ (12*n+89)`, `r n = 1 + 1/((n:ℝ)+1)`, `C n = Real.exp (D n / r n)`.
```lean
theorem effective_hall_explicit (n : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ^ 3 ≠ y ^ 2) : Real.exp (-D n / r n) * ((max (x ^ 3) (y ^ 2) : ℕ) : ℝ) ^ ((r n)⁻¹ - 5 / 6) ≤ |(x : ℝ) ^ 3 - (y : ℝ) ^ 2|
theorem hall_explicit_x (n : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ^ 3 ≠ y ^ 2) : Real.exp (-D n / r n) * (x : ℝ) ^ (1 / 2 - 3 / ((n : ℝ) + 2)) ≤ |(x : ℝ) ^ 3 - (y : ℝ) ^ 2|
theorem hall_conjecture {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ x y : ℕ, 0 < x → 0 < y → x ^ 3 ≠ y ^ 2 → c * (x : ℝ) ^ (1 / 2 - ε) ≤ |(x : ℝ) ^ 3 - (y : ℝ) ^ 2|
theorem pillai_explicit_bound {a b x y : ℕ} {c : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : (x, y) ≠ (2, 2)) (hc : c ≠ 0) (he : (a : ℤ) ^ x - (b : ℤ) ^ y = c) : ((max (a ^ x) (b ^ y) : ℕ) : ℝ) ≤ Real.exp (36 * D 5) * |(c : ℝ)| ^ (42 : ℕ)
theorem pillai_finite {c : ℤ} (hc : c ≠ 0) : {(a, b, x, y) : ℕ × ℕ × ℕ × ℕ | 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ x ∧ 2 ≤ y ∧ (x, y) ≠ (2, 2) ∧ (a : ℤ) ^ x - (b : ℤ) ^ y = c}.Finite
theorem weighted_power_gap (n : ℕ) {A B a b p q : ℕ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hne : A * a ^ p ≠ B * b ^ q) : ((max (A * a ^ p) (B * b ^ q) : ℕ) : ℝ) ^ ((r n)⁻¹ - ((p : ℝ)⁻¹ + (q : ℝ)⁻¹)) ≤ C n * A * B * |(A : ℝ) * (a : ℝ) ^ p - (B : ℝ) * (b : ℝ) ^ q|
theorem weighted_pillai_explicit_bound {A B a b x y : ℕ} {c : ℤ} (hA : 0 < A) (hB : 0 < B) (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : 2 ≤ x) (hy : 2 ≤ y) (hxy : (x, y) ≠ (2, 2)) (hc : c ≠ 0) (he : (A : ℤ) * (a : ℤ) ^ x - (B : ℤ) * (b : ℤ) ^ y = c) : ((max (A * a ^ x) (B * b ^ y) : ℕ) : ℝ) ≤ Real.exp (36 * D 5) * ((A : ℝ) * B * |(c : ℝ)|) ^ (42 : ℕ)
```
`coprime_power_gap_root` establishes the primitive ordered bound, then `power_gap_root` removes the gcd and uses g^(1/r) ≤ g; both feed the weighted bound.
The exact Hall height exponent is 1/6−1/(n+2); the cube-base exponent is 1/2−3/(n+2), including the nonpositive exponent cases by integrality.
At n=5, 1/r−(1/x+1/y) ≥ 1/42, yielding M ≤ exp(36 D₅)(AB|c|)^42. All four unweighted coordinates are bounded by M.
Law-4 scope — VIA_ABC_LEAN. Direct use of `Theorems.abc_explicit` and `Theorems.Bridge.radical_mul_pow_le` at abc-lean commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`.
The explicit ABC constant is exp(2^(2^(12n+89))) with exponent 1+1/(n+1). This extends the existential/finiteness conclusions of PerfectPowers.lean; weak Hall for ε>0, positive bases, Pillai excludes the square-square case. Upstream ABC mathematical validity remains inherited.
Lean exit 0. Full `leanchecker --fresh -v HallPillai` terminated without recorded exit code. Module-only replay exit 0.
#print axioms for all nine new printed declarations and ABC: [propext, Classical.choice, Quot.sound]. No sorry, admit or custom axiom declarations.
HallPillai.lean SHA-256 `14d8c5ac00bc452ce09b9dcac3bc28ee6bd48f9f415c8bb6660b0c2dfb098420`.
