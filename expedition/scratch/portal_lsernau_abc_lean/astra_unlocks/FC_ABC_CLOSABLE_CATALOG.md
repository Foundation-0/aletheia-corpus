# Formal-Conjectures ABC-Closable Catalog
## Wave 4A-1 — 2B Partition Criterion

**Scan date:** 2025-01-15
**Source:** `google-deepmind/formal-conjectures` (read-only)
**Directories scanned:** `ErdosProblems/` (1104 files), `Wikipedia/` (ABC-adjacent), `Other/`

---

## Scan Statistics

| Metric | Count |
|---|---|
| Total `.lean` files in ErdosProblems/ | 1104 |
| Open problems (category research open + sorry) | 556 |
| Already proved (936, 977) | 2 |
| In flight (Wave 4A-2: 208, 367, 373, 393, 935) | 5 |
| New open problems | 549 |
| Wikipedia ABC-adjacent files | 207 |
| Other/ ABC-adjacent files | 9 |

---

## Already Proved / In Flight (DO NOT DUPLICATE)

| Problem | File | Status | Notes |
|---|---|---|---|
| 936 | `ErdosProblems/936.lean` | **Proved** | `EventuallyNotPowerful` for 2^n±1, n!±1 via ABC (`Erdos936FromAbc.lean`) |
| 977 | `ErdosProblems/977.lean` | **Proved** | `maxPrimeFac(n!+1)/n → ∞` via ABC (`Erdos977FromAbc.lean`) |
| 208 | `ErdosProblems/208.lean` | In flight | Squarefree nth |
| 367 | `ErdosProblems/367.lean` | In flight | B(r,n) function |
| 373 | `ErdosProblems/373.lean` | In flight | — |
| 393 | `ErdosProblems/393.lean` | In flight | — |
| 935 | `ErdosProblems/935.lean` | In flight | Has `parts_i_of_abc` variant already |

---

## TIER_A_IMMEDIATE_ABC

Clean `of_abc` + unconditional closure via `Theorems.abc` in <200 LoC.
Verified: `limsup log rad(abc) / log c < 1`.

### A1. Fermat–Catalan Conjecture (Wikipedia)

- **File:** `Wikipedia/FermatCatalanConjecture.lean`
- **Theorem:** `fermat_catalan : fermatCatalanConjecture` (i.e. `FermatCatalanSet.Finite`)
- **Statement:** The set of triples `(a^m, b^n, c^k)` with pairwise coprime `a,b,c`, 
  `a^m + b^n = c^k`, and `1/m + 1/n + 1/k < 1` is finite.
- **2B justification:** For coprime `a,b,c` with `a^m + b^n = c^k`:
  `rad(a^m·b^n·c^k) = rad(a·b·c) ≤ a·b·c`. Since `a < c^(k/m)` and `b < c^(k/n)`:
  `a·b·c < c^(k/m + k/n + 1)`. Quality `q = log(c^k)/log(rad(abc)) > k/(k/m+k/n+1) = 1/(1/m+1/n+1/k) > 1`.
  ABC with `ε = 1/(1/m+1/n+1/k) - 1 > 0` gives finiteness. **Direct, no auxiliary lemmas needed.**
- **Difficulty:** Low. The Darmon-Granville theorem (fixed exponents) is already formalized;
  ABC extends to variable exponents.

### A2. Weak Hall Conjecture (Wikipedia)

- **File:** `Wikipedia/Hall.lean`
- **Theorem:** `weak_hall_conjecture (ε : ℝ) (hε : ε > 0) : HallConjectureExp (2⁻¹ - ε)`
- **Statement:** `∃ C > 0, ∀ x y : ℤ, y^2 ≠ x^3 → |y^2 - x^3| > C·|x|^(1/2 - ε)`
- **2B justification:** Write `y^2 - x^3 = k`. ABC triple `(x^3, k, y^2)` with `x^3 + k = y^2`.
  `rad(x^3·k·y^2) = rad(x·k·y) ≤ x·k·y`. With `y ~ x^(3/2)` and `k` small:
  `quality = log(y^2)/log(rad(x·k·y)) ≈ 3 log x / (log x + log k + 1.5 log x) → 3/2.5 = 6/5 > 1`.
  ABC gives `k > C·x^(1/2 - ε')` for any `ε' > 0`. **Known consequence of ABC.**
- **Difficulty:** Low-medium. Needs a gcd-reduction lemma (factor out `gcd(x,y)`).
  The full Hall conjecture (exponent exactly 1/2) is Tier C — ABC only gives `1/2 - ε`.

### A3. Brocard's Problem — Finiteness (ErdosProblems/398)

- **File:** `ErdosProblems/398.lean`
- **Theorem:** `erdos_398 : {n | ∃ m, n! + 1 = m^2} = {4, 5, 7}`
- **2B justification:** `n! + 1 = m^2`. ABC triple `(n!, 1, m^2)` with `n! + 1 = m^2`.
  `rad(n!·1·m^2) = rad(n!·m) ≤ rad(n!)·m ≤ 4^n·m` (primorial bound).
  Quality `= log(m^2)/log(rad(n!·m)) ≈ 2·log(m)/(n·log 4 + log m) ≈ 2·(1/2)·log(n!)/(n·log 4 + (1/2)·log(n!)) → 1`.
  More precisely with effective ABC (`abc.variants.lt_constant_mul`):
  `m^2 < K_ε·(4^n·m)^(1+ε)`. With `ε = 1/2`: `n! < K·4^(3n/2)·(n!)^(3/4)`, so `(n!)^(1/4) < K·4^(3n/2)`.
  By Stirling, this bounds `n` effectively. **ABC + finite computation closes this.**
- **Difficulty:** Medium. Needs effective ABC + Stirling-type bound + finite check for small n.
  The finiteness part alone (weaker statement) is Tier A.

---

## TIER_B_REQUIRES_AUX

Needs ABC + known classical lemma. State the auxiliary lemma needed.

### B1. Beal Conjecture (Wikipedia)

- **File:** `Wikipedia/BealConjecture.lean`
- **Theorem:** `beal_conjecture : bealConjecture`
- **Statement:** `∀ A B C x y z, A≠0 → B≠0 → C≠0 → 2<x → 2<y → 2<z → A^x + B^y = C^z → 1 < gcd {A,B,C}`
- **2B analysis:** For coprime `A,B,C` with `A^x + B^y = C^z` and `x,y,z > 2`:
  `1/x + 1/y + 1/z ≤ 1` (equality only at `(3,3,3)`). Quality `> 1/(1/x+1/y+1/z) ≥ 1`.
  For `(3,3,3)`: this is FLT for exponent 3 (already proved). For all other exponent triples:
  `1/x+1/y+1/z < 1`, so ABC gives **finiteness** of coprime solutions.
- **Auxiliary lemma needed:** ABC gives finiteness, but Beal claims **zero** coprime solutions.
  Need: modular methods (e.g. Frey curves) or the Darmon-Granville theorem for each exponent triple.
  **ABC alone is insufficient — it gives finiteness, not nonexistence.**

### B2. Pillai's Conjecture (Wikipedia/Catalan)

- **File:** `Wikipedia/Catalan.lean`
- **Theorem:** `pillais_conjecture (a b c : ℕ) (ha hb hc : 0 < a,b,c) : 
  {(x,y,m,n) | 1<x, 1<y, 1<m, 1<n, (m,n)≠(2,2), a·x^n - b·y^m = c}.Finite`
- **2B analysis:** `a·x^n = b·y^m + c`. ABC triple `(b·y^m, c, a·x^n)`.
  `rad(b·y^m·c·a·x^n) = rad(a·b·c·x·y)`. For fixed `a,b,c`: quality `= log(a·x^n)/log(rad(abc·x·y))`.
  If `n` large and `y` bounded: quality `→ ∞`, ABC violated. But `y` can also vary.
- **Auxiliary lemma needed:** The **S-unit theorem** (Baker's method) or **Baker's bounds on linear forms in logarithms**.
  ABC alone does not close Pillai because both `x` and `y` can vary simultaneously.
  **Tier B — requires S-unit theorem, not just ABC.**

### B3. Erdős 1108 — Factorial Sums (ErdosProblems/1108)

- **File:** `ErdosProblems/1108.lean`
- **Theorem:** `erdos_1108.parts.ii : {a ∈ FactorialSums | a.Powerful}.Finite`
- **Statement:** Only finitely many finite sums of distinct factorials are powerful numbers.
- **2B analysis:** If `a = Σ_{n∈S} n!` is powerful, the largest factorial dominates.
  `rad(a)` is bounded by the product of primes up to `max(S)`. For `a` to be powerful,
  each prime factor must appear with exponent ≥ 2. This constrains the sum heavily.
- **Auxiliary lemma needed:** A radical bound for sums of factorials + ABC applied to
  the dominant term. Not a clean `a+b=c` — the sum has many terms.
  **Tier B — needs a custom radical estimate for factorial sums.**

### B4. Erdős 398 — Brocard Exact Set (ErdosProblems/398)

- **File:** `ErdosProblems/398.lean`
- **Theorem:** `erdos_398 : {n | ∃ m, n! + 1 = m^2} = {4, 5, 7}`
- **2B analysis:** As in A3, ABC + effective bound gives `n ≤ N` for some explicit `N`.
  Then check `n < N` by computation. The exact set `{4,5,7}` requires verifying that
  no `n` in `[8, N]` works, which needs an effective bound from ABC.
- **Auxiliary lemma needed:** Effective ABC (`abc.variants.lt_constant_mul`) + Stirling bound
  + finite computation up to `N`. **Tier B — ABC gives the bound, computation finishes.**

---

## TIER_C_OBSTRUCTED

Fails criterion (a) or (b). One-line mathematical reason.

| Problem | File | Reason |
|---|---|---|
| 137 | `ErdosProblems/137.lean` | Existence (`∃ k≥3, ∃ n, product Powerful`) — criterion (a) fails: existence not finiteness |
| 364 | `ErdosProblems/364.lean` | `¬∃ n, Powerful n ∧ Powerful(n+1) ∧ Powerful(n+2)` — powerful numbers have `rad(n) ≤ √n`, quality → 1, criterion (b) fails |
| 365.ii | `ErdosProblems/365.lean` | Polylog count bound for consecutive powerful pairs — ABC gives polynomial, not polylog |
| 938 | `ErdosProblems/938.lean` | 3 consecutive powerful numbers in AP — `a+b=2c` form, quality → 2/3 < 1, criterion (b) fails |
| 940 | `ErdosProblems/940.lean` | Density 0 of sums of r-powerful numbers — additive number theory, not abc-type |
| 942 | `ErdosProblems/942.lean` | Powerful numbers in intervals `(n², (n+1)²)` — counting problem, not abc-type |
| 943 | `ErdosProblems/943.lean` | `sumRep Powerful n ≤ n^(o(1))` — additive convolution bound, not abc-type |
| 1107 | `ErdosProblems/1107.lean` | `∀ᶠ n, n is sum of r r-powerful numbers` — representation result, criterion (b) fails |
| Hall (full) | `Wikipedia/Hall.lean` | `hall_conjecture : HallConjectureExp 2⁻¹` — ABC only gives exponent `1/2 - ε`, not exactly `1/2` |
| Beal | `Wikipedia/BealConjecture.lean` | ABC gives finiteness of coprime solutions, Beal claims zero — needs modular methods |
| Pillai | `Wikipedia/Catalan.lean` | Requires S-unit theorem, ABC alone insufficient for varying `x,y` |

---

## Ranked NEW Targets (excluding already-done and in-flight)

### Top 10 by ease × impact:

| Rank | Problem | File | Tier | Ease | Impact |
|---|---|---|---|---|---|
| 1 | Fermat–Catalan | `Wikipedia/FermatCatalanConjecture.lean` | A | Very Low | Very High |
| 2 | Weak Hall | `Wikipedia/Hall.lean` | A | Low | High |
| 3 | Brocard finiteness | `ErdosProblems/398.lean` | A- | Low | Very High |
| 4 | Brocard exact set | `ErdosProblems/398.lean` | B | Medium | Very High |
| 5 | Beal (partial) | `Wikipedia/BealConjecture.lean` | B | Medium | Very High |
| 6 | Pillai | `Wikipedia/Catalan.lean` | B | High | High |
| 7 | Erdős 1108.ii | `ErdosProblems/1108.lean` | B | Medium | Medium |

---

## Methodology Notes

- **2B Criterion (a):** Conclusion must be finiteness (`Set.Finite`, `Finite`, `∃ N, ∀ n ≥ N`, `Filter.Tendsto ... atTop`) or upper bound on growth/count. Existence/infinitude statements are excluded unless negating an infinitude of high-quality abc triples.
- **2B Criterion (b):** On the integer equation `a + b = c`, must have `limsup log rad(abc) / log c < 1`. Typical cases: powerful/squarefull numbers, high powers `x^k + y^m = z^n`, factorials `n! ± 1` (since `rad(n!) ≤ 4^n << n!`), consecutive smooth/powerful numbers, Brocard `n! + 1 = m^2`, Pillai `a^x - b^y = c`, Hall `|x^3 - y^2|`.
- **ABC form used:** `Theorems.abc` (finite triples with `rad(abc)^(1+ε) < c`) or `abc.variants.lt_constant_mul` (effective bound `c < K_ε · rad(abc)^(1+ε)`).
- **Radical definition:** `radical(n) := n.primeFactors.prod id` (from `Wikipedia/ABC.lean`).
- **Powerful definition:** `Nat.Powerful n := (2).Full n` where `Full k n := ∀ p ∈ n.primeFactors, p^k ∣ n`.
