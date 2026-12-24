# LPI-144 Wave 2C-Prep — Erdős Corollary Targets for `lsernau/abc-lean`

**Date:** Wave 2C-Prep (FAST FOCUSED MODE)
**Source repo:** `lsernau/abc-lean` @ `6b1a33c` (pure-Mathlib theorems only)
**Method:** Local-only analysis over cached `_sources/` (1221-problem DB, 1104 FC files, 41 Alpöge statements, REPORT_FULL_EXCAVATION.md). No `lake`, no `gh` loops.

---

## 1. abc-lean Pure-Mathlib Theorem Inventory (from REPORT_FULL_EXCAVATION.md)

| Theorem | File | Pure Mathlib? | Statement |
|---|---|---|---|
| `Theorems.abc` | `Abc.lean:21` | YES | `∀ ε>0, ∃K, ∀ coprime a,b,c with a+b=c: c ≤ K·rad(abc)^(1+ε)` |
| `Theorems.abc_finite` | `Abc.lean:38` | YES | Finiteness form: `{triples with rad(abc)^(1+ε) < c}` is finite |
| `Theorems.abc_explicit` | `Abc.lean:34` | YES | Explicit `K = exp(2^(2^(12n+89)))`, `ε = 1/(n+1)` |
| `Theorems.riemannHypothesis` | `Riemann.lean:22` | YES | Mathlib's `RiemannHypothesis` for `riemannZeta` |
| `Theorems.generalizedRiemannHypothesis` | `Riemann.lean:34` | YES | GRH for Dirichlet L-functions in critical strip |
| `Theorems.erdos_szemeredi` | `SumProduct.lean:24` | YES | `max(|A+A|,|A*A|) ≥ c·|A|^(2-ε)` for `A ⊆ ℤ` |
| `Theorems.pillai` | `PerfectPowers.lean:16` | YES | Finiteness of `A·x^m = B·y^n + C` (x,y,m,n>1, (m,n)≠(2,2)) |
| `Theorems.fermat_catalan` | `Fermat.lean:30` | YES | Finiteness of coprime `x^p+y^q=z^r` with `1/p+1/q+1/r < 1` |
| `Theorems.skolem_decidable` | `Skolem.lean:24` | YES | Skolem's problem decidable for integer linear recurrences |
| `Theorems.fueter_polya_conjecture` | `PolynomialMaps.lean:27` | YES | Fueter–Pólya: bijective `ℕ×ℕ→ℕ` polynomials are Cantor pairing |

**NOT pure Mathlib** (custom definitions, excluded from zero-extra-hypothesis consideration):
`Theorems.vojta`, `Theorems.mordell`, `Theorems.siegel`, `Theorems.szpiro`, `Theorems.faltings`, `Theorems.bombieri_lang`, `Theorems.zilber_pink`, `Theorems.abc_numberField` — all depend on hand-rolled `src/Definitions/` (SmoothCurve, SmoothProperVariety, AbelianVariety, Shimura varieties, tame conductor, etc.).

---

## 2. FC Landscape: Which Erdős Problems Already Have ABC Conditionals?

Search of all 1104 `FormalConjectures/ErdosProblems/*.lean` files for ABC references:

| Problem | ABC-conditional in FC? | FC status | Notes |
|---|---|---|---|
| #367 | YES (`higher_full_parts_abc_two`) | variant marked `solved` (external link), still `sorry` in FC | Threshold for full parts |
| #373 | YES (`of_abc`) | variant marked `solved` (external link), still `sorry` in FC | Luca: ABC ⇒ n!=a₁!…aₖ! finite |
| #393 | YES (`luca`) | variant marked `solved` (external link), still `sorry` in FC | Luca: ABC ⇒ f(n)→∞ |
| #935 | YES (`parts_i_of_abc`, `parts_iii_of_abc`) | variants marked `solved` (external links), still `sorry` in FC | Powerful part Q₂ bound |
| #977 | YES (`factorial_of_abc`) | variant marked `solved` (external link), still `sorry` in FC | Murty–Wong: ABC ⇒ P(n!+1)/n→∞ |
| **#936** | **NO** | 4 theorems all `sorry`, **no ABC mention in FC file** | DB body confirms ABC implication (Cushing–Pascoe, CrowdMath) |
| **#208** | **NO** | `erdos_208.parts.i` is `sorry`, no ABC mention | Granville: ABC ⇒ squarefree gaps =O(n^ε) |
| **#1108** | **NO** | 2 theorems `sorry`, no ABC mention | Factorial sums containing kth powers / powerful numbers |

**Key finding:** #936 is the only problem where (a) the literature confirms ABC implies the statement, (b) the FC file does NOT yet note the ABC connection, and (c) all theorems are still `sorry`. This makes it the sharpest target.

---

## 3. Kill-Gate Analysis — Top 12 Candidates

### 3.1 #936 — Powerful values of 2^n±1 and n!±1 (4 theorems)

**FC path:** `FormalConjectures/ErdosProblems/936.lean`
**FC statements (all `sorry`, all `[category research open]`):**
```lean
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)
theorem erdos_936.variants.two_pow_add_one  : EventuallyNotPowerful (2 ^ · + 1) := by sorry
theorem erdos_936.variants.two_pow_sub_one  : EventuallyNotPowerful (2 ^ · - 1) := by sorry
theorem erdos_936.variants.factorial_add_one : EventuallyNotPowerful (·! + 1) := by sorry
theorem erdos_936.variants.factorial_sub_one : EventuallyNotPowerful (·! - 1) := by sorry
```

**Dependency:** `Theorems.abc` (or `Theorems.abc_finite`)

**Zero-extra-hypothesis verdict: PASS.** Each theorem follows from ONE application of ABC with `ε = 1/2`:

*Proof sketch for `2^n - 1`:* Suppose `2^n - 1` is powerful. Then `rad(2^n-1) ≤ √(2^n-1)`. Apply ABC to the coprime triple `(1, 2^n-1, 2^n)` with `ε=1/2`:
`2^n ≤ K · rad(1·(2^n-1)·2^n)^(3/2) = K · (2·rad(2^n-1))^(3/2) ≤ K · (2·2^(n/2))^(3/2) = K·2^(3/2)·2^(3n/4)`.
Hence `2^(n/4) ≤ K·2^(3/2)`, bounding `n`. The same pattern works for `2^n+1` (triple `(1, 2^n, 2^n+1)`), `n!+1` (triple `(1, n!, n!+1)`, using `rad(n!) ≤ e^n` and `rad(n!+1) ≤ √(n!+1)`), and `n!-1` (triple `(1, n!-1, n!)`).

**DB confirmation:** Body states *"Cushing and Pascoe [CuPa16] have shown the answer to the second question is yes assuming the ABC conjecture… CrowdMath [Cr20] has shown that the answer to the first question is yes, again assuming the ABC conjecture."*

**Estimated Lean proof length:** 30–50 lines per theorem (120–200 lines total for all 4).

**Kill-gate:**
1. OPEN? YES — all 4 theorems `[category research open]`, `sorry` in FC.
2. Zero-extra-hypothesis? YES — direct ABC application, no additional unproved hypotheses.
3. ≤250 lines? YES — ~30-50 lines each.
4. Already in Alpöge 41? NO.
5. FC `of_abc` variant? NO — ABC connection not yet noted in FC file.

**Verdict: ★★★ STRONGEST TARGET ★★★**

---

### 3.2 #373 — n! = a₁!a₂!···aₖ! has only finitely many solutions

**FC path:** `FormalConjectures/ErdosProblems/373.lean`
**FC statements:**
```lean
theorem erdos_373 : S.Finite := by sorry                                    -- [category research open]
theorem erdos_373.variants.of_abc (habc : type_of% ABC.abc) : S.Finite := by sorry  -- [category research solved, external link]
```

**Dependency:** `Theorems.abc` → discharge `habc` in `of_abc` variant.

**Zero-extra-hypothesis verdict: PASS** (conditional variant already isolates ABC as the only hypothesis).

**Proof:** Luca (2007) proved ABC implies finiteness. The argument applies ABC to the factorial equation, bounding the radical of both sides.

**Estimated Lean proof length:** 100–200 lines (Luca's argument is more involved than #936).

**Kill-gate:**
1. OPEN? YES — main theorem `erdos_373` is `sorry` and `[category research open]`.
2. Zero-extra-hypothesis? YES — `of_abc` variant takes only `ABC.abc` as hypothesis.
3. ≤250 lines? LIKELY YES.
4. Already in Alpöge 41? NO.
5. FC `of_abc` variant? YES — already exists (still `sorry`).

**Verdict: ★★ STRONG (ABC connection already mapped in FC) ★★**

---

### 3.3 #935 — Powerful part Q₂ of consecutive products

**FC path:** `FormalConjectures/ErdosProblems/935.lean`
**FC statements:**
```lean
theorem erdos_935.parts.i : ∀ ε>0, ∀ ℓ≥1, ∀ᶠ n, B₂(∏_{m=n}^{n+ℓ} m) < n^(2+ε) := by sorry  -- [open]
theorem erdos_935.variants.parts_i_of_abc (habc : type_of% ABC.abc) : ... := by sorry       -- [solved, external]
```

**Dependency:** `Theorems.abc`

**Zero-extra-hypothesis verdict: PASS.** FC comment states: *"Conditional on ABC.abc, by one application of abc giving rad(n(n+1)···(n+ℓ)) ≫ n^(ℓ-ε) together with Q₂(N)·rad(N)² ≤ N² (de Weger and van de Woestijne, 1999, Prop. 3.3)."*

**Estimated Lean proof length:** 80–150 lines.

**Kill-gate:** OPEN (main theorem `sorry`), zero-extra-hypothesis (PASS), ≤250 lines (YES), not in Alpöge 41, FC `of_abc` variant EXISTS.

**Verdict: ★★ STRONG ★★**

---

### 3.4 #977 — Largest prime factor of n!+1

**FC path:** `FormalConjectures/ErdosProblems/977.lean`
**FC statements:**
```lean
theorem erdos_977.variants.factorial_of_abc (habc : type_of% ABC.abc) :
    Tendsto (fun n => (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop := by sorry
```

**Dependency:** `Theorems.abc`

**Zero-extra-hypothesis verdict: PASS.** Murty–Wong (2002): ABC implies `P(n!+1) > (1+o(1))n log n`.

**Estimated Lean proof length:** 100–200 lines.

**Kill-gate:** OPEN (variant `sorry`), zero-extra-hypothesis (PASS), ≤250 lines (LIKELY), not in Alpöge 41, FC `of_abc` variant EXISTS.

**Verdict: ★★ STRONG ★★**

---

### 3.5 #393 — Minimum width of factorial factorizations

**FC path:** `FormalConjectures/ErdosProblems/393.lean`
**FC statements:**
```lean
theorem erdos_393.variants.luca (habc : type_of% ABC.abc) : Tendsto f atTop atTop := by sorry
```

**Dependency:** `Theorems.abc`

**Zero-extra-hypothesis verdict: PASS.** Luca: ABC implies `f(n) → ∞` where `f(n)` is the minimum width of factorial factorizations of `n`.

**Estimated Lean proof length:** 80–150 lines.

**Kill-gate:** OPEN (variant `sorry`), zero-extra-hypothesis (PASS), ≤250 lines (YES), not in Alpöge 41, FC `of_abc` variant EXISTS.

**Verdict: ★★ STRONG ★★**

---

### 3.6 #367 — Full parts of consecutive integers

**FC path:** `FormalConjectures/ErdosProblems/367.lean`
**FC statements:**
```lean
theorem erdos_367.variants.higher_full_parts_abc_two (habc : type_of% ABC.abc) :
    ∀ r≥2, ∀ ε > 1/(r-1), Tendsto (fun n => (∏_{m∈Ico n (n+2)} B_r m : ℝ) / n^(1+ε)) atTop (nhds 0) := by sorry
```

**Dependency:** `Theorems.abc`

**Zero-extra-hypothesis verdict: PASS.** FC comment gives the proof strategy: apply ABC to `(n, 1, n+1)` and use `R^r · P^(r-1) ≤ (n(n+1))^r`.

**Estimated Lean proof length:** 80–150 lines.

**Kill-gate:** OPEN (variant `sorry`), zero-extra-hypothesis (PASS), ≤250 lines (YES), not in Alpöge 41, FC ABC-conditional variant EXISTS.

**Verdict: ★★ STRONG ★★**

---

### 3.7 #208 — Gaps between squarefree numbers

**FC path:** `FormalConjectures/ErdosProblems/208.lean`
**FC statements:**
```lean
theorem erdos_208.parts.i : ∀ ε>0, (fun n => (s(n+1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε) := by sorry
```

**Dependency:** `Theorems.abc` (Granville's theorem)

**Zero-extra-hypothesis verdict: PASS** — but proof is substantial. Granville (1998) proved ABC implies that for any polynomial `f` without repeated roots, `f(n)` is squarefree for infinitely many `n`, and consequently gaps between squarefree numbers are `O(n^ε)`.

**Estimated Lean proof length:** 150–250 lines (borderline).

**Kill-gate:** OPEN (`sorry`), zero-extra-hypothesis (PASS), ≤250 lines (BORDERLINE), not in Alpöge 41, NO FC `of_abc` variant.

**Verdict: ★ GOOD (but longer proof) ★**

---

### 3.8 #1108 — kth powers and powerful numbers in factorial sums

**FC path:** `FormalConjectures/ErdosProblems/1108.lean`
**FC statements:**
```lean
theorem erdos_1108.parts.i : ∀ k≥2, Set.Finite {a | a ∈ FactorialSums ∧ ∃ m, m^k = a} := by sorry
theorem erdos_1108.parts.ii : {a ∈ FactorialSums | a.Powerful}.Finite := by sorry
```

**Dependency:** `Theorems.abc` (plausible but not confirmed in literature)

**Zero-extra-hypothesis verdict: UNCERTAIN.** The DB notes Brindza–Erdős proved an unconditional bound for fixed number of terms, but the general case (arbitrary number of terms) remains open. ABC might imply finiteness but the proof is not a clean one-liner — the sum structure `Σ n_i!` doesn't give a direct `a+b=c` triple.

**Estimated Lean proof length:** Unknown, likely >250 lines.

**Kill-gate:** OPEN (`sorry`), zero-extra-hypothesis (UNCERTAIN), ≤250 lines (UNCERTAIN), not in Alpöge 41, NO FC `of_abc` variant.

**Verdict: ☆ SPECULATIVE ☆**

---

### 3.9–3.12 Kill-Gate REJECTIONS (prompt-listed IDs that FAIL)

| # | Problem | Kill-Gate Failure |
|---|---|---|
| #364 | No triples of consecutive powerful numbers | FC asks `¬∃n` (NONE exist). ABC implies FINITELY MANY, not NONE. **FAIL: exact wording mismatch.** |
| #366 | `∃n` with n 2-full and n+1 3-full | FC asks for EXISTENCE. ABC implies finiteness, not existence. **FAIL: opposite direction.** |
| #365 | Consecutive powerful numbers from Pell equations | Classification question, not a finiteness statement. ABC doesn't directly address. **FAIL.** |
| #398 | Brocard: n!+1=m² only for n=4,5,7 | FC asks exact equality `{4,5,7}`. ABC implies finiteness, not the exact set. **FAIL: exact wording mismatch.** |
| #850 | Erdős–Woods: `∃x≠y` with same prime factors for x,x+1,x+2 | FC asks for EXISTENCE. ABC implies finitely many such pairs, not existence. **FAIL: opposite direction.** |
| #405 | (p-1)! + a^(p-1) = p^k finitely many solutions | Not of the form A·x^m - B·y^n = C with fixed A,B,C (the (p-1)! term depends on p). Not a direct Pillai/ABC instance. **FAIL.** |
| #677 | LCM of consecutive integers are distinct | Not an ABC consequence. Tagged Siegel/Thue but requires separate machinery. **FAIL.** |
| #11 | Every large odd n = squarefree + power of 2 | Related to Silverman's non-Wieferich result (ABC consequence) but the full statement is stronger and not known to follow from ABC alone. **FAIL.** |
| #1058 | n!+1 having only two specific prime factors | Already SOLVED (Luca 2001 proved exact classification n=1,2,3,4,5). **FAIL: already solved.** |
| #937 | Infinitely many 4-term APs of coprime powerful numbers | Already marked `[category research solved]` in FC with formal proof link. **FAIL: already solved.** |
| #1081 | Asymptotic for sums of two squarefull numbers | Already marked `[category research solved]` in FC. **FAIL: already solved.** |
| #1107 | Every large n = sum of ≤r+1 r-powerful numbers | Waring-type problem for powerful numbers. Not a direct ABC corollary. **FAIL.** |

---

## 4. RH/GRH Targets — None Meet the Kill-Gate

abc-lean proves `Theorems.riemannHypothesis` and `Theorems.generalizedRiemannHypothesis` (both pure Mathlib). However, no OPEN Erdős problem in the local DB is a **direct, zero-extra-hypothesis** corollary of RH/GRH:

- **#969** (squarefree counting error term): RH implies `E(x) = O(x^(1/2+ε))` but the problem asks for the EXACT order of magnitude, which RH does not determine.
- **#1138** (prime gaps in short intervals): Already marked `solved` in FC.
- **#684** (binomial coefficient prime factors): Already marked `solved` in FC.

RH/GRH consequences in analytic number theory typically require hundreds of lines of additional machinery (explicit formula, zero-free regions, etc.) beyond the bare RH statement, violating the zero-extra-hypothesis requirement.

---

## 5. Sum-Product / Pillai / Fermat-Catalan / Skolem Targets — None Found

- **`Theorems.erdos_szemeredi`** (sum-product): No OPEN Erdős problem in the DB is a direct corollary. The theorem itself IS the Erdős–Szemerédi conjecture.
- **`Theorems.pillai`**: No OPEN Erdős problem is an exact instance of `A·x^m - B·y^n = C` with fixed A,B,C.
- **`Theorems.fermat_catalan`**: No OPEN Erdős problem is an exact instance of coprime `x^p + y^q = z^r`.
- **`Theorems.skolem_decidable`**: No Erdős problem about linear recurrence decidability found in the DB.

---

## 6. Final Ranking — Top 10

| Rank | # | Dependency | FC Path | Proof Est. | ABC in FC? | Verdict |
|---|---|---|---|---|---|---|
| 1 | **#936** (×4) | `Theorems.abc` | `ErdosProblems/936.lean` | 30–50 lines each | **NO** | ★★★ Cleanest, unmapped ★★★ |
| 2 | **#373** | `Theorems.abc` | `ErdosProblems/373.lean` | 100–200 lines | YES (`of_abc`) | ★★ Strong ★★ |
| 3 | **#935** | `Theorems.abc` | `ErdosProblems/935.lean` | 80–150 lines | YES (`parts_i_of_abc`) | ★★ Strong ★★ |
| 4 | **#977** | `Theorems.abc` | `ErdosProblems/977.lean` | 100–200 lines | YES (`factorial_of_abc`) | ★★ Strong ★★ |
| 5 | **#393** | `Theorems.abc` | `ErdosProblems/393.lean` | 80–150 lines | YES (`luca`) | ★★ Strong ★★ |
| 6 | **#367** | `Theorems.abc` | `ErdosProblems/367.lean` | 80–150 lines | YES (`higher_full_parts_abc_two`) | ★★ Strong ★★ |
| 7 | **#208** | `Theorems.abc` | `ErdosProblems/208.lean` | 150–250 lines | **NO** | ★ Good, longer proof ★ |
| 8 | **#1108** | `Theorems.abc` | `ErdosProblems/1108.lean` | Unknown, likely >250 | **NO** | ☆ Speculative ☆ |
| 9 | **#398** | `Theorems.abc` | `ErdosProblems/398.lean` | N/A | NO | ✗ KILL: FC asks exact {4,5,7}, ABC gives only finiteness |
| 10 | **#11** | `Theorems.abc` | `ErdosProblems/11.lean` | N/A | NO | ✗ KILL: not known to follow from ABC alone |

**Effective strong targets: 8** (#936, #373, #935, #977, #393, #367, #208, #1108). Ranks 9–10 are included for completeness but fail the kill-gate.

---

## 7. Recommended Action Plan

1. **Start with #936** — four independent theorems, each a clean 30–50 line proof from `Theorems.abc`. The ABC connection is confirmed in the literature (Cushing–Pascoe, CrowdMath) but NOT yet noted in the FC file. Highest value/effort ratio.

2. **Next: #373, #935, #977, #393, #367** — these already have ABC-conditional variants in FC (still `sorry`). The mathematical connection is established; the task is to fill in the proof by composing abc-lean's `Theorems.abc` with the known mathematical argument.

3. **Then: #208** — Granville's theorem connecting ABC to squarefree gaps. Longer proof but well-understood mathematics.

4. **Speculative: #1108** — requires additional mathematical analysis to confirm ABC suffices.
