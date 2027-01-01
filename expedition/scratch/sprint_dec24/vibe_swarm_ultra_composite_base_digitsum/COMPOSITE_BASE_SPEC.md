# COMPOSITE_BASE_SPEC.md

**Composite-base low-digit-sum perfect powers: exact mechanism, scan map, obstructions, and falsifiable theorem targets**

Date: 2026-12-31 · Role: composite-base digit-sum & modular-carry obstruction excavation
Companion artifacts (relative paths): `scan_composite_bases.py`, `scan_output.txt`,
`verify_spec_families.py`, `verify_spec_families_output.txt`; T0 audit inputs in `refs/`.

---

## 1. Exact algebraic mechanism (duodecimal `s_12(n^k) = 4` theorem, generalized)

### 1.1 Carry-free bijection (regime boundary `s < b`)

For any base `b ≥ 2` and digit sum `s`:

- **Always true:** `s_b(N) = s` ⟹ `N` is a sum of exactly `s` powers of `b` (multiset):
  the digit decomposition `N = Σ d_i b^i`, `Σ d_i = s`, `0 ≤ d_i < b` gives `d_i` copies of `b^i`.
- **Converse holds iff `s < b` (carry-free regime):** a multiset of `s` powers of `b` puts
  `≤ s < b` copies at each position, so **no radix carry can occur** and the digit sum of the
  sum is exactly `s`. Hence for `s < b`:
  `{N : s_b(N) = s} = {Σ_{i=1..s} b^{e_i} : e_i ≥ 0}` — an exact, carry-free bijection.
- **Carry-coupled regime `s ≥ b`:** multisets of size `s` may undergo radix carries (each
  carry reduces the digit sum by `b−1`); the bijection breaks. Raw carries alone do **not**
  imply genuine non-linear Witt-polynomial coupling — whether the `s ≥ b` regime inherits
  Witt-polynomial obstructions is a separate open structural question (target T10). The
  size-`s` multiset enumeration plus a true-digit-sum filter remains **complete** for
  `s_b(N) = s` (every `N` with `s_b(N) = s` arises from its own digit multiset of size `s`).

All bases in this scan (`b ∈ {6,10,12,14,15,18,20,24,30,36}`) with `s ≤ 6` are carry-free
except the single boundary case **`(b,s) = (6,6)`** (`s = b`), where the scan observed
23 carry-filtered multisets — direct evidence that radix carries occur at `s = b`
(not by itself evidence of Witt-polynomial coupling; see T10).

### 1.2 Reduction and the prime-power p-adic valuation splitting invariant

Write a carry-free solution as `N = n^k = Σ_{i=1..s} b^{e_i}`, let `d = min e_i`, and factor:
`N = b^d · S` with `S = Σ b^{e_i − d} ≡ t (mod b)`, where `t = #{i : e_i = d} ≥ 1`
(`t` = number of minimal exponents; `t = 1` is the generic branch, `t ≥ 2` the degenerate branches).

For `b = ∏_{p|b} p^{α_p}` and every prime `p | b`:

```
v_p(n^k) = α_p·d + v_p(S)   and   k | v_p(n^k)          (since N = n^k)
```

Eliminating `d` between any two primes `p, q | b` gives the **splitting invariant**:

```
k  |  α_q·v_p(S) − α_p·v_q(S)      for all pairs p, q | b
```

This product form is the **exact primary statement**. The divided form
`v_p(S)/α_p − v_q(S)/α_q ≡ 0 (mod k)` follows **only when `gcd(α_p·α_q, k) = 1`** —
dividing the congruence by `α_p·α_q` requires invertibility modulo `k`, which exactness of
the individual integer divisions does not by itself provide. For `b = 12 = 2²·3` (α₂=2, α₃=1)
the product form is the paper's invariant **`k | v₂(S) − 2·v₃(S)`** (the `v₂/α₂ − v₃/α₃`
splitting, valid as a divided form only for `k` coprime to 2).

Per-base invariants (machine-computed, `scan_output.txt` Part F):

| base | factorization | splitting invariant(s) |
|---|---|---|
| 6 | 2·3 | `k \| v₂(S) − v₃(S)` |
| 10 | 2·5 | `k \| v₂(S) − v₅(S)` |
| 12 | 2²·3 | `k \| v₂(S) − 2v₃(S)` |
| 14 | 2·7 | `k \| v₂(S) − v₇(S)` |
| 15 | 3·5 | `k \| v₃(S) − v₅(S)` |
| 18 | 2·3² | `k \| 2v₂(S) − v₃(S)` |
| 20 | 2²·5 | `k \| v₂(S) − 2v₅(S)` |
| 24 | 2³·3 | `k \| v₂(S) − 3v₃(S)` |
| 30 | 2·3·5 | `k \| v₂−v₃`, `k \| v₂−v₅`, `k \| v₃−v₅` (three pairwise) |
| 36 | 2²·3² | `k \| 2v₂(S) − 2v₃(S)` |

### 1.3 Degenerate-branch killing: the exact `I_b(t)` map

For a degenerate branch (`t ≥ 2`, or `t = s` where `S = s` exactly), `S ≡ t (mod b)`.
Whenever `v_p(t) < α_p` for all `p | b`, the valuations are pinned exactly:
`v_p(S) = v_p(t)`, so the invariant value

```
I_b(t) = α_q·v_p(t) − α_p·v_q(t)
```

is **exponent-independent**, and the branch is **adically excluded for exponent `k` iff
`k ∤ I_b(t)`**. Machine-computed exact values (structural cells; `scan_output.txt` Part F),
`s = 4` — "not excluded" below means only that the adic obstruction is absent:

| base | t=2 | t=3 | t=4 (=s, S=4) | adic exclusion for k ≥ 3 |
|---|---|---|---|---|
| 12 | I=1 | I=−2 (empirically unique over exps ≤ 10) | I=2 | **all excluded** (paper Lemma 1(2): {2,1,−2} ∤ k) |
| 24 | I=1 | I ∈ {−9,−3} | I=2 | t=3 **not excluded** for k=3 (3 \| −9); explicit family `n=3·24^j` found by scan (witness `27 = 3 + 24`) |
| 18 | CASE | I=−1 | I=4 | t=4 **not excluded** for k=4 (4 \| 4); explicit family `n=6·18^j` found by scan (witness `1296 = 4·18²`) |
| 15 | I=0 | CASE | I=0 | degenerate branches never exclude; explicit k=4,5,8 families found by scan |
| 6, 10, 14, 20, 30, 36 | mixed (see Part F) | | | per-base table in `scan_output.txt` |

**Logic discipline:** invariant survival never implies existence — it only removes the adic
exclusion. Every existence claim in this spec rests on an explicit scan witness (verified in
`verify_spec_families.py`); every non-existence claim rests on a proven modular kill (§3.4),
a proven theorem (paper, for `b=12, s=4, k≥3`), or an explicit enumeration bound (§3.3) —
never on the invariant alone. This map **explains the cross-base contrast** found by the
scan (§3.3): base 12 excludes all degenerate branches for `s=4, k≥3` (only the generic
`t=1` branch survives, closed by the paper's torus + analytics), while for base 24 the
`t=3` branch is not excluded for `k=3` (`I=−9`) and the scan exhibits `n=3·24^j`; base 18
`t=4` not excluded for `k=4` (`I=4`), scan exhibits `n=6·18^j`; base 15 never excludes.
For `b=12, s=5`: `t=3` gives `I ∈ {−6,−2}` and `t=4` gives `I ∈ {2,4}` — the divisors
`≥ 2` of these `I` values are exactly `{2,3,4,6}`, matching the scan, which found solutions
**exactly** for `k ∈ {2,3,4,6}` (existence by explicit witness) and none for other
`k ≤ 12` up to the stated bounds (for those `k` non-existence is a target, T2 — the
invariant alone does not provide it, since the generic branches have `I = 0`).

### 1.4 Generic branch (`t = 1`) and the unit automorphism

`S ≡ 1 (mod b)` ⟹ `v_p(S) = 0` for all `p | b` ⟹ `k | α_p·d` for all `p` ⟹ `k | d·gcd_p(α_p)`.
For `b = 12`, `gcd(2,1) = 1` ⟹ `k | d`, and `y = n / 12^{d/k}` satisfies
`y^k = 12^{a'} + 12^{b'} + 12^{c'} + 1`, `gcd(y,12) = 1`, `y ≥ 2` (paper eq. (2)).
For prime `q ≥ 7` with `gcd(q, φ(p^{c·α_p})) = 1` for all `p | b`, the map `x → x^q` is an
automorphism of each `(Z/p^{c·α_p}Z)×`, so `y^q ≡ 1 (mod b^c)` ⟹ `b^c | (y−1)` ⟹ `y ≥ b^c + 1`;
this kills the equal-exponent branch (`y^q = 3·12^a + 1` dead since `(12^a+1)^7 > 3·12^a+1`).

### 1.5 mod-(b−1) and mod-(b+1) necessary conditions (proven obstructions)

- `b ≡ 1 (mod b−1)` ⟹ `N ≡ s_b(N) (mod b−1)`, so `s_b(n^k) = s` requires
  `n^k ≡ s (mod b−1)`. If `s mod (b−1) ∉ {r^k mod (b−1) : r}`, the pair `(b,s,k)` is
  **proven impossible**. Paper case: `b=12`, 5th powers mod 11 = {0,1,10} ∌ 4 ⟹ `5 ∤ k`.
  Scan extension (proven): `5 | k` kills **all** `s ∈ {2..6}` for `b=12`; full table in §3.4.
- `b ≡ −1 (mod b+1)` ⟹ `N ≡` alternating digit sum, which for digit sum `s` lies in
  `{s, s−2, …, −s}`; if no `k`-th power residue mod `b+1` lies in that set, proven impossible.
  (In this scan's range mod-(b+1) never killed anything — mod-(b−1) is the sharp one.)

### 1.6 Bugeaud `g = 1` trick when `4 | b`

Bugeaud's composite-`m`-adic linear-form bound needs the parameter `g = 1`, whose
precondition involves `ν_p(α_j − 1)` versus `ν_p(m)` at every `p | m` (with a dyadic
`≥ 2` requirement at `p = 2` in the paper's usage). **Paper's `b = 12` instance:**
`12^c | (y−1)` gives `ν₂(y−1) ≥ 2c ≥ 2` and `ν₂(12^c) = 2c`, `ν₃(y−1) ≥ c = ν₃(12^c)`,
so `g = 1` holds for every `c ≥ 1` including `c = 1`, and the unconditional constant
`C = 66.8` applies with zero multiplicative-independence case analysis.
**Generalization (corrected inequalities):** for `4 | b`, `ν₂(b^c) = c·ν₂(b) ≥ 2c`
(equality only when `ν₂(b) = 2`, e.g. `b ∈ {12, 20, 36}`; `b = 24` has `ν₂(b) = 3`), and
`ν₂(y−1) ≥ ν₂(b^c) ≥ 2c ≥ 2` holds automatically from `b^c | (y−1)`. For **odd** `b`
(e.g. `b = 15`) **no dyadic condition arises at all** — the precondition reduces to
`ν_p(y−1) ≥ ν_p(b^c)` for odd `p | b`, which follows directly from `b^c | (y−1)`.
For even `b` with `ν₂(b) = 1` (`b ∈ {6, 10, 14, 18, 30}`), the dyadic precondition at
`c = 1` (`ν₂(y−1) ≥ 2`) is **not** automatic (`b | y−1` gives only `≥ 1`), so `g = 1`
fails at `c = 1` and forces the independence case analysis there (for `c ≥ 2` it holds
automatically). The exact precondition should be checked against the published theorem
statement — an external-constant dependency of the same kind as audit finding F4.

### 1.7 Analytic closure architecture (paper Pillars III–IV, as audited)

Laurent (Cor. 2, Table 1) bounds `(a−b)/a < θ₁₂(q)`; Bugeaud (Thm. 2, `m = 12^c`, `g=1`,
`C=66.8`) bounds `b/a < β(q)`; `θ + β < 1` closes all primes `q ≥ K0(12) = 7367`;
progressive 3D torus coverings on `(Z/MZ)³` with Lucas-certified witness primes close each
prime `7 ≤ q ≤ 7351` (934 primes, 4749 distinct witnesses); exponent-divisor reduction
(`d | k`) closes composite `k`. Audit findings structure (T0, `refs/`):

- **F9 (exact):** paper Theorem 2 proof claims `ord_p(12) ∈ {6,9,18}` for
  `P3 = {19,37,157,1801,80749}`; actual orders are **`[6,9,3,18,9]`** —
  **`ord_157(12) = 3`** (`12³ = 1728 = 11·157 + 1`), omitted from the paper's set.
  Load-bearing claim `ord | M = 18` holds (3 | 18); proof-text inaccuracy only.
  `P4 = {5,13,29,89,233}` orders `[4,2,4,8,8]`, all in the claimed `{2,4,8}`.
  (Re-verified exactly in `verify_spec_families.py` checks F9a–F9c.)
- **F2 (convention):** switch-point convention mismatch — paper/cert report the Bugeaud
  `c=1` crossing (`M̃₁` crosses `4·log 12`) in **[11285,11286]** using the `(q+1)`-version of
  the `b′` bound; the repo verifier asserts the `q`-version crossing in **[11286,11287]**.
  Both inequality directions verified true; junction strict-decrease verified separately;
  no mathematical impact.
- **F6 (razor-thin margin):** at `q = 7369`, `SUM(c=1) = 0.999614744616`,
  `SUM(c≥2) = 0.995274959944`, margin `1 − SUM = 3.85255384×10⁻⁴` — thin but strictly
  positive, verified with 80-digit rigorous `Fraction` brackets (stronger than the paper's
  60-digit `Decimal`). `θ₁₂(7369) = 0.849891765663 < 0.849892`; `β₁ = 0.149722978953`;
  `β₂(c=2) = 0.145383194281` (max at c=2); switch points: `H` crosses 10 in [18715,18716],
  `M̃₁` crosses `4·log12` in [11285,11286] ((q+1)-version); `q_crit = 226726090`;
  large-q `c≥2` bound `4.725033×10⁻⁶ < 4.73×10⁻⁶`. Per-`q` optimal Laurent rows vary
  (`m_opt = 10` for `q ≤ 5×10⁴` up to `m_opt = 28` at `q = 10¹²`) while the paper fixes
  `m = 10` — sharpening lever (target T8).
- **F8 (k=2 non-exhaustiveness):** the `k=2` exception set is infinite: families
  `n = 2·12^j`, `n = 42·12^j`, `n = (12^m+1)·12^j` (and generally `n = (12^a+12^c)·12^j`,
  which are scalings of `12^{a−c}+1`). Paper's 5 examples are representatives, not a
  classification. **Scan extension (§3.2): complete classification up to `n² ≤ 4·12⁴⁸`.**

---

## 2. Scan methodology (exact integer, stdlib only, zero floats)

`scan_composite_bases.py` (SHA-256 in §6), two complementary exact engines:

- **Part A (direct):** `s_b(n^k)` for all `n ≤ 10⁶`, `k ∈ {2..10}`, all 10 bases,
  exact early-exit digit sums; records all hits with `s ≤ 6`.
- **Part B (multiset enumeration, complete in range):** for each `(b, s)`, enumerates **all**
  multisets of `s` exponents from `{0..E}` (`E` per table below), computes `N = Σ b^{e_i}`,
  applies the true-digit-sum filter when `s ≥ b`, and tests perfect-power-ness exactly
  (integer Newton roots + power-residue pre-filters; maximal exponent `e` with `N = m^e`,
  then all divisors `k ≥ 2` of `e`). For `s < b` this is a **complete classification** of
  every solution with `n^k ≤ s·b^E`. Exponent caps `E`: `s=1,2: 64`; `s=3: 40` (`b=12: 48`);
  `s=4: 36` (`b=12: 48`); `s=5: 26` (`b=12: 32`); `s=6: 20` (`b=12: 26`; `b=6: 22` with
  carry filter). Total ~6.3M multisets, 49 s runtime.
- **Part C:** mod-(b−1)/mod-(b+1) obstruction matrix for `k ∈ {2..12}`, `s ∈ {1..6}`.
- **Part D:** exact `ord_p(12)` for all covering primes (F9).
- **Part E:** base-12 `k=2` primitive census + family classification (F8 extension).
- **Part F:** per-base splitting-invariant tables (`I_b(t)` map, §1.3).
- **Part H:** cross-validation — every sampled Part A hit reproduces under Part B's power
  test (262 tested, 0 mismatches). Internal checks: **17/17 PASS**.

---

## 3. Results map

### 3.1 Universal laws (verified exactly, `verify_spec_families.py` 87/87 PASS)

1. **Every base `b ≥ 5`, `k=2`, `s=4` has infinite families:** `n = 2·b^j`,
   `n = (b^m+1)·b^j`, and the 2-parameter family `n = (b^a + b^c)·b^j` (carry-free since
   `2 < b`; `(b^a+b^c)² = b^{2a} + 2b^{a+c} + b^{2c}`, digit sum 4).
2. **Any single solution generates an infinite family** `n → n·b^j` (digit shift), so
   "finite" can only mean finitely many **primitive classes** (`b ∤ n`).
3. **`s_b(n^k) = 1`** ⟺ `n^k = b^e`: trivial families `n = b^j` (plus `n = 6` for `b = 36 = 6²`).

### 3.2 Base-12 `k=2` primitive censuses (complete in range; Part E)

| `s` | completeness bound | primitive classes (`12 ∤ n`) | classification |
|---|---|---|---|
| 2 | `n² ≤ 2·12⁶⁴ ≈ 2.3×10⁶⁹` | **0** | proven impossible (mod 11: 2 ∉ squares) |
| 3 | `n² ≤ 3·12⁴⁸ ≈ 1.9×10⁵²` | 3: `{5, 6, 17}` | families `5·12^j`, `6·12^j`; 17 sporadic candidate |
| 4 | `n² ≤ 4·12⁴⁸ = 25278994861117082703687736875951573124797646120157184 ≈ 2.53×10⁵²` (n ≤ 158993694406781688266883072 ≈ 1.59×10²⁶) | **26: `{2, 42} ∪ {12^m+1 : 1≤m≤24}`** | **fully classified, 0 unclassified** (F8 extension) |
| 5 | `n² ≤ 5·12³² ≈ 1.71×10³⁵` | 37 | families `4·12^j`, `7·12^j`, `(6·12^m+1)·12^j`, `(12^m+6)·12^j` (32 classes) + residuals `{59, 161, 499, 521}` |
| 6 | `n² ≤ 6·12²⁶ ≈ 6.87×10²⁸` | **0** | proven impossible for k=2 (mod 11: 6 ∉ squares); **no perfect power at all** among sums of 6 powers of 12 in range |

The `s=4` census **proves** (up to `n ≤ 1.59×10²⁶`, exact bound `isqrt(4·12⁴⁸)`) that the primitive solution set of
`s_12(n²) = 4` is exactly `{2, 42} ∪ {12^m+1 : m ≥ 1}` — the paper's "sharp at k=2" examples
`{2, 13, 42, 145, 1729}` plus `20737, 248833` are all members; **conjecture: exact for all n** (target T5).

### 3.3 `k ≥ 3` contrast table — low digit sums DO occur outside base 12 (all families verified exactly)

| base | `s` | `k` | primitive family | witness |
|---|---|---|---|---|
| 6 | 3 | 3 | `n = 2·6^j` | `8 = 2 + 6` |
| 6 | 5 | 3 | `n = 20·6^j`, `n = 25·6^j` | `8000 = 2+6+6³+6⁵`; `15625 = 1+2·6²+2·6⁵` |
| 10 | 5 | 5 | `n = 2·10^j` | `32 = 2 + 3·10` |
| 12 | 5 | 3 | `n = 3·12^j` | `27 = 3 + 2·12` |
| 12 | 5 | 4 | `n = 2·12^j` | `16 = 4 + 12` |
| 12 | 5 | 6 | `n = 6·12^j` | `46656 = 3·12³ + 2·12⁴` |
| 14 | 6 | 5 | `n = 2·14^j` | `32 = 4 + 2·14` |
| 15 | 2 | 4 | `n = 2·15^j` | `16 = 1 + 15` |
| 15 | 4 | 4 | `n = 4·15^j` | `256 = 1 + 2·15 + 15²` |
| 15 | 4 | 5 | `n = 2·15^j` | `32 = 2 + 2·15` |
| 15 | 4 | 8 | `n = 2·15^j` | `256` again |
| 15 | 5 | 5 | `n = 3·15^j` | `243 = 3 + 15 + 15²` |
| 18 | 3 | 3 | `n = 7·18^j` | `343 = 1 + 18 + 18²` |
| 18 | 4 | 4 | `n = 6·18^j` | `1296 = 4·18²` |
| 20 | 5 | 4 | `n = 3·20^j` | `81 = 1 + 4·20` |
| 20 | 6 | 4 | `n = 10·20^j` | `10000 = 5·20² + 20³` |
| 24 | 3 | 3 | `n = 12·24^j` | `1728 = 3·24²` |
| 24 | **4** | **3** | **`n = 3·24^j`** | **`27 = 3 + 24`** |
| 24 | 4 | 4 | `n = 5·24^j` | `625 = 1 + 2·24 + 24²` |
| 24 | 4 | 9 | `n = 12·24^j` | `12⁹ = 3·24⁶ + 24⁷` |
| 30 | 3 | 5 | `n = 2·30^j` | `32 = 2 + 30` |
| 30 | 6 | 3 | `n = 4·30^j` | `64 = 4 + 2·30` |
| 30 | 6 | 6 | `n = 2·30^j` | `64` again |
| 36 | 6 | all odd `k` | `n = 6·36^j` | `6^k = 6·36^{(k−1)/2}` |

**Base 12 is exceptional, not typical:** `s_12(n^k) = 4` is impossible for all `k ≥ 3`
(paper, scan-confirmed zero to `4·12⁴⁸`), yet `s_24(n³) = 4`, `s_15(n⁴) = 4`,
`s_18(n⁴) = 4` all have infinite families — and `s_12(n^k) = 5` itself has families for
`k ∈ {3,4,6}`. The `I_b(t)` map (§1.3) is consistent with every entry: exclusions match
the invariant, and every existence entry rests on an explicit verified witness.

**Base-12 `k ≥ 3` zero-solution map (complete carry-free enumeration):**

| `s` | bound `n^k ≤` | `k` with solutions | `k` with zero found (≤12) | proven kills |
|---|---|---|---|---|
| 2 | `2·12⁶⁴ ≈ 2.3×10⁶⁹` | none | all `k ≥ 2` | `k=2` mod 11 |
| 3 | `3·12⁴⁸ ≈ 1.9×10⁵²` | none (`k≥3`) | all `k ≥ 3` | — |
| 4 | `4·12⁴⁸ ≈ 2.5×10⁵²` | none (`k≥3`) | all `k ≥ 3` | paper theorem (all `k≥3`) |
| 5 | `5·12³² ≈ 1.7×10³⁵` | `k ∈ {3,4,6}` | `k ∈ {7,8,9,11,12}` | `5\|k` mod 11 (all `s∈{2..6}`) |
| 6 | `6·12²⁶ ≈ 6.9×10²⁸` | none | all `k ≥ 2` | `k=2`, `5\|k` mod 11 |

### 3.4 Proven modular obstructions (necessary condition `n^k ≡ s (mod b−1)` fails)

Exact, machine-verified (`scan_output.txt` Part C; spot-checks in `verify_spec_families.py`).
Notation: «k : killed s» for `s ∈ {1..6}` (s=1 never killed except trivially).

| base | mod `b−1` | proven killings |
|---|---|---|
| 6 | 5 | even `k`: `k≡2 mod 4` kills {2,3}; `k≡0 mod 4` kills {2,3,4} |
| 10 | 9 | `3\|k` kills {2,3,4,5,6} (only s=1 survives); `k≡2 mod 4` kills {2,3,5,6}; `5\|k`, `k` odd coprime 3: kills {3,6} |
| 12 | 11 | `k=2` (and all even `k`): kills {2,6}; `5\|k`: kills {2,3,4,5,6} |
| 14 | 13 | `k=2`: kills {2,5,6}; `3\|k`: kills {2,3,4,6}; `6\|k`: kills {2..6} |
| 15 | 14 | `k=2`: kills {3,5,6}; `3\|k`: kills {2,3,4,5}; `6\|k`: kills {2..6} |
| 18 | 17 | `k≡2 mod 4`: kills {3,5,6}; `k=8`: kills {2..6}; `4\|k`, `k≠8`: kills {2,3,5,6} |
| 20 | 19 | `k=2`: kills {2,3}; `3\|k`: kills {2..6} |
| 24 | 23 | even `k`: kills {5}; `k=11`: kills {2..6} |
| 30 | 29 | `k=2`: kills {2,3}; `k ∈ {4,7,8,12}`: kills {2..6} |
| 36 | 35 | `k=2`: kills {2,3,5,6}; `3\|k`, `k` odd: kills {2,3,4,5}; `k ∈ {4,6,8,12}`: kills {2..6} |

### 3.5 Per-base `k=2` primitive census summary (complete in Part B range)

| base | s=2 | s=3 | s=4 | s=5 | s=6 |
|---|---|---|---|---|---|
| 6 | 0 (proven mod 5) | 0 (k=2) | 22: `{2,3,17,53} ∪ {6^m+1}` | 5: families `5·6^j`, `15·6^j` + {55,125,1835} | 34 (carry-coupled, s=b) |
| 10 | 0 (proven mod 9) | 0 (proven mod 9) | 19: `{2} ∪ {10^m+1}` | 0 (proven mod 9) | 0 (proven mod 9) |
| 12 | 0 (proven mod 11) | 3: {5,6,17} | 26: `{2,42} ∪ {12^m+1}` | 37 (see §3.2) | 0 (proven mod 11) |
| 14 | 0 (proven mod 13) | 1: {4} | 19: `{2} ∪ {14^m+1}` | 0 (proven mod 13) | 0 (proven mod 13) |
| 15 | 1: {4} | 0 (proven mod 14) | 20: `{2,26} ∪ {15^m+1}` | 0 (proven mod 14) | 0 (proven mod 14) |
| 18 | 1: {6} | 0 (proven mod 17) | 19: `{2} ∪ {18^m+1}` | 0 (proven mod 17) | 0 (proven mod 17) |
| 20 | 0 (proven mod 19) | 0 (proven mod 19) | 19: `{2} ∪ {20^m+1}` | 3: {9,10,29} | 2: {5,90} |
| 24 | 1: {5} | 1: {7} | 19: `{2} ∪ {24^m+1}` | 0 (proven mod 23) | 5: {11,12,34,35,127} |
| 30 | 0 (proven mod 29) | 0 (proven mod 29) | 19: `{2} ∪ {30^m+1}` | 2: {11,38501} | 1: {8} |
| 36 | 0 (proven mod 35) | 0 (proven mod 35) | 37: `{2,12} ∪ {36^m+1} ∪ {6·(36^m+1)}` | 0 (proven mod 35) | 0 (proven mod 35) |

Base-specific extra `s=4, k=2` families beyond the universal two: `b=6`: `3·6^j` (+sporadic
17, 53); `b=12`: `42·12^j`; `b=15`: `26·15^j`; `b=36`: `12·36^j` and `6·(36^m+1)·36^j`.

### 3.6 Carry-free vs carry-coupled regimes

- **Carry-free (`s < b`):** all scanned pairs except `(6,6)`. The multiset bijection is exact;
  solutions reduce to finite-support p-adic valuation equations (`§1.2–1.4`) — the regime
  where the paper's machinery (invariant + torus + Laurent/Bugeaud) applies verbatim.
- **Carry-coupled (`s ≥ b`):** only `(b,s) = (6,6)` in this scan. Observed: 23 of 376,740
  size-6 multisets undergo a radix carry at `s = b` (filter evidence that carries occur —
  not by itself evidence of Witt-polynomial coupling); 34 primitive `k=2` classes with
  rich sporadic structure (census in `scan_output.txt`), plus `k=4` (3 primitives) and `k=8`
  (1 primitive) families. **No valuation-splitting reduction is available here** — carries
  couple the digits; whether that coupling is genuinely Witt-polynomial (non-linear) is
  open (target T10).

---

## 4. Top falsifiable theorem targets (for the frontier prover)

- **T1 (base-12, s=6, all k):** prove `s_12(n^k) = 6` has **no solutions for any `k ≥ 2`**.
  Status: `k=2` and `5|k` proven mod 11; zero found for all other `k ≤ 12` with complete
  enumeration to `n^k ≤ 6·12²⁶ ≈ 6.87×10²⁸` (no perfect power at all among sums of six
  powers of 12 in range). Attack: small-`k` torus coverings on `(Z/MZ)⁵` + Laurent/Bugeaud
  ceiling for large prime `q` (carry-free since `6 < 12`; `4|12` gives `g=1`).
- **T2 (base-12, s=5):** prove (a) the primitive solution sets for `k ∈ {2,3,4,6}` are
  **exactly** the families found (§3.2/§3.3) — scan-complete to `5·12³² ≈ 1.7×10³⁵`;
  (b) **no solutions for all other `k`** (`k=5,10` proven mod 11; zero found for
  `k ∈ {7,8,9,11,12}` to the same bound). Note the `I_b(t)` map admits exactly
  `k ∈ {2,3,4,6}` adically — the theorem is that the generic branch is torus-refutable for
  all other `k`.
- **T3 (base-12, s=3, k≥3):** prove no solutions for `k ≥ 3` (zero found to
  `3·12⁴⁸ ≈ 1.9×10⁵²`; `k=2` has families `5·12^j`, `6·12^j` + sporadic 17).
- **T4 (base-12, s=2, k≥3):** prove no solutions for `k ≥ 3` (zero found to
  `2·12⁶⁴ ≈ 2.3×10⁶⁹`; `k=2` proven mod 11).
- **T5 (complete k=2 base-12 s=4 classification):** prove the primitive set of
  `s_12(n²) = 4` is exactly `{2, 42} ∪ {12^m+1 : m ≥ 1}` for **all** `n` (proven up to
  `n ≤ 1.59×10²⁶` (exact: `isqrt(4·12⁴⁸) = 158993694406781688266883072`) by exhaustive carry-free enumeration). Requires closing `q = 2`, which
  the paper's `q ≥ 7` machinery explicitly does not cover.
- **T6 (base-12 k=2 s=5 classification):** prove the 37 found primitive classes
  (families `4·12^j`, `7·12^j`, `6·12^m+1`, `12^m+6` + residuals `{59, 161, 499, 521}`)
  are complete.
- **T7 (cross-base s=4 characterization):** prove the exact theorem: for each composite
  base `b`, `s_b(n^k) = 4` with `k ≥ 3` has solutions **iff** some branch not adically
  excluded by the `I_b(t)` map (§1.3) is also not torus-refuted — concretely: none for
  `b=12` (paper); scan-witnessed families for `b=24` (`k=3,4,9`), `b=15` (`k=4,5,8`),
  `b=18` (`k=4`); and determine the complete `(b, k)` solution set for
  `b ∈ {6,10,14,20,30,36}` (scan: zero found for `s=4, k≥3` up to `4·b³⁶` — candidate
  total obstructions, several mod-(b−1)-proven for specific `k`). Note the invariant gives
  only one direction (exclusion); existence always requires an explicit witness.
- **T8 (F6 sharpening):** per-`q` optimal Laurent rows (`m_opt` 10 → 28) + improved
  prime-order filtering to widen the `3.85255384×10⁻⁴` margin and lower `K0(12)` below
  7367, certified in exact `Fraction` interval arithmetic.
- **T9 (F9/F2 closure):** patch paper Theorem 2 proof text (`ord_p(12) ∈ {3,6,9,18}` for
  P3, with `ord_157(12) = 3`) and unify the F2 switch-point convention
  ([11285,11286] `(q+1)`-version vs [11286,11287] `q`-version).
- **T10 (carry-coupled regime):** extend the enumeration to `s > b` (e.g. `b=6`,
  `s ∈ {7..12}`) and develop the carry-coupled obstruction theory for `s ≥ b` — establishing
  whether the digit coupling is genuinely Witt-polynomial — where the carry-free valuation
  reduction of §1.2–1.4 is unavailable.

---

## 5. Verification status

- `scan_composite_bases.py`: 17/17 internal checks PASS; Part H cross-validation
  262/262 sampled direct-scan hits reproduce under the multiset power test, 0 mismatches;
  every recorded solution re-checked by direct digit-sum computation (`ds_check=OK`).
- `verify_spec_families.py`: **87/87 PASS** — every parametric family in §3.1–§3.3 and every
  modular obstruction in §3.4 re-verified by independent exact computation, plus F9
  re-verification (F9a–F9c).
- All arithmetic exact `int`; zero floats; no bare asserts; deterministic output.

## 6. Files and SHA-256 receipts

| file | bytes | SHA-256 |
|---|---|---|
| `scan_composite_bases.py` | 18507 | `278cd68b1536795bbec03e2e900941fbac504503dc5cfd3259fc763af089e5a0` |
| `scan_output.txt` | 266422 | `1b3be4fc7a2444a0b4a25516080515db6684b115b7edc918e67d8a9bcf665c5f` |
| `verify_spec_families.py` | 7523 | `5d07ab6858320f8450fb72ab47d59b8cc1203471d96e885956a9b94f9648df02` |
| `verify_spec_families_output.txt` | 3936 | `f6a9f2631eb780ab9be7decfdd940c1e6fccc22342644227b72c6b5ebe37954e` |
| `COMPOSITE_BASE_SPEC.md` | (this file) | see board post receipt |

T0 audit inputs (read-only, in `refs/`): duodecimal proof text, T0 report/receipt,
89/89-PASS audit script, repo inventory.
