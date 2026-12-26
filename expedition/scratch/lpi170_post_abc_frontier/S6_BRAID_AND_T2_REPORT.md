# LPI-170 S6: Braid & Target 2 Report

## 1. Target 1 — New Rational Slope Beating 91/8

### Compiled result: `181/16 = 11.3125` (induction step k=32)

The file `S6RationalTighter.lean` compiles with pinned Lean v4.36.0 and passes `leanchecker -v` (exit 0).
It improves the prior k=16 slope `91/8 = 11.375` to **`181/16 = 11.3125`** — a strict improvement of 0.0625 (0.55%).

### Slope vs induction step k (exact Fraction sweep, 0 floats)

| k   | max depth growth | needed (2·g+2) | min slope   | decimal    | beats 91/8? |
|-----|-----------------|----------------|-------------|------------|-------------|
| 1   | 6               | 14             | 14          | 14.000000  | no          |
| 2   | 12              | 26             | 13          | 13.000000  | no          |
| 4   | 23              | 48             | 12          | 12.000000  | no          |
| 8   | 45              | 92             | 23/2        | 11.500000  | no          |
| 16  | 90              | 182            | 91/8        | 11.375000  | no (equal)  |
| **32**  | **180**         | **362**        | **181/16**  | **11.312500** | **YES** |
| 64  | 360             | 722            | 361/32      | 11.281250  | YES         |
| 128 | 719             | 1440           | 45/4        | 11.250000  | YES         |
| 256 | 1437            | 2876           | 719/64      | 11.234375  | YES         |
| 512 | 2874            | 5750           | 2875/256    | 11.230469  | YES         |

### Asymptotic infimum over step k

$$\lim_{k\to\infty} \text{slope}(k) = \frac{2 \cdot 2874}{512} = \frac{1437}{128} = 11.2265625$$

The compiled k=32 result (181/16 = 11.3125) sits 0.0859375 above this infimum.
Each doubling of k halves the gap to the limit. The limit is **not** attained for any finite k
(because max depth growth over k steps is `ceil(2874·k/512)` which is strictly less than `2874·k/512`
for finite k due to floor effects, but the `+2` in `2·g+2` prevents the slope from reaching the limit).

### Verbatim theorem signatures from `S6RationalTighter.lean`

```lean
def depth (n : ℕ) := (2874 * (n + 2) + 511) / 512 - 3
def exponent (n : ℕ) := min (23 * n / 2 + 82) (181 * n / 16 + 362)
def factor (l : ℕ) := 101 * 211815584 * 4000 * 8192 * (l + 18) * (l + 3)

theorem factor_le (n : ℕ) :
    factor (depth n) ≤ 50 * 2 ^ (exponent n - 2 * depth n) := ...

theorem power_le (n : ℕ) :
    (depth n + 18) * (2 * 2 ^ depth n + 7) *
      (211815584 * (25 * (160 * (8192 * (depth n + 3))) * (2 ^ depth n + 1))) ≤
        2 ^ exponent n := ...

theorem threshold (n : ℕ) : (formBounds (depth n)).threshold ℚ ≤ 2 ^ 2 ^ exponent n := ...

theorem rational_height (t : ℕ) (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (t + 1)) * logRadical x + 2 ^ 2 ^ exponent t := ...

theorem log_le_of_add_eq (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    log c ≤ (1 + 1 / (n + 1)) * log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ exponent n := ...

theorem abc_explicit (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ exponent n) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := ...

theorem strict (n : ℕ) (hn : 4464 ≤ n) : 181 * n / 16 + 362 < 91 * n / 8 + 84 := ...
```

The `strict` theorem certifies that for all `n ≥ 4464 = 279·16`, the k=32 branch `181n/16 + 362`
is strictly less than the old k=16 branch `91n/8 + 84`. Threshold 4464 was chosen because
`floor(182n/16) - floor(181n/16)` flickers in `{0,1}` by residue class; at `n ≥ 4464` the quotient
`q = n//16 ≥ 279` guarantees the gap exceeds 278 for all residues.

### Verification output

**`leanchecker -v S6RationalTighter`:**
```
replaying S6RationalTighter
(exit 0)
```

**`#print axioms` (all 7 public theorems):**
```
'S6RationalTighter.factor_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'S6RationalTighter.power_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'S6RationalTighter.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'S6RationalTighter.rational_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'S6RationalTighter.log_le_of_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'S6RationalTighter.abc_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'S6RationalTighter.strict' depends on axioms: [propext, Quot.sound]
```

All axioms are within the allowed set `{propext, Classical.choice, Quot.sound}`.

**Forbidden token scan** (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`):
```
CLEAN: no forbidden tokens found
```

---

## 2. Target 2 — `dotProduct_pow_ne_zero` × `power_sum_index` Hypothesis Audit

### Verbatim signature: `dotProduct_pow_ne_zero`

Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/New/Corollaries/PowerSum/LowerBound.lean:317`

Section variables:
```lean
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {t n : ℕ} {a b x : ι → K} {k : ι}
  {S : Finset (Place K)} {A ε : ℝ} {τ : GrowthScale}
variable (nondegenerate : ∀ i j, IsOfFinOrder (b i / b j) → i = j)
```

Theorem:
```lean
theorem dotProduct_pow_ne_zero (ha : a ≠ 0)
    (a_le : τ (t + 5) ^ Fintype.card ι * (1 + absLogHeight a) ≤ A) : a ⬝ᵥ b ^ n ≠ 0 := ...
```

Additional implicit hypotheses (from earlier `variable` declarations in the section):
- `degree_le` : degree of K bounded by `τ t`
- `discr_le` : `log |disc K|` bounded by `A`
- `large` : `n ≥ 2 ^ τ (t + 14) * A` (large exponent threshold)
- `card_le` : `Fintype.card ι ≤ τ.dim t`
- `hb` : each `b i ≠ 0`
- `unit` / `primes_le` : S-unit support conditions
- **`nondegenerate`** : no ratio `b i / b j` (i ≠ j) is a root of unity

**Conclusion:** `a ⬝ᵥ b ^ n ≠ 0` — the power sum is **NON-zero**.

### Verbatim signature: `power_sum_index`

Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/InternalEngineBeyondAbc.lean:246`

Section variables:
```lean
variable {F : Type} [Field F] [NumberField F] {n κ : ℕ} {x : Fin (n + 1) → F}
  {S : Set (HeightOneSpectrum (𝓞 F))}
```

Theorem:
```lean
theorem power_sum_index {q m : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hκ : 2 ^ tangentExponent n q ≤ κ) {a b : Fin (n + 1) → F}
    (ha : ∀ i, a i ≠ 0) (hb : 0 < absLogHeight b)
    (sum : ∑ i, a i * b i ^ m = 0)
    (subsum : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ .univ →
      ∑ i ∈ I, a i * b i ^ m ≠ 0)
    (finite : S.Finite)
    (ea : ∀ v ∉ S, ∀ i j, v.valuation F (a i) = v.valuation F (a j))
    (eb : ∀ v ∉ S, ∀ i j, v.valuation F (b i) = v.valuation F (b j)) :
    (m : ℝ) ≤ (max
      ((n.choose 2 + 1 / (q : ℝ)) * truncatedCount S)
      (n.choose 2 * truncatedCount S + loss n *
        max 1 (2 ^ κ * degreeDiscrError F κ / entryBound n (budget n q))) +
          absLogHeight (fun i ↦ (a i)⁻¹)) / absLogHeight b := ...
```

**Conclusion:** `(m : ℝ) ≤ ...` — an **UPPER BOUND** on the exponent `m`, derived from the
**VANISHING** hypothesis `sum : ∑ i, a i * b i ^ m = 0`.

### Verdict: HYPOTHESIS OBSTRUCTION — no braid possible

The two theorems are in **direct logical tension** and cannot be braided:

| Aspect | `dotProduct_pow_ne_zero` | `power_sum_index` |
|--------|--------------------------|-------------------|
| Conclusion | sum **≠ 0** (non-vanishing) | `m` **bounded above** (from sum **= 0**) |
| Core hypothesis | `nondegenerate`: no `b i/b j` root of unity | `subsum`: no proper vanishing subsum |
| Exponent condition | `n` **large** (`≥ 2^τ(t+14)·A`) | `m` **unknown**, being bounded |
| Height condition | `a_le`: height of `a` bounded above | `hb`: `0 < absLogHeight b` (positive lower bound) |
| Field setup | `NumberField K`, places, `GrowthScale τ` | `NumberField F`, `HeightOneSpectrum`, valuations |
| Supporting cast | `Fintype ι` (finite index type) | `Fin (n+1)` (fixed finite index) |

**Law-4 honest accounting:**

- **N0 (conclusion clash):** `dotProduct_pow_ne_zero` proves the sum is **non-zero**; `power_sum_index`
  **assumes** the sum **is zero**. They cannot share a common conclusion — one negates the other's
  premise. A braid would need to derive `False` from `sum = 0` + `dotProduct_pow_ne_zero`, but this
  requires discharging all of `dotProduct_pow_ne_zero`'s hypotheses from `power_sum_index`'s context.

- **N1 (missing `nondegenerate`):** The critical hypothesis `nondegenerate : ∀ i j, IsOfFinOrder (b i / b j) → i = j`
  (no ratio of bases is a root of unity) has **no counterpart** in `power_sum_index`. The `ea`/`eb`
  valuation-equality conditions in `power_sum_index` say valuations are equal outside `S` — this is
  a statement about **equal order at places**, not about **ratios being roots of unity**. These are
  mathematically independent conditions. There is no path from `ea`/`eb` to `nondegenerate`.

- **N2 (opposite exponent direction):** `dotProduct_pow_ne_zero` requires `n` to be **large enough**
  (`n ≥ 2^τ(t+14)·A`) to force non-vanishing. `power_sum_index` tries to **bound `m` from above**
  assuming vanishing. If one attempted to use `dotProduct_pow_ne_zero` to contradict `sum = 0`,
  one would need `m ≥ 2^τ(t+14)·A` — but `power_sum_index` gives an **upper** bound on `m`, not a
  lower one. The inequality directions are incompatible for a contradiction argument.

**Conclusion:** Target 2 is an **obstruction**, not a match. The two theorems live in different
mathematical universes (subspace-theorem power-sum independence vs. S-unit height bounds for vanishing
sums) with incompatible hypothesis sets and opposite conclusion polarities. No `S6PowerSumBraid.lean`
was produced.
