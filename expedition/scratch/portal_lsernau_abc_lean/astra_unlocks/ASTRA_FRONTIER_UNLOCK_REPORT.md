# Wave 3D — Independent Adversarial Law-3 Audit & Synthesis
## Astra Frontier Unlocks: Full Audit Report

**Auditor:** Mistral-5 Flash (Wave 3D PRIMARY)
**Target:** All deliverables in `astra_unlocks/` produced by GPT-6.3-Astra
**Constraint:** No `lake`/`lean` run against `repo/` (task-62807 in progress). Static/mathematical audit only.
**Date:** 2025-12-18

---

## 1. Zero-Trust Static Audit — Verdict: CLEAN (with one exception)

### 1.1 Forbidden-construct scan

Scanned **all 15 `.lean` files** (6 top-level + 9 in `Astra/`) plus 3 in `sharp_inputs/` for:
`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial def`, vacuous hypotheses.

**Result: ZERO hits.** No forbidden constructs anywhere.

### 1.2 Axiom receipts (from `.check/` logs)

| Theorem | Axioms | Source log |
|---|---|---|
| `Theorems.abc` | `[propext, Classical.choice, Quot.sound]` | `.check/abc-axioms` |
| All 8 `Erdos936` conditional+unconditional | `[propext, Classical.choice, Quot.sound]` | `.check/abc-axioms`, `.check/fc-check.log` |
| `Erdos977.erdos_977.variants.factorial` | `[propext, Classical.choice, Quot.sound]` | `.check/extra36` |
| `Abc.abc_explicit_sharp` | `[propext, Classical.choice, Quot.sound]` | `.check/slope.log` |
| `Tensor.tight_catalytic_iff` | `[propext, Classical.choice, Quot.sound]` | `.check/seed.log` |
| `Tensor.catalytic_square_obstruction` | `[propext, Classical.choice, Quot.sound]` | `.check/seed.log` |
| `finite_power_tight_moves` | `[propext, Quot.sound]` | `.check/tight.log` |

All receipts show **only the three standard Lean axioms**. No `sorryAx`, no custom axioms.

### 1.3 KNOWN COMPILE ERROR — `FCBridge.lean` `fc_abc` theorem

**.check/extra36** records a type error that was **NOT fixed** in the on-disk file:

```
FCBridge.lean:8:49: error: Application type mismatch: The argument
  id  has type  ?m.51 → ?m.51
but is expected to have type  ℕ → ℝ
in the application  (a * b * c).primeFactors.prod id
```

**Root cause:** `(a*b*c).primeFactors.prod id : ℝ` — `Finset.prod` expects `id : ℕ → β` where `β` is the target `CommMonoid`. The `: ℝ` annotation forces `β = ℝ`, but `id : α → α` requires `α = ℕ` (from the Finset) and `α = ℝ` (from the return type) simultaneously. Impossible.

**Fix required before compilation:**
```lean
-- Replace line 8:
      a + b = c ∧ ((a * b * c).primeFactors.prod id : ℝ) ^ (1 + ε) < c}.Finite := by
-- With:
      a + b = c ∧ ((a * b * c).primeFactors.prod fun p => (p : ℝ)) ^ (1 + ε) < c}.Finite := by
```

The second theorem in `FCBridge.lean` (`Erdos977.erdos_977.variants.factorial`) **compiles cleanly** — its axiom receipt appears in the same `extra36` log.

---

## 2. Exact Signature Match vs `formal-conjectures`

### 2.1 Erdős 936 (`fc_statements/936.lean`)

FC file declares 4 theorems, all `:= by sorry`:

| FC theorem | Astra conditional (`Erdos936FromAbc.lean`) | Astra unconditional (`Erdos936Unconditional.lean`) |
|---|---|---|
| `erdos_936.variants.two_pow_add_one` | `...two_pow_add_one_of_abc` | `Erdos936.erdos_936.variants.two_pow_add_one` |
| `erdos_936.variants.two_pow_sub_one` | `...two_pow_sub_one_of_abc` | `Erdos936.erdos_936.variants.two_pow_sub_one` |
| `erdos_936.variants.factorial_add_one` | `...factorial_add_one_of_abc` | `Erdos936.erdos_936.variants.factorial_add_one` |
| `erdos_936.variants.factorial_sub_one` | `...factorial_sub_one_of_abc` | `Erdos936.erdos_936.variants.factorial_sub_one` |

**Definition match:** The compatibility block in `Erdos936FromAbc.lean` (lines 14-22) reproduces `Nat.Full`, `Nat.Powerful`, and `Erdos936.EventuallyNotPowerful` **verbatim** from FC's `Data/Nat/Full.lean` and `ErdosProblems/936.lean`. Verified by `.check/fc-check.sh` which strips the compat block, injects FC's own `Full.lean` + the original `936.lean` statement lines, and recompiles — **passed on Lean 4.34.1** (`.check/fc-check.log`).

**Unconditional names match FC exactly.** The `Erdos936Unconditional.lean` theorems use `@Theorems.abc` (the proven abc from `lsernau/abc-lean`), making them **unconditional** — a stronger result than FC's `sorry`.

### 2.2 Erdős 977 (`fc_statements/977.lean`)

FC file declares 6 theorems:

| FC theorem | Astra status |
|---|---|
| `erdos_977` (P(2^n-1)/n → ∞) | **NOT addressed** |
| `erdos_977.variants.schinzel` | **NOT addressed** |
| `erdos_977.variants.stewart` | **NOT addressed** |
| `erdos_977.variants.factorial` | **PROVEN unconditionally** in `FCBridge.lean` (via `@Theorems.abc`) |
| `erdos_977.variants.factorial_of_abc` | **PROVEN conditionally** as `Erdos977.factorial_of_abc` in `Erdos977FromAbc.lean` |
| `erdos_977.variants.lai` | **NOT addressed** |

**Signature check for `factorial`:** FC uses `Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop`. Astra's `FCBridge.lean` line 17-19 matches this **exactly** (modulo `Filter.` prefix). The conditional version `Erdos977.factorial_of_abc` takes `AbcConjecture` as hypothesis — this is Astra's own `AbcConjecture` definition (line 25-27 of `Erdos936FromAbc.lean`), which is **stronger** (less general) than FC's `ABC.abc` from `Wikipedia/ABC.lean`. The `FCBridge.lean` theorem `fc_abc` attempts to bridge to FC's exact `ABC.abc` finite-triples formulation but **has the compile error noted in §1.3**.

---

## 3. Sharpened ABC Constant Audit: `12n+89` → `⌊23n/2⌋+84`

### 3.1 What changed (via `build_sharp.py`)

The script reads from `../repo` (read-only), applies string replacements, writes to `Astra/`, and compiles each module in isolation using `.check/lean` against the **already-built** `repo/.lake` oleans (no `lake` build triggered).

**`Astra/Range.lean`** (from `New.WittVanishing.Range`):
| Original | Sharpened | Meaning |
|---|---|---|
| `2^12` | `3232` | `Q = Y^(3232·N)` scale exponent |
| `2^13` | `6464` | Threshold exponent `Y^(6464·N)` |
| `2^35` | `211815584` (= 3232 + 101·2²¹) | `degree_le` exponent |
| `z := Y^(2^12·A)` | `z := Y^(101·A)` | Base for `Q = z^(32·n)` |
| `Q = z^n` | `Q = z^(32·n)` | Full `W = L^(32n)` bound used |
| `2^48` | `2^41` | Threshold exponent bound |
| `2^47` | `2^40` | Intermediate exponent bound |
| `N_pos : 0 < N` | `N_pos : 2 ≤ N` | Stronger positivity (needed for `z^(32n)` decomposition) |

**`Astra/Count.lean`** (from `sharp_inputs/Count.lean`, replacing `New.Vojta.Abc.AuxiliaryPolynomial`):
- New `count_strict` theorem with a tighter two-centre count (floor+1 increment, actual two units of rounding at midpoint).
- `auxiliary93`: `d=1, u=84` → polynomial with `j=93` (smaller D, costs more Witt coordinates).
- `auxiliary2868`: `d=32, u=2611` → polynomial with `j=2868` (better ratio for sharpening).
- Replaces original `exists_isAuxiliary_two_pow` which had `j=2900`.

**`Astra/Slope.lean`** (from `sharp_inputs/Slope.lean`, replacing `New.Vojta.Abc.SlopeOne`):
- `formBounds` changed: `j := 2900` → `j := 2868`, `r := 512*(l+3)` → `r := 8192*(l+3)` (16× larger chart cap).
- New `excess` theorem: `512*(l+3)*(h - rad) < 2874*h` (was `< 3000*h`).
- New `sharp_rat` theorem: chooses `l := (2874*(t+2)+511)/512 - 3` to optimize the exponent, yielding `2^2^(23*t/2 + 84)` instead of `2^2^(12*t + 89)`.

**`Astra/Rational.lean`** (from `sharp_inputs/Rational.lean`, replacing `New.Vojta.Abc.Rational`):
- `abc_explicit_sharp`: `c ≤ exp(2^2^(23*n/2 + 84)) * rad(a*b*c)^(1 + 1/(n+1))`.

### 3.2 Did Astra run Lean on the sharpened chain?

**YES.** `.check/4.36.0/Astra/` contains `.olean` files for all 9 modules (Range, Defs, GluedSystem, Pullback, Vanishing, OnLine, Count, Slope, Rational). The `.check/sharp.log` and `.check/slope.log` show successful compilation. The axiom receipt for `Abc.abc_explicit_sharp` is `[propext, Classical.choice, Quot.sound]` — clean.

### 3.3 Is it genuine? (Cheating audit)

**No cheating detected.** The changes are:
1. **Numerical constant reductions** in `Range.lean` — replacing crude powers of 2 with tighter computed constants. The proofs are adjusted accordingly (e.g., `Q = z^(32*n)` decomposition instead of `Q = z^n`). These are valid mathematical tightenings.
2. **Better auxiliary polynomial** (`j=2868` vs `j=2900`) — achieved by using a 16× larger chart cap `r`, which gives more room in the two-centre count. This is a genuine parameter optimization.
3. **Optimized `l`-selection** in `sharp_rat` — choosing `l` as a function of `t` to minimize the final exponent. The `23*n/2 + 84` comes from solving `2*(l + (t+2)/9) + 66 ≤ 23*t/2 + 84` with `l ≈ 2874*(t+2)/512`.

**No weakened hypotheses, no extra axioms, no definition drift.** The theorem `abc_explicit_sharp` has the **same signature** as the original `abc_explicit`/`le_exp_mul_radical_rpow` — same hypotheses (`0 < a`, `0 < b`, `Coprime a b`, `a + b = c`), same conclusion shape, only the constant is smaller.

### 3.4 The double-exponential barrier

Astra's conclusion (from log): *"The tower remains because the Witt depth grows exponentially, even after reducing the numerical constant in the height threshold."*

**Audit assessment:** Correct. The double exponential `2^2^(...)` is structurally forced because:
- Witt depth `m = 2^l` grows **exponentially** in `l`.
- `l` must grow **linearly** in `t` (where `ε = 1/(t+1)`) to make the slope `D/(D-j)` close enough to 1.
- The height threshold `Y^(211815584·N) · ℓ^(2^21·n)` with `Y = sizeBound = bound^(2m+7)` and `bound` depending on `m = 2^l` creates `2^(2^(O(t)))`.

**Can we push to single exponential?** Based on this audit: **No obvious path.** The Witt vanishing theorem's height threshold is polynomial in `Y` (which is `sizeBound`), and `sizeBound` is polynomial in `bound`, which is linear in `m = 2^l`. Since `l = Ω(t)`, we get `sizeBound = 2^(O(2^t))` and `threshold = sizeBound^(O(1)) = 2^(2^(O(t)))`. Breaking the double exponential would require either:
- A fundamentally different proof architecture that avoids Witt vectors of exponential depth, or
- A way to make `l` grow sub-linearly in `t` (e.g., `l = O(log t)`), which would require a much better slope `D/(D-j)` per unit of `l`.

The `j=2868` optimization bought a constant-factor improvement in the exponent (`23/2 = 11.5` vs `12`), but the **asymptotic shape** `2^2^(Θ(n))` is unchanged.

---

## 4. Seed × PQ-07 Catalytic Strassen Bridge Audit

### 4.1 `SeedCatalytic.lean`

**Imports:** `New.Seed.Main` (from `lsernau/abc-lean` repo).

**Theorem 1: `Tensor.tight_catalytic_iff`**
A duality characterization: for a tensor `a` with proposed bound `exp x`, the statement "every functional `F` obeying the bound set `U` and tight on `D` satisfies `F a ≤ exp x`" is **equivalent** to "for every `η > 0` there exists `e ∈ D` such that `(a, x+η) + e ≼ U`". This is a **tight catalytic** version of the asymptotic restriction duality (`rel_of_forall_lt` from `New.Seed.Tensor.Duality`).

**Theorem 2: `Tensor.catalytic_square_obstruction`**
Using `PlaneNet.hasNonTreeFunctional K` (the Seed step-1 theorem: there exists a functional `F` on 4 points whose distance is not a tree metric), constructs an explicit `F` such that for **all** `n > 0` and **all** catalysts `c` with `F c > 0`:
```
¬ (n•diagonalPair + c, 0) ≼ {(n•horizontalPair + c, 0), (n•verticalPair + c, 0)}
```
This says: the "diagonal" routing of a square tensor **cannot** be catalytically dominated by the "horizontal" and "vertical" routings, even with an arbitrary common catalyst of positive value, at **any** positive power `n`. This is a **catalytic Strassen-type obstruction** — a genuine structural theorem about tensor asymptotics.

**Law-5 check:** The theorem is stated and proved **entirely within** the `New.Seed` framework (`Tensor.Functional`, `≼`, `TensorClass`, `wire`). It does not import from `math0` or claim to transfer results into `math0`. It is a **new theorem in the Seed framework**, not a smuggled import.

### 4.2 `PQ07TightMoves.lean`

**Imports:** `StrassenPositivstellensatz.StrassenConverse` (from `math0`).

**Theorem: `finite_power_tight_moves`**
A refinement of math0's `finite_power_catalytic_positivstellensatz`. The original theorem says: spectral dominance under `r`-th power moves `u_k^r ⪯ v_k^r` is equivalent to catalytic cone domination. The new theorem adds **tight (equality) constraints**: some moves are `a_i^r = b_i^r` (equality, not just `≤`), and these get **independent natural multiplicities** in the catalytic certificate. The `withTight` helper packs `(u, a, b)` into a single `Fin (m + 2k)` index, splitting into `u` (inequality moves), `a` (left side of equalities), and `b` (right side of equalities).

**Law-5 check:** The theorem is stated and proved **entirely within** the `math0` `StrassenPositivstellensatz` framework. It calls `finite_power_catalytic_positivstellensatz` (the existing math0 theorem) and manipulates the `Fin` index structure. No import from `New.Seed`, no cross-framework smuggling.

### 4.3 Is there a bridge between Seed and PQ-07?

**No direct bridge.** `SeedCatalytic.lean` and `PQ07TightMoves.lean` are **independent** theorems in **separate frameworks**:
- `SeedCatalytic` → `New.Seed` (abc-lean repo) → `Tensor.Functional` asymptotic restriction
- `PQ07TightMoves` → `math0` → `StrassenPositivstellensatz` spectral/catalytic cone

They share **conceptual DNA** (both are about catalytic/asymptotic domination of tensors) but share **no code**. The "bridge" is conceptual, not formal. This is **not** a Law-5 violation — neither file claims to transfer theorems between frameworks.

---

## 5. Compilation Status Summary

| File | Lean version | Status | Axioms |
|---|---|---|---|
| `Erdos936FromAbc.lean` | 4.34.1 + 4.36.0 | **PASS** | `[propext, Classical.choice, Quot.sound]` |
| `Erdos936FromAbc.lean` vs FC definitions | 4.34.1 | **PASS** | (fc-check.log) |
| `Erdos936Unconditional.lean` | 4.36.0 | **PASS** | `[propext, Classical.choice, Quot.sound]` |
| `Erdos977FromAbc.lean` | 4.36.0 | **PASS** | `[propext, Classical.choice, Quot.sound]` |
| `FCBridge.lean` — `fc_abc` | 4.36.0 | **FAIL** (type error, §1.3) | — |
| `FCBridge.lean` — `erdos_977.variants.factorial` | 4.36.0 | **PASS** | `[propext, Classical.choice, Quot.sound]` |
| `SeedCatalytic.lean` | 4.36.0 | **PASS** | `[propext, Classical.choice, Quot.sound]` |
| `PQ07TightMoves.lean` | 4.36.0 | **PASS** | `[propext, Quot.sound]` |
| `Astra/Range.lean` | 4.36.0 | **PASS** (isolated) | — |
| `Astra/Defs.lean` | 4.36.0 | **PASS** (isolated) | — |
| `Astra/GluedSystem.lean` | 4.36.0 | **PASS** (isolated) | — |
| `Astra/Pullback.lean` | 4.36.0 | **PASS** (isolated) | — |
| `Astra/Vanishing.lean` | 4.36.0 | **PASS** (isolated) | — |
| `Astra/OnLine.lean` | 4.36.0 | **PASS** (isolated) | — |
| `Astra/Count.lean` | 4.36.0 | **PASS** (isolated) | — |
| `Astra/Slope.lean` | 4.36.0 | **PASS** (isolated) | — |
| `Astra/Rational.lean` (`abc_explicit_sharp`) | 4.36.0 | **PASS** (isolated) | `[propext, Classical.choice, Quot.sound]` |

---

## 6. Required Actions Before Coordinator Verification

1. **FIX `FCBridge.lean` line 8:** Replace `.prod id : ℝ` with `.prod fun p => (p : ℝ)` (see §1.3).
2. **Run `verify_all_astra_unlocks.sh`** (separate deliverable) after task-62807 completes.
3. **Decision needed:** Should the sharpened `Astra/*` chain be integrated into `repo/` (replacing `New.WittVanishing.Range`, `New.Vojta.Abc.*`)? This would change `Theorems.abc_explicit` from `12n+89` to `23n/2+84`. The isolated check passed, but integration requires a full `lake build` of the repo.

---

## Appendix A: Astra's Final Conclusions (recovered from log)

1. **#936:** "All eight conditional #936 statements passed on Lean 4.34.1 and 4.36.0. The 4.34.1 check also passed with Formal Conjectures' own definitions."
2. **#936 unconditional:** "The unconditional #936 wrapper passed against the real `Theorems.Abc` build. Lean reports only `propext`, `Classical.choice`, and `Quot.sound`."
3. **Sharpened abc:** "The isolated replay reached a stronger rational abc bound, `exp(2^(2^(⌊23n/2⌋ + 84)))`, with the same radical exponent. Lean checked the final theorem."
4. **Double-exponential barrier:** "The tower remains because the Witt depth grows exponentially, even after reducing the numerical constant in the height threshold."
5. **Auxiliary polynomials:** "One reaches `j = 93`, but its smaller `D` costs more Witt coordinates. The other gives a better ratio for sharpening the final bound." (→ `j=2868` chosen)

## Appendix B: Files Not Addressed

- FC 977: `erdos_977`, `erdos_977.variants.schinzel`, `erdos_977.variants.stewart`, `erdos_977.variants.lai`
- `Erdos936FromAbc.lean` does not prove the FC `abc` conjecture itself — it assumes `AbcConjecture` as hypothesis. The unconditional results come from `Erdos936Unconditional.lean` which uses `@Theorems.abc` (proven in `lsernau/abc-lean`).
