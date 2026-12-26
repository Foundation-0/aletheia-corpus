# SOP-27 Recursive Why-Peel (L0→L5) + U-1..U-5 Neighbor Excavation & Downstream Tower-Tightening Audit
## Wave 4A-1 — LPI-144 ABC Unlocks (3 verified breakthroughs)

**Worker:** Mistral-5 Flash, Wave 4A-1 (FAST/FOCUSED)
**Constraint honoured:** no Lean proofs written, no `lake`/`lean` invoked; read-only `rg` on `repo/src/New/` + `repo/src/Theorems/`.
**Inputs:** `ASTRA_FRONTIER_UNLOCK_REPORT.md` (Wave 3D audit), `ENGINE_DISSECTION_AND_SOP27.md` (Wave 2B).
**Laws honoured:** Law 2 (verbatim citations), Law 3 (statement/definition interface), Law 4 (no vocabulary smuggling — every "why" stops at concrete bedrock), Law 5 (Stage A→B bare-form identification only, no cross-framework import claims), SOP-27 (recursive peel to bedrock, zero metaphysics).

---

## PART 1 — DOWNSTREAM TOWER-TIGHTENING CASCADE (U-1 / U-3)

### 1.1 The four audited operators and their verbatim callers

**(a) `Abc.le_exp_mul_radical_rpow`** — `repo/src/New/Vojta/Abc/Rational.lean:53-55`:
```lean
theorem le_exp_mul_radical_rpow (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ)
```
Verbatim callers (exhaustive `rg` over `repo/src/`):

| Caller | file:line | How it uses it |
|---|---|---|
| `Theorems.abc` | `repo/src/Theorems/Abc.lean:24` | `.trans` after choosing `K := Real.exp (2 ^ 2 ^ (12 * n + 89))` — **hardcoded at Abc.lean:23** |
| `Theorems.abc_explicit` | `repo/src/Theorems/Abc.lean:34` | direct wrapper; statement itself hardcodes `12*n+89` (Abc.lean:33) |
| `Theorems.abc_finite` | `repo/src/Theorems/Abc.lean:42` | via `abc (half_pos hε)` |
| `Theorems.abc_int` | `repo/src/Theorems/Abc.lean:70` | via `abc hε` |
| `fermatLastTheoremFor_of_lt` | `repo/src/Theorems/Bridge/FermatEquation.lean:21` | `@abc_explicit 0`, then **`rw [show 12 * 0 + 89 = 89 by norm_num]` at line 22 — hardcoded** |
| `abc_int` consumer | `repo/src/Theorems/Bridge/SmallRadical.lean:23` | `obtain ⟨K₀, abc⟩ := abc_int hε` |

**(b) `InVanishingRange`** — `repo/src/New/WittVanishing/Range.lean:101` (structure), `:303`, `:327` (constructors). Direct downstream constructors/consumers:
- `repo/src/New/Corollaries/Subspace/BoxInequality.lean:87` — builds `InVanishingRange (.top F) (widthBound N f) 2 (par.lastCoord + 1) par.chartSize Λ (8 * J)` for the Roth/Schmidt subspace theorem.
- `repo/src/New/WittVanishing/Main.lean:166,229` — `Atlas.exists_vanishingChain` takes `range : InVanishingRange ...` as hypothesis.
- Consumers of `WittVanishing.Main` directly (bypassing abc entirely): `repo/src/New/Corollaries/Mordell/VanishingChain.lean:2`, `repo/src/New/Corollaries/Mordell/Height.lean:6`, `repo/src/New/Corollaries/Subspace/IntegralSlopes.lean:1`, `repo/src/New/Corollaries/Subspace/BoxInequality.lean:6`.

**(c) `auxiliary` (Count.lean / AuxiliaryPolynomial)** — the abc-chain instance is `repo/src/New/Vojta/Abc/AuxiliaryPolynomial.lean:83-107` (`exists_isAuxiliary_two_pow`, `hD : D = 512*(l+3)`, `hM : M = D + 2900`). Eaten by `repo/src/New/Vojta/Abc/SlopeOne.lean` (`exists_imitatesDifferential`, line 75-130) and `repo/src/New/Vojta/Abc/WittVanishingOnLine.lean:647-693` (`mul_absLogHeight₁_lt_mul_logRadical_add`). A **separate, independent** auxiliary-polynomial machine exists at `repo/src/New/Corollaries/Subspace/AuxiliaryPolynomial.lean` (Roth/Schmidt branch — NOT the abc one; Astra's `Count.lean` sharpening touches only the abc chain).

**(d) `Slope.lean`** — two distinct theorems, two distinct branches:
- `Abc.abc_inequality_slope_one` — `repo/src/New/Vojta/Abc/SlopeOne.lean:174-206`, conclusion contains `2 ^ 2 ^ (12 * t + 89) * (1 + log (finrank ℚ F)) ^ 2 ^ (6 * t + 31)` (verbatim at line 178). Callers: `repo/src/New/Vojta/Abc/Rational.lean:23` and `repo/src/Theorems/AbcNumberField.lean:88`.
- `Abc.abc_inequality_slope_two` — `repo/src/New/Vojta/Abc/SlopeTwo.lean:286`. Callers: `repo/src/Theorems/AbcNumberField.lean:99` and `repo/src/New/Corollaries/Serre/Explicit.lean:35` (`abcBound`, slope `3 = 2 + 1/(0+1)`, constant `A = 2^2^a`, `a ≥ 109`).

### 1.2 Cascade verdict per named downstream theorem

| Theorem | Branch taken (verbatim evidence) | Auto-tightened by `12n+89 → ⌊23n/2⌋+84`? | Improved exponent |
|---|---|---|---|
| `Theorems.abc` / `abc_explicit` / `abc_finite` / `abc_int` | direct caller, `Abc.lean:24,34` | **Yes, after integration** — but `Abc.lean:23` and `:33` hardcode `12*n+89` and must be edited | `K = exp(2^2^(⌊23n/2⌋+84))` |
| **Fermat (large exponents)** `fermatLastTheoremFor_of_lt` | `@abc_explicit 0`, `FermatEquation.lean:21-22` | **NO — not automatic.** Line 22 rewrites `12*0+89 = 89`; against the sharpened theorem this rewrite fails to compile. Manual edit required | threshold `n > 2^2^89 + 6` (`Fermat.lean:25`, `FermatEquation.lean:19`) → **`n > 2^2^84 + 6`** (since ⌊23·0/2⌋+84 = 84). Reduction factor `2^(31·2^84)` |
| **Fermat–Catalan** (`generalized_fermat`) | via `abc` ε-form (`Theorems/Bridge-GeneralizedFermat` → `abc`) | Statement is existential-`K`; **no explicit constant in statement** | statement unchanged; internal `K` tightens |
| `abc_numberField` | `AbcNumberField.lean:88` calls `abc_inequality_slope_one` **directly** | **Yes** via SlopeOne sharpening (Astra `Slope.lean` `sharp_rat`) | `2^2^(12t+89)` → `2^2^(⌊23t/2⌋+84)`; the `(1+log d)^2^(6t+31)` factor unchanged |
| **Szpiro** | `repo/src/New/Corollaries/Szpiro.lean:3` imports `New.Vojta.Abc.Rational`; uses helpers `Abc.absLogHeight₁_le_relative` (line 35) / `absLogHeight₁_le_logRadical_rat` (`Rational.lean:20-21`, itself hardcodes `2^2^(12*n+89)`) | **Partially.** Slope `6(1+ε)/(1-5ε)` unchanged; the additive constant `C(d,m)` tightens only where it flows from `absLogHeight₁_le_logRadical_rat` | helper constant `2^2^(12n+89)` → `2^2^(⌊23n/2⌋+84)` |
| **Serre explicit** `abcBound` | `Serre/Explicit.lean:35` calls `abc_inequality_slope_two 0` | **NO — different branch (slope two).** Astra's sharpening touched only the slope-one → Rational chain | unchanged (`A = 2^2^109`) |
| **Pillai** (`Theorems/PerfectPowers.lean`) | `Bridge/CubeSubSquare.lean:28,64` → `Bridge/SmallRadical.lean:23` → `abc_int` → `abc` | Yes (ε-form) | statement unchanged (existential K) |
| **PrimeFactors** (non-Wieferich infinitude, Erdős–Woods, `n!+1=m²`) | `Bridge/SmallRadical.lean:23` → `abc_int` | Yes (ε-form) | statements unchanged |
| **Mordell** (`Theorems/Mordell.lean`) | `New/Corollaries/Mordell/VanishingChain.lean:2` + `Height.lean:6` import `New.WittVanishing.Main` **directly — does not route through abc/Rational at all** | **NO — different branch.** Affected only internally by `Range.lean` constant sharpening; statement is pure finiteness | none visible |
| **Skolem** (`Theorems/Skolem.lean`) | imports `New/Corollaries/PowerSum/Recurrence/Zeros.lean`, which imports only `Lib.Recurrence.ClassForm`, `Lib.Recurrence.Decision`, `New.Corollaries.PowerSum.LargeIndex` | **NO — completely independent branch** (p-adic power-sum recurrence; no abc, no WittVanishing) | none |
| **Erdős–Szemerédi** (`Theorems/SumProduct.lean:erdos_szemeredi`) | imports `New/Corollaries/SumProduct/Explicit.lean` → `SumProduct/Main.lean` (slope-clustering energy increment) | **NO — independent combinatorial branch**, no abc dependency | none |
| **Vojta** (general) (`Theorems/Vojta.lean`) | imports `New/Vojta/Inequality/Scheme/Constants`; only the projective-line case `exists_projectiveLine_vojta_terms` is abc itself | General statement: different branch | projective-line case = abc (tightens) |
| **Roth / Schmidt Subspace** (`Theorems/Roth.lean`, `Theorems/Subspace.lean`) | `Subspace/BoxInequality.lean:87` constructs `InVanishingRange` directly | Internally affected by `Range.lean` sharpening (`2^12→3232`, `2^35→211815584`); statements are finiteness/ε-form | none visible |
| **ManyTermAbc** (`Theorems/AbcManyTerms.lean`) | `New/Corollaries/ManyTermAbc/Main.lean:1-2` imports `WittVanishing.Interpolant.Subrings` + `Enlarge` — **not** via `Rational.lean` | **NO — different branch** | ε-form, unchanged |

### 1.3 Cascade conclusion (honest report)

The sharpening `exp(2^(2^(12n+89)))` → `exp(2^(2^(⌊23n/2⌋+84)))` propagates to exactly **three statement-level constants** in the entire repo:
1. `Theorems.abc` / `abc_explicit` K (`Abc.lean:23,33`) — automatic after integration edit.
2. `abc_numberField`'s slope-one error term (`AbcNumberField.lean:88` ← `SlopeOne.lean:178`).
3. The **FLT large-exponent threshold** `2^2^89 + 6` → `2^2^84 + 6` (`Fermat.lean:25`, `FermatEquation.lean:19-22`) — **requires manual edit; the hardcoded `rw [show 12*0+89 = 89]` at FermatEquation.lean:22 breaks compilation against the sharpened theorem.**

Everything else named in the task — Szpiro (partial, via Rational helpers), Fermat–Catalan, Pillai, Vojta-general, Erdős–Szemerédi, Mordell, Skolem — either takes a **different branch** (Serre/slope-two, Mordell/WittVanishing-direct, Skolem/recurrence, Erdos-Szemeredi/combinatorial, ManyTermAbc/interpolant) or states its result in **ε-form/finiteness form with no explicit constant** (Pillai, Fermat–Catalan, PrimeFactors, Roth, Subspace). No theorem statement other than the three above contains a number that changes.

---

## PART 2 — SOP-27 RECURSIVE WHY-PEEL (L0 → L5) + FUTURE-BACK INVERSION

### 2.A Breakthrough A — Sharpened Rational ABC Constant & the Double-Exponential Obstruction

**L0 (statement):** `abc_explicit_sharp` (Astra `Rational.lean`): for coprime `a+b=c`,
`c ≤ exp(2^2^(⌊23n/2⌋+84)) · rad(abc)^(1+1/(n+1))`. Same signature as `le_exp_mul_radical_rpow` (`Rational.lean:53-55`), smaller constant. Axiom receipt `[propext, Classical.choice, Quot.sound]` (`.check/slope.log`).

**L1 — Why does the constant have the shape `exp(2^(2^e))`?**
Because the proof bounds `log c` by `(1+1/(n+1))·log rad + T` where `T` is the Witt-vanishing **height threshold** (`SlopeOne.lean:178`: `T := 2^2^(12t+89) * (1+log d)^2^(6t+31)`), and `c ≤ exp(T)·rad^(1+ε)` follows by exponentiating. The constant *is* the threshold.

**L2 — Why is the threshold double-exponential in `t`?**
Threshold `= Y^(κ)` where `Y = sizeBound` and `κ` is polynomial in the atlas parameters. `sizeBound = bound^(2m+7)` with `bound` linear in the Witt depth `m = 2^l`. So `Y = (poly(l))^(2·2^l+7) = 2^(2^(l+O(log l)))`, and `threshold = Y^(poly(l)) = 2^(2^(Θ(l)))`. Two exponentials stack: one from `m = 2^l` (depth), one from `Y^(κ)` (raising to a power).

**L3 — Why must `l = Ω(t)` (equivalently `l = Ω(n)`, `ε = 1/(n+1)`)?**
The slope inequality (`WittVanishingOnLine.lean:647-693`) gives `(D−j)·h < D·(rad + 96h/r)` with `D = r = 512(l+3)`, `j = 2900` (Astra: `j = 2868`, `r = 8192(l+3)`). Rearranged: `h ≤ (1 + (j+96)/r)·rad + threshold`. To achieve slope `1 + 1/(n+1)` one needs `r ≥ (j+96)·(n+1)`, i.e. `512(l+3) ≳ 3000(n+1)` (Astra: `8192(l+3) ≳ 2874(n+2)`), forcing `l ≳ 5.6n` (Astra: `l ≈ 2874(n+2)/512`). **The linear-in-`n` growth of `l` is forced by the ratio `j/r`: the auxiliary polynomial's imitation order `j` is a fixed constant while the chart cap `r` grows only linearly in `l`.**

**L4 — Why does `m = 2^l` (Witt depth exponential in `l`) enter `Y` at all?**
The vanishing chain is built over Witt vectors `W_m(𝔽̄_p)`; each of the `l` chart-composition/round steps in the gluing (`WittVanishing/Gluing`, `OneDenominator/Rounds`) **squares or doubles the required Witt depth** — composing charts of depths `l₁, l₂` costs depth `~l₁+l₂` per round but the round count itself multiplies, yielding `m = 2^l` after `l` rounds. The atlas size bound must dominate the number of monomials in `m+1` Witt coordinates, which is exponential in `m`.

**L5 — Bedrock (concrete, zero metaphysics):**
`|W_m(𝔽_p)| = p^m`. A nonzero polynomial in `m+1` Witt coordinates mod `p`, of degree `< p`, that vanishes on all of `W_m(𝔽_p)`-points of a chart must have degree `≥ p^m` — this is the finitary Liouville fact the whole step-8 rests on ("integer divisible by `t^k` and smaller than `t^k` is zero", `WittVanishing/Main.lean:155-274` header). Clearing denominators across `m` Witt coordinates costs a factor `p` per coordinate, so any height threshold that certifies vanishing is `≥ p^(m·deg) = 2^(Ω(m))`. With `m = 2^l` and `l = Ω(n)`: threshold `= 2^(2^(Ω(n)))`. **The double exponential is the product of two concrete facts: (i) Witt depth compounds multiplicatively across gluing rounds (`m = 2^l`); (ii) the slope ratio `j/r` decays only linearly in `l` (`l = Ω(n)`).** Neither is a "crude constant" — both are structural to this architecture. (Astra's `j=2868`, `r=8192(l+3)` optimization improved the *coefficient* `12 → 23/2`; the *shape* `2^2^(Θ(n))` is untouched, exactly as the Wave 3D audit concluded.)

**Future-Back Inversion — the exact architectural swap needed for single-exponential:**
Stand in a world where `abc` is proved with `c ≤ exp(2^(O(n)))·rad^(1+1/(n+1))`. What does that proof look like? It cannot route through the current step-8, because of L5(i)+(ii). Exactly **one** of the following two swaps (in practice both) must have been made:

- **Swap 1 (kill L5(i)): additive Witt depth.** Replace Witt-vector charts whose depth compounds multiplicatively (`m = 2^l`) with **Buium p-jet / arithmetic-differential charts of order `l`**, where the `l`-th jet space has `l+1` coordinates and composition is *additive* in depth. Then `Y = 2^(O(l))` and the threshold becomes `2^(O(l))` — single exponential in `l`. Kill-gate: exhibit a chart-composition lemma where composing depths `l₁, l₂` yields depth `l₁+l₂` (not `2^(l₁+l₂)`); if gluing inherently squares depth, the double exponential is intrinsic to the Witt architecture.
- **Swap 2 (kill L5(ii)): exponential slope decay.** Make the imitation ratio `j/r` decay *exponentially* in `l` instead of linearly — i.e. high-order vanishing at a **single** point (Stepanov-style multiplicity, order `~2^l` with degree `~poly(l)`) instead of the two-centre count that forces `j` fixed and `r` linear. Then `l = O(log n)` suffices and `2^2^(Θ(l)) = 2^(poly(n))`. Kill-gate: produce explicit constants with `j_l / r_l ≤ 2^(−l)` provable from the counting argument (`mul_meanDeficit_add_lt`).

Either swap alone leaves one exponential standing; **both together** collapse `exp(2^(2^(Θ(n))))` to `exp(2^(O(n)))`. This is the precise content of "the tower remains because the Witt depth grows exponentially" (Astra log, Appendix A.4) — the tower has two load-bearing beams, and both must be replaced.

### 2.B Breakthrough B — Open Erdős Closures (#936 all 4 parts, #977 factorial) and the Radical-Growth Partition

**L0 (statements):** `Erdos936Unconditional.lean` proves all four `erdos_936.variants.{two_pow_add_one, two_pow_sub_one, factorial_add_one, factorial_sub_one}` unconditionally via `@Theorems.abc`; `FCBridge.lean:17-19` proves `erdos_977.variants.factorial` (`Tendsto (fun n ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop`) unconditionally. All axiom-clean.

**L1 — Why does abc close these?** Each problem's *negation* supplies triples `a+b=c` with **radical deficiency**: `rad(abc) ≤ c^(1−δ)` for fixed `δ>0` along an infinite family. abc with `ε < δ` gives `c ≤ K·c^((1−δ)(1+ε))` with `(1−δ)(1+ε) < 1` — impossible for large `c`. Hence finiteness of counterexamples.

**L2 — The exact radical-growth separation:**
- **#936 (powerful numbers):** `n` powerful ⇒ `rad(n) ≤ √n`. For `2^n ± 1` or `n! ± 1` powerful, the triple `(1, 2^n−1, 2^n)` (resp. `(1, n!, n!+1)`) has `rad(abc) ≤ rad(2^n−1)·2 ≤ c^(1/2+o(1))`. Deficiency `δ = 1/2`. abc at `ε = 1/4` closes it. **Quantifier direction: finiteness** ("eventually not powerful") — exactly what abc delivers.
- **#977 factorial:** if `P(n!+1) ≤ C·n` infinitely often, then `rad(n!·(n!+1)) ≤ rad(n!)·P(n!+1)^{ω(n!+1)}` grows like `n!·poly(n)` while `c = n!+1` — wait, precisely: `rad(1·n!·(n!+1)) = rad(n!)·rad(n!+1) ≤ n!·rad(n!+1)`, and `rad(n!+1) ≤ P(n!+1)^{ω(n!+1)} ≤ (Cn)^{ω}`. Since `ω(n!+1) = o(n)` and `log rad / log c → 1` is *not* excluded by this alone, the actual closure uses the sharper count: `rad(n!+1) ≤ (n!+1)^{o(1)}` when all prime factors are `≤ Cn` (each prime power factor `p^k ≤ n!+1` with `p ≤ Cn` contributes `≤ log(n!+1)/log p` primes... the formal proof in `FCBridge.lean` handles the bookkeeping). The essential point: **small max-prime-factor ⇒ radical deficiency ⇒ finiteness of counterexamples ⇒ `Tendsto ... atTop atTop`**. **Quantifier direction: finiteness again** (the tendsto statement is equivalent to "for all C, only finitely many n with P(n!+1) ≤ Cn").

**L3 — The quantifier-direction partition criterion (the deliverable):**
ABC closes a problem **iff** both hold:
1. **Direction:** the desired conclusion is a *finiteness / vanishing / tendsto-to-∞* statement — equivalently, the negation yields an infinite family of abc triples;
2. **Deficiency:** that family has `limsup log rad(abc) / log c < 1` (radical grows strictly slower than `c`).

ABC **cannot** close problems whose conclusion is *existence / infinitude / exact-set / density* along radical-**sufficient** families (`rad ~ c`), because abc's bound `c ≤ K·rad^(1+ε)` is then *consistent* with arbitrarily large `c` — the inequality points the wrong way. (Infinitude results like non-Wieferich primes and Erdős–Woods in `Theorems/PrimeFactors.lean` are proved from abc only because their negations are radical-deficient.)

**L4 — Partition of the open Erdős / formal-conjectures list:**

| Problem | Direction | Deficient? | Verdict |
|---|---|---|---|
| #936 all 4 parts | finiteness | yes (`δ=1/2`, powerful) | **CLOSED** (unconditional, this repo) |
| #977 `factorial` | finiteness (→ tendsto) | yes (small `P(n!+1)`) | **CLOSED** (unconditional, `FCBridge.lean`) |
| #977 main (`P(2^n−1)/n → ∞`) | finiteness | **no** — `rad(2^n−1)` can be `~2^n` (Mersenne-like, radical-sufficient) | **structurally obstructed** for abc |
| #977 `schinzel`, `stewart`, `lai` | mixed / existence-flavoured | not uniformly deficient | **structurally obstructed** |
| Baker-style sharpenings of the constant | n/a | n/a | obstructed by Part 2.A L5 (double-exp beam) |

**L5 — Bedrock:** `rad(n) = ∏_{p|n} p ≤ n` with equality iff `n` squarefree; deficiency `rad ≤ c^(1−δ)` is a concrete divisibility fact about prime factorizations, and abc's conclusion `c ≤ K·rad^(1+ε)` is a concrete inequality between two integers. The partition criterion in L3 is nothing but: *an upper bound on `c` in terms of `rad` can only refute families where `rad` is small relative to `c`.* No metadata, no vocabulary smuggling — the criterion is checkable per problem by computing `limsup log rad / log c` on the negated family.

### 2.C Breakthrough C — `Seed` × PQ-07 Catalytic Strassen Refinement

**L0 (statements):**
- `Tensor.tight_catalytic_iff` (`SeedCatalytic.lean`): "every functional `F` obeying `U` and **tight on `D`** satisfies `F a ≤ exp x`" ⟺ "∀η>0 ∃e∈D: `(a, x+η) + e ≼ U`".
- `Tensor.catalytic_square_obstruction` (`SeedCatalytic.lean`): using `PlaneNet.hasNonTreeFunctional K`, an explicit `F` such that for all `n>0` and catalysts `c` with `F c > 0`: `¬ (n•diagonalPair + c, 0) ≼ {(n•horizontalPair + c, 0), (n•verticalPair + c, 0)}`.
- `finite_power_tight_moves` (`PQ07TightMoves.lean`, math0 `StrassenPositivstellensatz`): refines `finite_power_catalytic_positivstellensatz` with **equality moves** `a_i^r = b_i^r` receiving **independent natural multiplicities** in the catalytic certificate (via the `withTight` packing into `Fin (m + 2k)`).

**L1 — Why do tight moves arise in both?** Both frameworks study the **catalytic cone** of an asymptotic restriction preorder `≼` (Strassen): `C = {(a,x) : ∃ catalyst c, (a,x)+c ≼ U}`. The cone's dual is the set of monotone functionals. "Tight on D" (Seed) and "equality moves" (math0) are the same object seen from two sides: **a boundary point of the cone where the supporting functional is forced to equality**. In the duality theorem this appears as a hypothesis on functionals ("tight on D"); in the Positivstellensatz it appears as extra certificate data (equality moves with independent multiplicities). One coin, two faces.

**L2 — Why does the square obstruction arise in both?** The obstruction says the diagonal routing of a square tensor is not catalytically dominated by horizontal+vertical. By the cone duality (L1), non-domination is *equivalent to* the existence of a separating monotone functional. Seed's step-1 theorem `hasNonTreeFunctional` (`repo/src/New/Seed/Main.lean:85-89`) produces exactly such a separator: a functional whose wire metric violates the four-point condition, `d(0,2)+d(1,3) > max(d(0,1)+d(2,3), d(0,3)+d(1,2))` — the diagonal sum strictly exceeds both alternatives, which *is* the separation. math0's `StrassenConverse` supplies the dual characterization that turns the separator into the cone non-membership.

**L3 — Why in BOTH frameworks specifically?** Because both are formalization of **Strassen's asymptotic spectrum theory** (asymptotic restriction `≼`, monotone functionals, catalytic domination). Seed formalizes the *spectrum side* (existence of functionals with prescribed metric properties, via circuit diagonalization); math0 formalizes the *cone/Positivstellensatz side* (characterization of domination by all functionals). Tight moves and catalytic obstructions are theorems *about the interface* between the two sides — so any framework formalizing one side eventually needs the interface theorem, and both projects independently grew it.

**L4 — What is shared and what is not (Law 5 audit):** shared = conceptual DNA (catalytic/asymptotic domination of tensors, Strassen duality). Not shared = code: `SeedCatalytic.lean` imports only `New.Seed.Main`; `PQ07TightMoves.lean` imports only `StrassenPositivstellensatz.StrassenConverse`. No cross-import, no smuggling — confirmed by the Wave 3D audit §4.3.

**L5 — Bedrock:** Strassen's theorem: for tensors under asymptotic restriction, `a ≼ b` iff `F(a) ≤ F(b)` for all monotone functionals `F` in the asymptotic spectrum. Everything above is corollary bookkeeping of this one duality. The four-point condition is a concrete inequality between three sums of four distances.

**Law 5 Stage A → B — the bare-form theorem that belongs directly in `Foundation-0/math0`:**
Stage A (Seed-internal, current): `catalytic_square_obstruction` stated with `Tensor.Functional`, `≼`, `TensorClass`, `wire`.
Stage B (bare form, math0-native): restate in `StrassenPositivstellensatz`'s own language —

> **Bare-form theorem (target: `Foundation-0/math0`, `StrassenPositivstellensatz`):** *For the square pair structure (diagonalPair, horizontalPair, verticalPair) in any tensor category with Strassen asymptotic restriction: if there exists a monotone functional `F` with `F(diagonal) > max(F(horizontal), F(vertical))` and `F` strictly positive on the catalyst, then for all `n > 0` and all catalysts `c` with `F c > 0`, `¬ (n•diagonal + c ≼ {n•horizontal + c, n•vertical + c})` catalytically. Moreover (tight-move refinement): adding equality moves `a_i^r = b_i^r` to a finite-power catalytic Positivstellensatz preserves the cone characterization, each equality move receiving an independent natural multiplicity.*

This belongs in math0 because its statement uses only math0-native objects (asymptotic restriction preorder, catalytic cone, monotone functionals); Seed's contribution is solely the *existence proof* of the separating functional (`hasNonTreeFunctional`), which in math0 becomes a hypothesis. Stage A→B is a statement-level translation, not a proof transfer — no Law-5 violation.

---

## PART 3 — 5-LENS NEIGHBOR EXCAVATION (U-1..U-5) & HIGHEST-EV NEXT EXPERIMENT

### 3.1 Lens results (condensed from Wave 2B U-1..U-5, updated with Wave 4A-1 findings)

| Lens | Neighbor | Exact-operator transfer into the engine | Wave 4A-1 update |
|---|---|---|---|
| U-1 | `Foundation-0/math0` | HN filtration = Newton polygon (yes); `p²` congruence, Morita `Γ_p` (no) | **New:** the Stage-A→B bare catalytic square obstruction (Part 2.C) is a math0-native theorem — concrete transfer target identified |
| U-2 | `incentre-lattices` / `continuum` | Hadamard bound (exact); Arakelov/Hermitian positivity (exact — `AdelicModel` IS this); reduced basis (partial: step lattice = saturation) | unchanged |
| U-3 | `Moissanite-Labs` | planar tensor networks, circuit diagonalization, spectral decomposition, Strassen duality, Shellsort network — all **exact** | **New:** downstream cascade audit shows the abc constant propagates to only 3 statement-level constants; Moissanite-side (Seed) is where the architectural swaps of Part 2.A live |
| U-4 | `LPI-145` (Cohen-Lenstra, `L_N[1/3]`, Erdős-Hajnal) | none | unchanged — still no transfer |
| U-5 | cross-pollination summary | table above | **New:** Erdős-closure partition criterion (Part 2.B L3) is itself a portable operator: "compute `limsup log rad/log c` on the negated family" — applicable to any formal-conjectures entry |

### 3.2 Single highest-EV next experiment

**Experiment: the additive-depth chart-composition kill-gate (Swap 1 of Part 2.A Future-Back Inversion).**

- **What:** Attempt to prove (on paper first, Lean later — not this wave) a chart-composition lemma in `New/WittVanishing/Gluing/` where composing two charts of Witt depths `l₁, l₂` yields a chart of depth `l₁ + l₂` (additive), instead of the current multiplicative compounding `m = 2^l`.
- **Why highest EV:** The Part 1 cascade audit shows the double-exponential constant surfaces in exactly 3 statement-level constants (abc K, abc_numberField error, FLT threshold `2^2^89+6`), and *all three* — plus the slope-two branch feeding Serre's `abcBound` (`2^2^109`), plus Mordell's and Subspace's internal `InVanishingRange` bounds — flow from the **same root**: L5(i) `m = 2^l` and L5(ii) `l = Ω(n)`. Constant-sharpening (Astra's wave) bought `12 → 23/2` on one beam; the additive-depth swap attacks the beam itself and would collapse **every** double-exponential in the repo simultaneously, across all seven pillars that route through Witt vanishing (abc, AbcNumberField, Szpiro, Serre, Mordell, Subspace/Roth, ManyTermAbc).
- **Kill-gate (falsifiable):** if the gluing step's strong-approximation/one-denominator rounds inherently square the Witt depth (i.e. any composition lemma forces depth `≥ l₁·l₂` or `2^(l₁+l₂)`), then the double exponential is **intrinsic to the Witt architecture** and the EV shifts entirely to Swap 2 (exponential slope decay via single-point high-order vanishing, Stepanov-style) or to extracting the standalone ~500-line WittVanishing lemma (Wave 2B Strike 3) as an independent contribution.
- **Secondary candidate (if Swap 1 kill-gate fails fast):** apply the Part 2.B L3 partition criterion to the remaining open `formal-conjectures` Erdős entries (#977 main/schinzel/stewart/lai) to produce a certified closable-vs-obstructed ledger — cheap, mechanical, and directly actionable by the Lean workers.

---

## APPENDIX — VERIFIED CITATION INDEX (all verbatim from `rg`, read-only)

- `repo/src/New/Vojta/Abc/Rational.lean:53-55` — `le_exp_mul_radical_rpow` statement (`12*n+89`)
- `repo/src/New/Vojta/Abc/Rational.lean:20-21` — `absLogHeight₁_le_logRadical_rat` (hardcodes `2^2^(12*n+89)`)
- `repo/src/New/Vojta/Abc/SlopeOne.lean:174-178` — `abc_inequality_slope_one` with `2^2^(12*t+89) * (1+log d)^2^(6*t+31)`
- `repo/src/New/Vojta/Abc/SlopeTwo.lean:286` — `abc_inequality_slope_two` (separate branch)
- `repo/src/Theorems/Abc.lean:23,24,33,34,42,70` — `abc`, `abc_explicit`, `abc_finite`, `abc_int`
- `repo/src/Theorems/Bridge/FermatEquation.lean:19,21,22,24,25` — FLT threshold `2^2^89+6`, hardcoded `rw [show 12*0+89 = 89]`
- `repo/src/Theorems/Fermat.lean:25` — `fermatLastTheoremFor_of_lt {n} (hn : 2^2^89 + 6 < n)`
- `repo/src/Theorems/AbcNumberField.lean:88,99` — slope_one / slope_two callers
- `repo/src/New/Corollaries/Szpiro.lean:3,35` — imports `New.Vojta.Abc.Rational`; uses `absLogHeight₁_le_relative`
- `repo/src/New/Corollaries/Serre/Explicit.lean:35` — `Abc.abc_inequality_slope_two 0` (slope-two branch, `A = 2^2^109`)
- `repo/src/New/Corollaries/Subspace/BoxInequality.lean:87` — direct `InVanishingRange` construction
- `repo/src/New/Corollaries/Mordell/VanishingChain.lean:2`, `Height.lean:6` — import `New.WittVanishing.Main` directly
- `repo/src/New/Corollaries/PowerSum/Recurrence/Zeros.lean:1-3` — Skolem branch imports (no abc/WittVanishing)
- `repo/src/Theorems/Bridge/SmallRadical.lean:23` — `abc_int` consumer (Pillai/PrimeFactors path)
- `repo/src/Theorems/Bridge/CubeSubSquare.lean:28,64` — Pillai path via `abc_int`
- `repo/src/New/WittVanishing/Range.lean:101,303,327` — `InVanishingRange` structure + constructors
- `repo/src/New/WittVanishing/Main.lean:166,229` — `Atlas.exists_vanishingChain`
- `repo/src/New/Seed/Main.lean:85-89` — `hasNonTreeFunctional`
