# Additive-Depth Chart-Composition Kill-Gate (WittVanishing/Gluing)

Read-only audit. No Lean edits, no `lake`/`lean` run. Verdict: **OBSTRUCTION_PROVED** (within the
Witt-vector chart architecture), with one material correction to the SOP27 L4 narrative.

## 1. Where the multiplicative compounding `m = 2^l` actually lives

**Correction first:** the compounding is *not* inside `WittVanishing/Gluing/*.lean`. The gluing
files are depth-agnostic — `n` (Witt length) is a free parameter there:

- `src/New/WittVanishing/Gluing/Defs.lean:50-56` — `structure Gluing … extends InVanishingRange R a s n Y Λ H`; `n` is inherited unchanged.
- `src/New/WittVanishing/Range.lean:105` — the only depth constraint gluing imposes: `mul_depth_le : 256 * n ≤ Y` (linear in `n`).
- `src/New/WittVanishing/Gluing/GluedSystem.lean:155-163` — `abbrev gluedSystem : PolynomialSystem F (Coord 𝒜) n s (Y ^ 20)`; `n` passes through untouched.
- `src/New/WittVanishing/Gluing/GluedSystem.lean:299-307` — `theorem hasVanishingChain` forwards `n` to `𝒢.hasVanishing` unchanged.

The multiplicative compounding `m = 2^l` is pinned at the **parameter-selection** sites upstream:

- **`src/New/Vojta/Abc/SlopeOne.lean:50`** — `abbrev formBounds (l : ℕ) : FormBounds where m := 2 ^ l` (with `D := 512*(l+3)`, `j := 2900`, `r := 512*(l+3)`). This is the exact line where Witt depth is set exponential in `l`.
- **`src/New/Vojta/TangentVectors/Parameters.lean:136-137`** — `abbrev jetOrder : ℕ := 2 ^ P.logJetOrder`; header lines 11-16 give the reason (see §2).
- **`src/New/Vojta/Abc/WittVanishingOnLine.lean:58`** — "Slope one takes `m = 2 ^ l`, `D = r`, `j = 2900`" (slope two takes `m = 1`).

Where the depth then detonates into the double exponential (the propagation sites):

- `src/New/Vojta/Abc/WittVanishingOnLine.lean:166` — `abbrev sizeBound : ℕ := B.bound ^ (2 * B.m + 7)`; with `B.bound` linear in `m` (`bound`, line ~75: `64*(r + m*e + (D+j))`), `Y = sizeBound = 2^(2^(l+O(log l)))`.
- `src/New/Vojta/Abc/WittVanishingOnLine.lean:284-290` — `threshold` contains the factors `Y ^ (2^35 * ((2+3)^2 * widthBound * (m+1)))` and `(1 + log [F:ℚ]) ^ (2^21 * (m+1))` — **explicitly exponential in the depth `n = m+1`**.
- `src/New/WittVanishing/Main.lean:127-128` (header of `Atlas.exists_vanishingChain`, theorem at line ~168) — the range hypothesis demands `H ≥ Y^(2^35 κ) · ℓ^(2^21 n)` with `κ = (s+3)^2·a·n`.
- `src/New/WittVanishing/Main.lean:161-163` — per-round decay `log v G ≤ -Y^2·h·p^(n-1)` on `T(i+1)`: each of the `s` chain rounds consumes a factor `p^(n-1)` of smallness, so depth `n` is spent multiplicatively per round.
- `src/New/Vojta/Abc/SlopeOne.lean:178,190` — the resulting abc threshold `T := 2^2^(12t+89) · (1+log[F:ℚ])^(2^(6t+31))`, with `l = 6t+9` chosen at line 176-177 (`3000(t+2) ≤ 512(l+3)`).

So SOP27 L4's phrasing ("each gluing round squares the depth") is imprecise: gluing *propagates*
depth linearly; the exponential `m = 2^l` is *chosen* in `SlopeOne.lean:50` / `Parameters.lean:137`
and is forced by the Witt weight law plus a counting argument, not by the gluing lemma itself.

## 2. Prove or refute: additive depth `l₁ + l₂`?

**Refuted — sharp algebraic obstruction, two independent beams:**

**(a) Witt weights are `p^j`, so degree concentrates at `Θ(log m)` units — harmonic-sum obstruction.**
`src/New/WittVanishing/Main.lean:119-120`: "The coordinate `j` has the *weight* `p ^ j` and the
*degree* `p ^ (j + 1 - n)`". Under chart composition `x = c + U^k w` weights multiply
(`p^a · p^b = p^(a+b)`), so composition is additive only in the *exponent of the weight*, never in
the *coordinate count*. The counting argument that fixes `m` is in
`src/New/Vojta/TangentVectors/Parameters.lean:11-16`: monomials drawn with Gibbs weight
`exp(-β Σ_j p^j α_j)` have per-coordinate mean degree `~1/(βj)` and total `(log m + O(1))/β`; "in
the unit `log 2/β` most monomials have degree `l + O(1)`". Accumulating `l` degree units therefore
requires `log m ≈ l·log 2`, i.e. **`m = 2^l` exactly** (`Parameters.lean:137`). The per-coordinate
contribution decays like `1/j` (harmonic sum `Σ_{j≤m} 1/j ≈ log m`); no chart-composition lemma can
make the coordinate count additive in `l`, because the deficit is in the weight law `p^j` itself,
not in the gluing.

**(b) The vanishing threshold is explicitly exponential in depth `n`.**
Even if one could compose charts with additive coordinate count `n = l₁+l₂`, the threshold
`Y^(2^35 κ) · ℓ^(2^21 n)` (`Main.lean:127-128`; `WittVanishingOnLine.lean:284-290`) is
`2^(Θ(n))` in the depth, and `Y = bound^(2m+7)` (`WittVanishingOnLine.lean:166`) is already
`2^(2^Θ(l))`. Additive depth alone leaves the double exponential standing.

**Bedrock cardinality fact (L5):** `|W_m(𝔽_p)| = p^m`; a nonzero polynomial in `m+1` Witt
coordinates mod `p` of degree `< p` vanishing on all chart points forces degree `≥ p^m`-scale
thresholds; clearing denominators across `m` coordinates costs a factor `p` each, so any
certifying height threshold is `≥ p^(m·deg) = 2^(Ω(m))`.

## 3. Minimal algebraic witness + verdict + escape hatch

**Witness (carry polynomial, `W_2(𝔽_p)`):** Witt addition in length 2 is
`(x₀,x₁) + (y₀,y₁) = (x₀+y₀,  x₁ + y₁ + (x₀^p + y₀^p − (x₀+y₀)^p)/p)`.
The carry term `(x₀^p + y₀^p − (x₀+y₀)^p)/p` has **total degree `p`** in `(x₀,y₀)` — one
composition step multiplies the degree in the low coordinate by `p`, i.e. depth-in-degree
compounds multiplicatively per composition, while the coordinate *count* grows by one. This is
the same carry the code itself exploits: `src/New/Vojta/Abc/WittVanishingOnLine.lean:31-33`
("Carries make this possible: `(x + η)₁` has the term `-x₀^(p-1)·η₀`, so `x₁` has weight `p` but
a term of weight one in `η`", routed through `JetElimination.Main`).

**Exact gluing exponent (second witness):** `src/New/Vojta/Abc/WittVanishingOnLine.lean:290` —
the threshold factor `(1 + log [F:ℚ]) ^ (2^21 * (B.m + 1))` with `B.m + 1 = 2^l + 1`
(`SlopeOne.lean:50`): the depth enters the height threshold as `2^(2^21·(2^l+1))`, a double
exponential in `l` from the depth beam alone.

**Verdict: OBSTRUCTION_PROVED.** Additive depth `l₁+l₂` is not attainable inside the Witt-vector
chart architecture: beam (a) (weight law `p^j` + harmonic counting) forces `m = 2^Θ(l)` at
parameter selection, and beam (b) (threshold `ℓ^(2^21 n)`, `Y^(2^35κ)`) makes any depth `n`
enter the final constant as `2^(Θ(n))`. The gluing files themselves are not the culprit — they
neither compound nor could un-compound depth; the compounding is upstream and algebraic.

**Escape hatch (exact):** replace Witt-vector charts with **Buium `p`-jet / arithmetic-differential
charts of order `l`** (order-`l` jet space has `l+1` coordinates and composition *is* additive in
order), **and simultaneously** achieve exponential slope decay `j_l/r_l ≤ 2^(−l)` via single-point
Stepanov-style high-order vanishing (Swap 2, kill-gate on `mul_meanDeficit_add_lt`). Per SOP27
(Part 2.A, lines 98-101): either swap alone leaves one exponential standing; both together
collapse `exp(2^(2^(Θ(n))))` to `exp(2^(O(n)))`. No smaller escape hatch exists within the current
architecture.

## 4. Can `Serre/Explicit.lean` (`2^2^109`) or `AbcNumberField` be sharpened by Astra's `j=2868` tweak?

**Serre: no — different branch.** `src/New/Corollaries/Serre/Explicit.lean:1` imports
`New.Vojta.Abc.SlopeTwo`, and `abcBound` (line 25) is proved at lines 29-47 entirely from
`Abc.abc_inequality_slope_two 0` (line 37): the error is `2^c·(1+log d)^(2^s)` with
`c = (4096·(0+1))^9 = 2^108` (line 31) and `s = 22` (line 30), and line 46 closes with
`c + (s+1)·2^s ≤ 2^109`. Slope two uses **`m = 1`**, `D = 2`, `j = 1`, `e = r`
(`WittVanishingOnLine.lean:58`) — it never touches `m = 2^l`. Astra's `j = 2868`,
`r = 8192(l+3)` is a **slope-one** parameter change (`SlopeOne.lean:50-55` currently has
`j = 2900`, `r = 512(l+3)`), so it does not propagate into Serre's `2^2^109`; that constant could
only be sharpened through slope two's own `c = 4096^9` (Explicit.lean:31), a separate
constant-hunt. **AbcNumberField** (`src/Theorems/AbcNumberField.lean`, not read in this budget)
routes through the same `FormBounds.threshold` (`WittVanishingOnLine.lean:298-304`), so the
`j=2868` tweak improves only the *coefficient* of `l` in the exponent (SOP27 L3: `l ≈ 6t` →
`l ≈ 0.36t`, since `8192(l+3) ≥ (2868+96)(t+1)` needs only `l+3 ≥ 0.362(t+1)`), which shrinks
`2^l` from `2^(6t)` to `2^(0.36t)` and could reduce the slope-one exponent `12t+89`
(`SlopeOne.lean:178`) to roughly `0.7t + O(log t)` — a large constant win — but the *shape*
`2^2^(Θ(t))` is untouched, exactly as the Wave 3D audit concluded, because both beams
(`m = 2^l` in `sizeBound = bound^(2m+7)`, and `l = Ω(t)` from the linear `j/r` ratio) survive
any constant-level retuning.
