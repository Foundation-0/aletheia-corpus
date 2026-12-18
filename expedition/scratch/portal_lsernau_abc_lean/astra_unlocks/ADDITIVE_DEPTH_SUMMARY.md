# Additive-Depth Kill-Gate — Executive Summary

**Verdict: OBSTRUCTION_PROVED** (additive depth `l₁+l₂` impossible inside Witt-vector charts).

1. **Location (with correction):** the multiplicative compounding `m = 2^l` is NOT in
   `WittVanishing/Gluing/*.lean` — gluing is depth-agnostic (`Gluing/Defs.lean:50-56`;
   only constraint `Range.lean:105`: `256*n ≤ Y`; `GluedSystem.lean:163,299-307` pass `n` through).
   The compounding is pinned at **`src/New/Vojta/Abc/SlopeOne.lean:50`** (`m := 2 ^ l`) and
   **`src/New/Vojta/TangentVectors/Parameters.lean:136-137`** (`jetOrder := 2 ^ logJetOrder`).
   SOP27 L4's "gluing rounds square the depth" is imprecise: gluing propagates depth linearly;
   the exponential is chosen upstream.

2. **Detonation sites:** `WittVanishingOnLine.lean:166` (`sizeBound = bound^(2m+7)` → `Y = 2^2^Θ(l)`);
   `WittVanishingOnLine.lean:284-290` and `WittVanishing/Main.lean:127-128` (threshold factors
   `Y^(2^35κ)`, `ℓ^(2^21 n)` — explicitly exponential in depth `n = m+1`); `Main.lean:161-163`
   (per-round decay `p^(n-1)`); final constant `SlopeOne.lean:178` (`T = 2^2^(12t+89)…`).

3. **Obstruction (two beams):**
   (a) Witt coordinate `j` has weight `p^j` (`Main.lean:119-120`); Gibbs counting
   (`Parameters.lean:11-16`) gives per-coordinate mean degree `~1/(βj)`, total `(log m)/β`, so
   `l` degree units force `log m ≈ l·log 2` → `m = 2^l` (harmonic-sum obstruction; composition
   multiplies weights `p^a·p^b = p^(a+b)`, never adds coordinate count).
   (b) Threshold is `2^(Θ(n))` in depth regardless (`ℓ^(2^21 n)`), so additive depth alone
   leaves the double exponential standing.

4. **Witnesses:** (i) `W_2(𝔽_p)` carry polynomial `S₁ = x₁+y₁+(x₀^p+y₀^p−(x₀+y₀)^p)/p`, total
   degree `p` — one composition multiplies low-coordinate degree by `p` (same carry the code
   exploits, `WittVanishingOnLine.lean:31-33`); (ii) exact exponent `2^21·(m+1) = 2^21·(2^l+1)`
   at `WittVanishingOnLine.lean:290` with `SlopeOne.lean:50`.

5. **Escape hatch (exact):** Buium `p`-jet charts of order `l` (additive composition, `l+1`
   coordinates) **plus** exponential slope decay `j_l/r_l ≤ 2^(−l)` via single-point Stepanov
   multiplicity (Swap 2). Both required; either alone leaves one exponential (SOP27 lines 98-101).

6. **Serre `2^2^109`:** NOT sharpenable by Astra's `j=2868` tweak — `Serre/Explicit.lean:1,25-47`
   routes through **slope two** (`abc_inequality_slope_two 0`, line 37; `c = 4096^9 = 2^108`,
   `s = 22`, line 46: `c+(s+1)·2^s ≤ 2^109`), which uses `m = 1`
   (`WittVanishingOnLine.lean:58`) and never touches `m = 2^l`. Only slope two's own `c` (line 31)
   could sharpen it. **AbcNumberField** routes through `FormBounds.threshold`
   (`WittVanishingOnLine.lean:298-304`): `j=2868, r=8192(l+3)` cuts `l` from `≈6t` to `≈0.36t`
   (`8192(l+3) ≥ 2964(t+1)`), shrinking `2^l` from `2^(6t)` to `2^(0.36t)` and the exponent
   `12t+89` (`SlopeOne.lean:178`) to `~0.7t` — big constant win, shape `2^2^Θ(t)` unchanged.
