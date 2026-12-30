# Blinded Adversarial Audit: Exact Lower Bounds for Complex and Real Grothendieck Constants

ALETHEIA-SCOPE: pure-lean

## Role and Rules
You are an independent adversarial mathematical referee conducting a **zero-shared-code blinded cross-audit** of a read-only study package located at:
`$HOME/.cache/aletheia-snaps/complex_kg_blinded_r1/`

Do NOT trust any claim, proof step, rounding direction, or verification script in the snapshot without checking it from first principles. Write ALL working scripts and your final verdict inside your current working directory (`$PWD`). Never modify the read-only snapshot.

## Claims Under Audit
The snapshot claims exact-rational strict lower bounds (plus four radial-method upper ceilings):
1. $K_G^{\mathbb{C}}(2) > 1.175443971182049$ (honestly below exact-value preprint `1.1865620518149`)
2. $K_G^{\mathbb{C}}(3) > 1.219319986792389$ (radial-method ceiling $\le 1.219320120$)
3. $K_G^{\mathbb{C}}(4) > 1.251721606631756$ (radial-method ceiling $\le 1.251721780$)
4. $K_G^{\mathbb{C}}(5) > 1.271720640068918$ (radial-method ceiling $\le 1.271720860$)
5. $K_G^{\mathbb{C}}(6) > 1.285285111635076$ (radial-method ceiling $\le 1.285285390$)
6. $K_G^{\mathbb{C}} > 1.355846325973233$ (historical improvement over Davie `1.338070...`; honestly not a global record)
7. $K_G^{\mathbb{R}}(9) > 1.645078777822548$
8. $K_G^{\mathbb{R}}(10) > 1.657152619501032$
9. $K_G^{\mathbb{R}} > 1.696629879162431$ (historical improvement over Davie-Reeds `1.676956...`; honestly not a global record)

## Required Audit Protocol (Incremental Cadence!)
Work incrementally and flush files to disk early so every phase is preserved:

### Phase 1: Analytic Proof Audit (`REPORT.md`)
Read `REPORT.md` thoroughly from start to finish and audit EVERY mathematical step:
1. Section A (operator-to-finite-game reduction, complex-to-real-part trick, disk-to-phase convex hull, sphere/Gaussian finite-net limit, rational approximation). Check for any subtle measurability, symmetry, or scaling gaps.
2. Section B (historical benchmarks and shifted-projection obstruction).
3. Section C (complex sphere $S^{2d-1}$ & complex Gaussian radial density, complex Hermite / zonal spherical harmonic projections, phase sectors, PSD block certificates, harmonic tail truncation bounds, and **especially** Section C4 method-wide radial ceiling!). Verify EVERY constant, factorial, normalization factor, sign, inequality direction, and tail-bound rigor!
4. Section D (real orders 9 & 10 meridian/cover/tail proof — especially verify that the tail bound runs in the SOUND direction! — and real Gaussian lower bound).
5. Check whether any scope claim, comparator attribution, or finite-rank novelty claim is overstated or imprecise.

### Phase 2: Independent Zero-Shared-Code Exact-Rational Re-Verification
1. Write your OWN clean, standalone stdlib Python script `independent_recheck.py` (ZERO imports from `verify_complex_grothendieck.py`, ZERO floats — pure `int`, `fractions.Fraction`, `math.isqrt`, `gzip`, `json`, ZERO bare `assert`s) that loads the raw `cert_*.json.gz` files directly from the snapshot and independently re-derives and checks:
   - All 6 improved finite-rank bounds ($K_G^{\mathbb{C}}(3..6)$, $K_G^{\mathbb{R}}(9..10)$),
   - $K_G^{\mathbb{C}}(2)$, $K_G^{\mathbb{C}}$, and $K_G^{\mathbb{R}}$,
   - All 4 radial-method upper ceilings for complex orders 3..6,
   - The key benchmark interval enclosures (`shift3..6`, `cubic9..10`, `Davie`, `Reeds`, `BV2`).
2. Run `independent_recheck.py` under all three parity flags (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical stdout!
3. Also inspect `verify_complex_grothendieck.py` and `audit_mutations.py` directly for any subtle bugs, silent float coercions, wrong rounding directions, skipped checks, or vacuous mutations, and run `verify_complex_grothendieck.py` from the snapshot to cross-check against your independent script.

### Phase 3: Concrete Verdict Report
Write `BLINDED_AUDIT_VERDICT.md` in `$PWD` containing:
- Overall Verdict: `PASS`, `CONDITIONAL_PASS`, or `FAIL`
- Per-claim table for all 9 bounds + 4 radial ceilings (`VERIFIED` / `DEFECT` / `SCOPE_CAVEAT`)
- Exact list of every mathematical, arithmetic, rounding, scope, or code finding (numbered `F1`, `F2`, ... with severity `CRITICAL` / `MAJOR` / `MINOR` and concrete fix prescription)
- Output hashes & parity results from `independent_recheck.py`
- Clean summary of what is ready for publication and what (if anything) must be repaired first.

Do NOT leave any temporary garbage outside `$PWD`. Finish cleanly with `BLINDED_AUDIT_VERDICT.md` written and verified.
