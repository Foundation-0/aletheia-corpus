# Blinded Audit — ERH Guide Passages 1–2 (Claim #152)

**Verdict: PASS**

## Scope

Commit under audit: `2eb6e87896bce1e4b1dc145d755659e9f5101e74` on branch
`feat/translate-erh-passages-1-2`, touching only `Guides/ERH.md`
(403 insertions, 34 deletions). No Lean source files modified; no build was run.

## Checks executed

1. Citation verifier over the guide: 105 files, 81 identifiers, 206 occurrences,
   271 citations, 254 unique ranges — **0 mismatches**; every cited line range
   re-read from the recovered originals and hashed.
2. Repository-wide consistency check (`scripts/check.py`, run from the repo
   root): all module pairs, import graph, entry points, progress counts and
   build/replay records pass. (Run without the isolated-mode flag, which strips
   the sibling-import path the script requires.)
3. Static audit of the guide file: passed, 0 leaks, 0 syntax or safety findings.
4. Independent line-level reading of the recovered originals:
   - Threshold lifting: five-field input structure and the "arbitrarily large
     threshold" definition in `P.M66326:14-30`; witness construction
     `w991270` at `P.M66326:24`.
   - Parameter choice: `w564197` signature at `P.M14558:102-106` matches the
     quoted block character-for-character, including the `ℓ ≤ D log m` bound;
     the returned exponent is `c + c' + 3` at `P.M14558:127`.
   - Frobenius bound: `w621260` at `P.M56340:18-26` matches, with leading term
     `4/d · log q` and error `C · ℓ^(2c+8)/m`; the constant is chosen as
     `10^7 (c+b+1)^2` at `P.M56340:30`.
   - Smoothing kernel: forward exponential smoothing with coefficients
     `(12, -24, 12)` confirmed in the definition at `P.M30865:11-12`; the
     weighted-integrability theorem `w409637` at `P.M42408:39-44` matches; the
     `C · t · e^{-t}` tail bound at `P.M20616:51-53` matches the claimed
     `5(Σ_E log p) t e^{-t}` shape.
   - Jump iteration: `log 2` spacing and the `12 log 4` error term confirmed at
     `P.M47327:11-17`; `w401512` (`P.M97673:15-23`) and `w583970`
     (`P.M97673:127-130`) match the quoted signatures, and the `δ ≤ 1/2`
     restriction is explicit in both.

## Assessment

Every key formula and logical step in the diff is backed by the cited source
lines; no overclaiming beyond the Lean source was found. The new "Scope of the
translation" section correctly disclaims independent certification of upstream
proofs. Repo contribution rules are respected. No blocking accuracy or factual
errors.
