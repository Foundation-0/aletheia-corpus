# Ship Receipt: math0 Dec 31 Reopens PR

**PR:** https://github.com/Foundation-0/math0/pull/587 (OPEN)
**Branch:** `studies/dec31-cross-family-gold-veins-and-premise-reopens`
**Commit:** `1f06996b`
**Directory:** `studies/dec31-cross-family-gold-veins-and-premise-reopens/`

## Files shipped (6)
- `CROSS_FAMILY_GOLD_MINING_SYNTHESIS.md` (refinement 1 folded into Chain 1 T4 + Gold Vein 1 kill gate)
- `PREMISE_REOPEN_AUDIT.md` (rewritten; refinements 2a/2b/2c folded into A-6, A-5, C-4)
- `README.md` (apros gate: PASS, 0 failures)
- `verify_cross_family_gold_veins.py` (script SHA: `fb47ea13...e85d`)
- `verify_premise_reopen_checks.py` (script SHA: `ba3637b7...42ec`)
- `SHA256SUMS.txt` (verified with `sha256sum -c`)

## Verification gates (all PASS)
- apros gate `--dupes --strict` on all 3 MD files + PR body: **0 failures**
- 3-mode byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`) on both scripts: **PASS**
  - Script 1 stdout SHA: `19f982c8...beffa` (5,596 checks, unchanged from original)
  - Script 2 stdout SHA: `80a8557e...717d7b` (3,976 checks, changed from original `306828bb...` due to print label scrubbing)
  - 0 B stderr all modes, `PYCACHE=0`
- Hygiene scrub: 0 internal IDs, 0 model names, 0 paths, 0 em/en dashes, 0 Unicode arrows across all 6 files

## Refinements folded in
1. `[D, UU^T]=0` sufficient not necessary; exact N&S condition `a^2(c^2+d^2)/Delta^2 <= 1` and `d^2(a^2+b^2)/Delta^2 <= 1`; `rho(RD) <= 1` iff `-2 <= bc/Delta <= 0`
2. A-6: `65/16`, `1025/256` are `||R_k e_2||^2`; A-5: Cat map on `(Z/16)^2` is permutation (l^2 isometry); C-4: no-reciprocal-eigenvalue-pair qualification
3. Files renamed for public consumption (no internal prefixes)

## Cleanup
- `/tmp/ship_math0_dec31_reopens/` deleted after push
