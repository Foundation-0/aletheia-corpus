You are an engineering worker closing the exact final micro-items raised by our cross-silicon ARM64 peer reviewer (`orda-aska`) on TWO open PRs in `Foundation-0/silic0n`: PR #14 and PR #12.

IMPORTANT:
- Work in clean temporary clones under `/tmp/fix_silic0n_pr14` and `/tmp/fix_silic0n_pr12` (leave ZERO bloat in `$HOME/Projects/expedition`, delete `/tmp/fix_silic0n_*` before finishing).
- Do NOT touch the GPU (`CUDA_VISIBLE_DEVICES=""` is set).
- Run `git push` and `gh` commands cleanly; never skip tests or leave unverified edits.
- Every GitHub reply MUST pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0`) BOTH pre-post AND on live read-back, with ZERO em-dashes, ZERO internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`), ZERO `/home/` paths, and check whether our team footer `> Automated posting by agentic team with human oversight.` is already present on that PR thread before adding (NEVER duplicate the footer!).

### Fix 1: `Foundation-0/silic0n#14` (wording-only N1 & N2; ZERO RTL changes!)
1. Inspect `gh api repos/Foundation-0/silic0n/issues/comments/8109108543 --jq .body` to read the exact N1 & N2 wording notes.
2. Clone `Foundation-0/silic0n` and checkout PR #14's exact head branch (`gh pr view 14 -R Foundation-0/silic0n --json headRefName,headRefOid`).
3. Apply ONLY the exact wording fixes (ZERO changes to any `.sv` RTL or netlist files!):
   - **N1** (`README.md`, `FINDINGS.md`, `THEOREMS.md`): state explicitly the required hypotheses (`lambda > 0` and `D <= 1 + 2*lambda`) wherever the 6-of-27 win claim is stated.
   - **N2** (`verify_codec_faults.py` U3 text/docstring & `README.md`): note accurately that word loss can also happen via a clean consumer-rejection race (citing the reproduced case width-40 pulse seed 1013 byte 0xe2 wire 3 t0=979, 9/19,968 runs), not solely stuck-wire hold.
4. Re-seal `SHA256SUMS`, verify `sha256sum -c SHA256SUMS` 100%, run full `3x R4` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on the verification suite (`0` bare asserts, byte-identical output), verify `verify_apros_gate.py` on any edited markdown prose if needed, commit & push to the PR #14 branch, and post a crisp `apros 0/0` closing comment on `Foundation-0/silic0n#14` (remember: thread ALREADY has our footer, so DO NOT duplicate it!).

### Fix 2: `Foundation-0/silic0n#12` (`studies/tfp6-s8-weight-to-wire` input validation + negative control + README Python version)
1. Inspect `gh api repos/Foundation-0/silic0n/issues/comments/8109107959 --jq .body` to read every single one of the 13 malformed-input cases, the negative-control count bug (`:477`), and the `README.md:56` Python 3.10+ note.
2. Clone `Foundation-0/silic0n` and checkout PR #12's exact head branch (`gh pr view 12 -R Foundation-0/silic0n --json headRefName,headRefOid`).
3. Fix ALL items cleanly with explicit `ValueError`/`TypeError` guards (ZERO bare `assert`s!):
   - `optimize_embedding`: reject `lam_opt` NaN, `+-inf`, negative, non-int/float/bool (match exact expected type/domain rigorously; remember `isinstance(True, int)` in Python — reject `bool` explicitly!); reject invalid word counts/widths (e.g. 64 words at width 8 incl. `0x05`, 68 S8 words at width 9 or 64, verify exact S8 codebook membership and width!); reject dict histograms containing NaN, `+-inf`, bool, or negative values; reject invalid `boundary` strings such as `"no"` (allowlist only valid boundary modes!).
   - Fix the negative-control count (`:477`) so it passes 68 words instead of 65 as required.
   - Update `README.md:56` to accurately state Python 3.10+ (for `int.bit_count`).
   - Add regression tests inside the verifier testing ALL 13 malformed cases + the 68-word negative control, verifying every single one raises the expected exception cleanly!
4. Re-seal `SHA256SUMS`, run `sha256sum -c SHA256SUMS`, run full `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`), check `0` bare `assert`s, verify all physics/math outputs remain unchanged, commit & push to PR #12's branch, and post a crisp `apros 0/0` comment on `Foundation-0/silic0n#12` (check for existing footer first, verify pre-post AND live read-back `0/0`).

### Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave10_silic0n_hardening/FINDINGS.md` (<= 25 lines) with both pushed commit SHAs, `SHA256SUMS` + `3x R4` hashes, regression test counts, live comment URLs, and live `apros 0/0` confirmations. Clean up `/tmp/fix_silic0n_*`.
