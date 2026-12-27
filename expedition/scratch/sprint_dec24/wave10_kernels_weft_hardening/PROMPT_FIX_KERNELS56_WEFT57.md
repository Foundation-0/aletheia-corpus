You are a systems & verification engineer (`CUDA_VISIBLE_DEVICES=""`, do NOT touch the GPU) closing the exact remaining defects identified by our ARM64 peer reviewer (`orda-aska`) on TWO open PRs:
1. `Moissanite-Labs/kernels#56` (`studies/wd-csd-v6`) — see `gh api repos/Moissanite-Labs/kernels/issues/comments/8109107016 --jq .body`
2. `Moissanite-Labs/weft-loom#57` (`studies/exact-q-zonotope-verifier`) — see `gh api repos/Moissanite-Labs/weft-loom/issues/comments/8109107477 --jq .body`

Work ONLY in clean temporary clones `/tmp/fix_kernels_56` and `/tmp/fix_weft_57` (delete both before exiting; ZERO bloat in `$HOME/Projects/expedition`).
Every GitHub comment MUST pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0`) pre-post AND on live read-back, with ZERO em-dashes, ZERO internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`), ZERO `/home/` paths, and NEVER duplicate the `> Automated posting by agentic team with human oversight.` footer if already present on the thread!

### Fix 1: `Moissanite-Labs/kernels#56` (`studies/wd-csd-v6`)
Read comment `8109107016` completely and close ALL three open items:
1. **D5 (`bind_v6_decode` around `:935-955`):** enforce strict dtype, stride/contiguity, device, and buffer-aliasing checks (reject `uint8` ids, `int8`/`uint8` counts, strided/transposed or `int32` `out`, and aliased `m_buf`/`z_buf` or `counts`/`poison` with explicit errors / poison handling — NEVER silently produce wrong outputs with `poison=0`!).
2. **D6 (`test_v6_cpu.py` around `:99-110`):** kill ALL 34 surviving behavior-changing mutants (especially the 6 core-math mutants: bound width/midpoint/half-width signs, gather scale, softmax weight, INT4 high nibble) by adding non-degenerate asymmetric key/value/query test cases and exact reference comparisons where every sign/nibble/scale mutation is guaranteed to fail!
3. **Premature log (`test_v6_cpu.py:111`):** move `"guards=pass mutation=pass workspace=pass"` so it is printed ONLY AFTER all guard, mutation, and workspace checks have actually passed!
4. Run full CPU test suite + `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`), check `0` bare `assert`s, reseal `SHA256SUMS` (`sha256sum -c` 100% OK), commit & push to PR #56's branch, and post a crisp `apros 0/0` reply on `Moissanite-Labs/kernels#56` (pre-post & live read-back `0/0`).

### Fix 2: `Moissanite-Labs/weft-loom#57` (`studies/exact-q-zonotope-verifier`)
Read comment `8109107477` completely and close ALL four open items:
1. **F8 cross-expression / multi-branch condensation:** eliminate the `9/14,174` false `[0, 0]` violations across two-branch expressions cleanly (e.g., fresh generator IDs allocated from a monotonic/shared counter or explicit context/tracker so condensing separate branches NEVER collides on generator indices, plus fail-closed check if mismatched contexts are combined!).
2. **Constructor regression (`:851, :859-863`):** fix type/value validation order (`isinstance(s, bool)` check BEFORE `int(s)`!), fix `step_scale_q=-1` at `L7` so `verify_dory_52_layer_stack` runs cleanly without uncaught `ValueError`, and ensure valid `condense(x) - x` and `(x - x) + x` succeed cleanly with sound non-tightened bounds!
3. **Digest / payload gap in `check.sh`:** include the stream claim, diff bound, step scale, and pinned stdout SHA-256 inside `check.sh` so widening stream to `[-200, 200]` or printing `max_q15_16=1.00` FAILS verification!
4. **Guard mutants (`23/69` surviving, incl. `6` reopening partial-condensation/propagation F8):** add exact regression & negative-control tests killing all surviving guard mutants!
5. Run `check.sh` + `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`), check `0` bare `assert`s, reseal `SHA256SUMS` (`sha256sum -c` 100% OK), commit & push to PR #57's branch, and post a crisp `apros 0/0` reply on `Moissanite-Labs/weft-loom#57` (pre-post & live read-back `0/0`).

### Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave10_kernels_weft_hardening/FINDINGS.md` (`<= 28` lines) with pushed commit SHAs, `SHA256SUMS` + `3x R4` hashes, mutant kill counts, live comment URLs, and live `apros 0/0` confirmations. Clean up `/tmp/fix_kernels_56` and `/tmp/fix_weft_57`.
