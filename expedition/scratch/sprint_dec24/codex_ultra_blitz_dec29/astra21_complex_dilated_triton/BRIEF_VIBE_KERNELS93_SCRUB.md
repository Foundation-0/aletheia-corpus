# Clean & Force-Push Moissanite-Labs/kernels#93 (Zero Host Paths, Zero Extraneous Dirs, 100% Portable Verification)

**Target PR:** `https://github.com/Moissanite-Labs/kernels/pull/93` (branch `feat/complex-spinor-dilated-scan`)
**Stage Dir (MUST use this, NEVER `/tmp`):** `$HOME/.cache/pr_stage/kernels93_scrub`
**Receipt to write:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra21_complex_dilated_triton/ASTRA21_KERNELS_PR_SHIP_RECEIPT.md` (overwrite cleanly)

## Why This Fix Is Mandatory
PR #93 (`ff232d4e`) accidentally committed:
1. Raw `*.log` and `*.run.json` files containing `/home/<user>` host paths, plus `home_sha256` entries referencing `/home/<user>` in `PREREGISTRATION.json` / `verify_astra21_audit.py`.
2. An extraneous top-level folder `studies/astra18_triton_lfm3_graph/` containing internal IDs (`ASTRA-18`).

## Exact Remediation Steps (Single Clean Commit — Zero Host Paths Even in Git History!)
1. **Clone `Moissanite-Labs/kernels`** into `$HOME/.cache/pr_stage/kernels93_scrub/kernels`, checkout `feat/complex-spinor-dilated-scan`, and reset softly onto `origin/main` (`git reset --soft origin/main`) so we replace the commit cleanly and leave ZERO `/home/<user>` strings in commit history after `git push --force-with-lease`!
2. **Remove ALL non-public/leaky/extraneous files:**
   - Delete `studies/astra18_triton_lfm3_graph/` completely.
   - Inside `studies/complex-spinor-dilated-scan/`, delete ALL `*.log`, `*.run.json`, `*.post_mib`, `guard.sh`, `RECEIPTS.sha256`, `preregister.py`, and `initial_numeric/` (or keep ONLY clean, self-contained portable data + code files!).
   - Keep the complete, self-contained scientific package inside `studies/complex-spinor-dilated-scan/`:
     * `README.md`, `REPORT.md`, `triton_complex_dilated_scan.py`, `experiment.py`, `numerical.py`, `NUM.json`, `CPU_REPLAY.json`, `E_WIKI.csv`, `E_OSC.csv`, `DECODE.csv`, `VERDICTS.json`, `scan_arrays.npz`, `PREREGISTRATION.json` (scrubbed of ANY `/home/` or `../astra18...` keys, keeping the sealed preregistration parameters, seeds, architectures, and kill gates intact; document the original sealed SHA-256 in `REPORT.md` as historical provenance if needed, without any host paths!), `verify_audit.py` (clean standalone portable verifier), `mutations.py`, and `SHA256SUMS`.
3. **Make `verify_audit.py` and `mutations.py` 100% Portable & Self-Contained:**
   - Update `verify_audit.py` (and `mutations.py`) so it verifies ALL mathematical/numerical/empirical gates strictly from the files inside `studies/complex-spinor-dilated-scan/` (zero references to `/home/`, zero references to `../astra18...`, zero missing external parquet/venv paths, zero bare `assert`s, zero internal IDs like `ASTRA-21`/`ASTRA-18`).
   - Specifically, `verify_audit.py` must verify:
     * Independent `2x2` real matrix + transpose + FIFO ring-buffer replay against `scan_arrays.npz`, `NUM.json`, and `CPU_REPLAY.json` (confirming `3.53e-7` forward, `4.36e-7` VJP, `3.34e-6` ring parity, `297` compiled variants with `0` spills and `0` shared bytes),
     * Exact recomputation of all WikiText-2 (`E_WIKI.csv`), `mod-32` oscillator (`E_OSC.csv`), and cached decode (`DECODE.csv`) paired margins and unrounded decisions against `VERDICTS.json`,
     * `SHA256SUMS` and internal consistency checks.
   - Ensure `mutations.py` runs >= 150 targeted negative-control mutations against `verify_audit.py` (csv, imaginary_sign, missing_conjugate, ring_off_by_one, verdict, preregistration, source) with `100%` kill rate (`0` survivors)!
4. **Hard Leak Gate (ZERO Tolerance):**
   - Run `git grep -in '/home/\|ASTRA-18\|ASTRA-21\|ASTRA-16\|LPI-\|SOP-\|EXP-Q\|codex\|claude\|opus\|gemini\|mistral\|vibe'` across the ENTIRE staged directory (both text files and JSONs — check `rg -a` on all non-`.npz` files!) and verify **EXACTLY 0 HITS**!
   - Also check `experiment.py`, `triton_complex_dilated_scan.py`, `numerical.py`, `verify_audit.py`, `mutations.py` for zero bare `assert`s (AST check) and zero `/home/` strings.
   - Update `README.md`, `REPORT.md`, and the PR body to reflect the clean portable layout (removing the "Documented exceptions" / host-path dependencies) and pass `verify_apros_gate.py --dupes --strict` with **`0` failures, `0` warnings** on `README.md`, `REPORT.md`, and `PR_BODY.md`!
5. **Re-Verify `3x R4` Parity, Force-Push Clean Single Commit, Update PR Body, Fresh-Clone Verify:**
   - Generate `SHA256SUMS` covering every file in `studies/complex-spinor-dilated-scan/` (excluding `SHA256SUMS`).
   - Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_audit.py` and `mutations.py` (CPU-only, `CUDA_VISIBLE_DEVICES=""`, using `$HOME/.venvs/aletheia-gpu/bin/python3` if numpy is needed).
   - Commit as a SINGLE clean commit on `origin/main` and push via standalone `git push --force-with-lease origin feat/complex-spinor-dilated-scan`.
   - Update PR #93 body via `gh pr edit 93 -R Moissanite-Labs/kernels --body-file PR_BODY.md` (ending with `Posted via an automated research workflow on behalf of ahrazzle.`), re-fetch live body via `gh pr view 93`, and verify `verify_apros_gate.py --dupes --strict` passes `0/0`.
   - Fresh-clone `feat/complex-spinor-dilated-scan` into `$HOME/.cache/pr_stage/kernels93_scrub/fresh_verify/`, verify:
     * `git log --oneline origin/main..HEAD` shows EXACTLY 1 clean commit,
     * `rg -n '/home/|ASTRA-' studies/complex-spinor-dilated-scan/` returns **0 hits**,
     * `sha256sum -c SHA256SUMS` passes 100%,
     * `3x R4` parity + `100%` mutation kill rate pass in the fresh clone!
6. **Cleanup & Overwrite Receipt:**
   - Delete `$HOME/.cache/pr_stage/kernels93_scrub/` completely and confirm deletion.
   - Write the updated `ASTRA21_KERNELS_PR_SHIP_RECEIPT.md` confirming 0 host paths, 0 internal IDs, 0 extraneous dirs, 1 clean commit SHA, fresh-clone `SHA256SUMS`, `3x R4` SHA-256, mutation kill count, and `apros 0/0`.
