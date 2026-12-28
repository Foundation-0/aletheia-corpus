# Task: Remediate Blinded-Audit Prose Blockers & Ship `SphereMap v4` Deliverable to `Moissanite-Labs/quant` (PR #85)

You are a meticulous build-in-public release engineer. The independent blinded audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/deliverable/` passed ALL technical checks (manifest 29/29, clean C++17 & Python benchmark reproduction across 480/480 matrices, tamper resistance, and Lean 4.37.1 23 zero-axiom theorems) and flagged ONLY three prose/path hygiene blockers in the markdown docs. Fix all blockers cleanly in an isolated PR copy and ship to **`Moissanite-Labs/quant`** under `experiments/spheremap-v4/`.

## Strict Shipping & Remediation Protocol
1. **READ-ONLY on source tree!** NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/deliverable/`.
2. **Isolated Workspace:**
   - Clone `https://github.com/Moissanite-Labs/quant.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr85_quant_spheremap_v4`.
   - Create branch `feat/spheremap-v4-nextgen` from `origin/main`.
   - Copy the full deliverable tree into `experiments/spheremap-v4/`.
   - Check if `Moissanite-Labs/quant` has an `experiments/README.md` index table (or CI index check workflow under `.github/workflows/`); if so, add the matching entry row for `experiments/spheremap-v4/`.
3. **Apply Exact Blinded-Audit Remediation in the PR Copy ONLY:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/AUDIT_FLASH_LOCAL41_VERDICT.md` carefully.
   - **Blocker 1 (`BENCHMARK.md:37-39` & `README.md:58`):** Remove ALL `sprint_dec24/...` internal workspace paths and the nonexistent `portal_dec26_openevidence_meridian/.venv_fulcrum` fallback venv path; replace the fallback venv instruction with clean public Python setup (`python3 -m venv .venv && .venv/bin/pip install numpy` or whatever standard reproducible setup `verify.sh` supports — verify `verify.sh` passes cleanly if touched).
   - **Blocker 2 (`POST_PAUSE_GPU_BENCH_SPEC.md:36,53`):** Remove or replace the two `.html` links so ZERO `.html` links exist anywhere in the copied tree.
   - **Advisory A (`results/lean.txt`):** If `results/lean.txt` contains a synthetic `"Fresh replay passed."` line not emitted by `leanchecker --fresh`, re-run `lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh -v SphereMap` in the copied tree and capture the exact genuine stdout/exit status (or update `results/lean.txt` cleanly without fabricating lines; remove `.lake/` build artifacts afterwards so `SHA256SUMS` contains ONLY tracked source/result files, ZERO `.lake/`, ZERO `__pycache__`, ZERO `.o`/binaries!).
   - **Global Hygiene Grep (MUST BE 0 MATCHES):** Run `grep -rnE "sprint_dec24|portal_dec|local41|LOCAL41|LPI-|EXP-Q|SOP-|CS-|Track S|/home/|\.html|Co-Authored-By" experiments/spheremap-v4/` — MUST return 0 matches!
   - **Strict `apros` Gate:** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on EVERY `.md` file in `experiments/spheremap-v4/` (MUST be `0 failures, 0 warnings` on every file).
   - **Re-verify Tests & Recompute `SHA256SUMS`:** Run `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 bash verify.sh` (using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if needed for numpy, and clean any build binaries/caches afterwards), recompute `SHA256SUMS` cleanly across all remaining tracked files in `experiments/spheremap-v4/`, and verify `sha256sum -c SHA256SUMS` is 100% OK.
4. **Commit & Archive Integrity Check:**
   - Stage with `git add -f experiments/spheremap-v4` (plus any `experiments/README.md` index update if applicable). Verify `git status --short` has zero `.lake/`, `__pycache__`, `.o`, or stray binaries.
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, clean subject: `Add SphereMap v4 mixed-precision and LUT-4 quantization benchmark with Lean proofs`).
   - Verify `git archive HEAD:experiments/spheremap-v4 | tar -x -C /tmp/pr85_check && (cd /tmp/pr85_check && sha256sum -c SHA256SUMS)` exits 0 (100% OK).
5. **PR Body (`apros` Strict Gate), Push & CI Watch:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Draft PR body to `/tmp/pr85_body.md` in Raz's voice (clear factual scope: synthetic 480-matrix benchmark beating SphereMap v3 by -27.3% mixed-4 / -22.3% LUT-4 at 4.25 bpw, byte-exact Python/C++17 across 307,200 weights, demolition smoothing guard 82/89, 23 zero-axiom Lean 4.37.1 theorems; production checkpoint perplexity remains untested; zero internal IDs, zero em dashes, zero `.html`, zero model/vendor/CLI names). End with the exact footer once:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr85_body.md --dupes --strict` (`0 failures, 0 warnings`).
   - Push `feat/spheremap-v4-nextgen` to `origin`, open PR via `gh pr create --repo Moissanite-Labs/quant --base main --head feat/spheremap-v4-nextgen --title "Add SphereMap v4 mixed-precision and LUT-4 quantization benchmark with Lean proofs" --body-file /tmp/pr85_body.md`.
   - Read back live PR body via `gh pr view <num> --repo Moissanite-Labs/quant --json body --jq .body > /tmp/pr85_live.md` and run `verify_apros_gate.py /tmp/pr85_live.md --dupes --strict` (`0 failures, 0 warnings`).
   - Watch CI via `gh pr checks <num> --repo Moissanite-Labs/quant --watch` (up to 4 min; fix any CI index/lint check cleanly if triggered).
6. **Clean Teardown & Receipt (`<= 35 lines`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr85_quant_spheremap_v4` (`chmod -R u+w` first) and `/tmp/pr85_*`.
   - Re-verify original source `SHA256SUMS` untouched (`29/29 OK`).
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local41_spheremap_v4_nextgen/NANO_SHIP_LOCAL41_RECEIPT.md`
