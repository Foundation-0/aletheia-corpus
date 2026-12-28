# Task: Remediate Blinded-Audit Point-6 Hygiene Items & Ship Exact MatMul Circuits + Bronze Dial Scheduler Deliverable to `Moissanite-Labs/kernels` (PR #89)

You are a meticulous build-in-public release engineer. The independent blinded audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_compute_multipliers_matmul_dial/deliverable/` passed ALL 5 technical, reproduction, tamper, Lean, and honesty gates (`76/76` SHA256SUMS, all 14 circuits independently Brent-verified, 32-bank stride-13/XOR zero-replay verified, 18 offline CUDA assemblies zero spills, Lean 4.37.1 `Circuits`/`Dial`/`Parity` fresh replay PASS) and flagged ONLY three clean hygiene items in Point 6. Fix all three cleanly in an isolated PR copy and ship to **`Moissanite-Labs/kernels`** under `experiments/exact-matmul-circuits-bronze-dial/`.

## Strict Shipping & Remediation Protocol
1. **READ-ONLY on source tree!** NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_compute_multipliers_matmul_dial/deliverable/`.
2. **Isolated Workspace:**
   - Clone `https://github.com/Moissanite-Labs/kernels.git` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr89_kernels_matmul_dial`.
   - Create branch `feat/exact-matmul-circuits-bronze-dial` from `origin/main`.
   - Copy the full deliverable tree into `experiments/exact-matmul-circuits-bronze-dial/`.
   - Check if `Moissanite-Labs/kernels` has an `experiments/README.md` or `.github/workflows/` index check; if so, add the matching entry row cleanly.
3. **Apply ALL Three Point-6 Blinded-Audit Fixes in the PR Copy ONLY:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_compute_multipliers_matmul_dial/AUDIT_FLASH_LOCAL44_VERDICT.md` carefully.
   - **Fix (a):** Remove the internal workspace path at `SOURCES.md:42` (`scratch/sprint_dec24/...` -> replace with clean public reference/description, keeping exact SHA-256 and licenses).
   - **Fix (b):** Rename ALL `LOCAL44` / `local44` / `sprint_dec24` slug-derived macro prefixes, shader kernel names, `HARDWARE.md:97` references, and Lean package name in `lakefile.toml` / `lake-manifest.json` cleanly to `MATMUL_DIAL` / `matmul_dial` (update any references across `src/`, `lean/`, `scripts/`, `docs/` consistently!).
   - **Fix (c):** Replace ALL `.html` URLs in markdown files with plain-text documentation references (ZERO `.html` links anywhere in the copied tree!).
   - **Re-Verify Full Build + Lean After Renaming:** In the copied tree, run `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 bash verify.sh` (confirm C++17 tests, Brent checks, and Lean `lake build --wfail` + `leanchecker --fresh` for `Circuits`, `Dial`, `Parity` ALL PASS exit 0!), then clean any `.lake/`, build binaries, `.o`, and `__pycache__`!
   - **Global Hygiene Grep (MUST BE 0 MATCHES):** Run `grep -rniE "sprint_dec|local44|LPI-|EXP-Q|SOP-|CS-|Track S|/home/|\.html|Co-Authored-By" experiments/exact-matmul-circuits-bronze-dial/` — MUST return 0 matches!
   - **Strict `apros` Gate:** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on EVERY `.md` file in `experiments/exact-matmul-circuits-bronze-dial/` (`0 failures, 0 warnings`).
   - **Recompute `SHA256SUMS`** across all remaining tracked files in `experiments/exact-matmul-circuits-bronze-dial/` and verify `sha256sum -c SHA256SUMS` is 100% OK.
4. **Commit & Archive Integrity Check:**
   - Stage with `git add -f experiments/exact-matmul-circuits-bronze-dial` (plus any index file update if required). Verify zero `.lake/`, `__pycache__`, `.o`, or stray binaries.
   - Commit with author/committer `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, clean subject: `Add exact bilinear matrix multiplication circuits and two-buffer tile scheduler with Lean proofs`).
   - Verify `git archive HEAD:experiments/exact-matmul-circuits-bronze-dial | tar -x -C /tmp/pr89_check && (cd /tmp/pr89_check && sha256sum -c SHA256SUMS)` exits 0 (100% OK).
5. **PR Body (`apros` Strict Gate), Push & CI Watch:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Draft PR body to `/tmp/pr89_body.md` in Raz's voice summarizing exact verified scope: 14 exact bilinear circuits verified on every basis triple (`4x4` over `F_2` reduced to `177` XORs from `178` on the released maps, plus `169`/`166`, `3x3` int `23/55`, `4x4` int `49/155`, symmetric `32/152`, `32/121`, `30/186`), mod-4 lifting obstruction in Lean `Parity`, 32-bank two-buffer tile scheduler with zero read/write bank replays for stride-13 and XOR layouts across all 5 shapes x 2 packings (`1,830` cycles vs `3,622` linear), `18/18` offline CUDA assemblies with zero register spills, and Lean 4.37.1 `Init`-only `Circuits`, `Dial`, `Parity` (`leanchecker --fresh` PASS); honestly state no GPU hardware timing was run and mobile shader path is uncompiled; zero internal IDs, zero em dashes, zero `.html`, zero model/vendor/CLI names. End with the exact footer line once:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr89_body.md --dupes --strict` (`0 failures, 0 warnings`).
   - Push branch `feat/exact-matmul-circuits-bronze-dial` to `origin`, open PR via `gh pr create --repo Moissanite-Labs/kernels --base main --head feat/exact-matmul-circuits-bronze-dial --title "Add exact bilinear matrix multiplication circuits and two-buffer tile scheduler with Lean proofs" --body-file /tmp/pr89_body.md`.
   - Read back live PR body via `gh pr view <num> --repo Moissanite-Labs/kernels --json body --jq .body > /tmp/pr89_live.md` and verify `verify_apros_gate.py /tmp/pr89_live.md --dupes --strict` (`0 failures, 0 warnings`).
   - Watch CI via `gh pr checks <num> --repo Moissanite-Labs/kernels --watch` (up to 4 min; fix any CI index/lint check cleanly if triggered).
6. **Clean Teardown & Receipt (`<= 35 lines`):**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr89_kernels_matmul_dial` (`chmod -R u+w` first) and `/tmp/pr89_*`.
   - Re-verify original source `SHA256SUMS` untouched (`76/76 OK`).
   - Write receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local44_compute_multipliers_matmul_dial/NANO_SHIP_LOCAL44_RECEIPT.md`
