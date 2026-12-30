# Brief: Push-Only Final Verification & PR Ship for Binary Deletion Covering (`Foundation-0/math0`)

## Context — Almost Everything Is Already Built!
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_deletion_covering_bd`

The previous worker hit turn limit RIGHT as it was about to stage the PR. ALREADY DONE on disk:
- `lean_clean/DeletionCovering.lean` (8.3 KB), `lean_clean/Axioms.lean`, `lean_clean/lakefile.lean`, `lean_clean/lean-toolchain` (Lean 4.37.1 pure-`Init`), ALREADY BUILT (`lean_clean/.lake/build/lib/lean/DeletionCovering.olean`).
- `search/exact_mn_fc.c`, `search/anneal_n8.c`, `search/dc_analysis.py`, `search/greedy_cover.py` — exact results **`M(2..7) = 2, 2, 6, 10, 16, 24`** and **`35 <= M(8) <= 44`** (`01101000011110111000100001010101011110100110`, ratio `11/8`).
- `QWEN4_DELETION_COVERING_REPORT.md` and `README_draft.md`.

## HARD RULES (ZERO EXCEPTIONS)
1. **NEVER run `leanchecker --help` or `leanchecker --version`** (known 15+ GiB RAM leak in Lean 4.37.1). Always invoke `flock "$HOME/.cache/aletheia-pools/lean.lock" timeout 240 lake env "$HOME/.local/bin/leanchecker" --fresh <Module>`.
2. **READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before finalizing `README.md` or the PR body. Gate EVERY public prose file (`README.md`, staged PR body, and re-fetched live PR body) with:
   `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` -> MUST print `0 failure(s), 0 warning(s)`.
   Zero em dashes, zero `@`-mentions, zero internal IDs (`QWEN4-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `EXP-Q*`, `Track *`), zero `/home/<user>` paths, zero model/vendor/CLI names. End the PR body with `Posted via an automated research workflow on behalf of ahrazzle.`.
3. **Host Guard (`K-06`):** Check `MemAvailable >= 10 GiB` and `nvidia-smi` GPU idle (`< 200 MiB`) before running Lean (`lake build` / `leanchecker`); serialize Lean with `flock "$HOME/.cache/aletheia-pools/lean.lock"`.
4. **Stage strictly under `$HOME/.cache/pr_stage/math0_deletion_covering/`** (NEVER `/tmp`), and remove BOTH `$HOME/.cache/pr_stage/math0_deletion_covering*` AND stale `$HOME/.cache/pr_stage/math0_binary_deletion_covering` once fresh-clone verification passes.
5. **No `WEIGHTS` or compiled binaries in git:** Do NOT commit `.lake/`, compiled C binaries (`exact_mn_fc`, `anneal_n8`), or `__pycache__`. Commit only clean source files (`.lean`, `lakefile.lean`, `lean-toolchain`, `.py`, `.c`, `README.md`, `SHA256SUMS`).

## Exact Checklist (Execute Briskly — Target < 8 Minutes!)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and check `lean_clean/DeletionCovering.lean`, `lean_clean/Axioms.lean`, `QWEN4_DELETION_COVERING_REPORT.md`, and `README_draft.md`.
2. Ensure an independent stdlib-only zero-float exact Python verifier (`verify_deletion_covering.py`, zero bare `assert`s, raises `RuntimeError` on mismatch, verifies every $n \in \{2..7\}$ witness + lower bound certificates/structure + $n=8$ length-44 witness covering all $2^8=256$ length-8 binary strings as subsequences + adversarial negative mutations) runs cleanly in 3× R4 modes:
   - `python3 -I -B verify_deletion_covering.py`
   - `python3 -I -O -B verify_deletion_covering.py`
   - `python3 -I -B -W error verify_deletion_covering.py`
   Confirm byte-identical stdout SHA-256 across all 3 runs and 0-byte stderr on all 3 runs.
3. Verify `lean_clean` axioms (`#print axioms` shows ONLY standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, zero `sorryAx` / `Lean.ofReduceBool`) and `leanchecker --fresh DeletionCovering` RC=0 (check if already logged; run once under `flock` if needed).
4. Clone `Foundation-0/math0` (`git clone --depth 1 https://github.com/Foundation-0/math0.git "$HOME/.cache/pr_stage/math0_deletion_covering"`), create branch `feat/binary-deletion-covering-m8`, populate `studies/binary-deletion-covering/` with:
   - `README.md` (honest Law-4 `N0`/`N1` scope: exact $M(2..7)=2,2,6,10,16,24$, lower bound $M(8) \ge 35$ & new witness $M(8) \le 44$, open gap $[35, 44]$, `apros --dupes --strict` `0/0`)
   - `verify_deletion_covering.py`
   - `c_search/exact_mn_fc.c` and `c_search/anneal_n8.c` (clean C source only, no binaries)
   - `lean/DeletionCovering.lean`, `lean/Axioms.lean`, `lean/lakefile.lean`, `lean/lean-toolchain`
   - `SHA256SUMS` (covering all files in `studies/binary-deletion-covering/` except `SHA256SUMS` itself)
5. Commit, push branch, and open PR on `Foundation-0/math0` via `gh pr create` with an `apros 0/0`-gated PR body.
6. Re-fetch live PR body via `gh pr view <num> -R Foundation-0/math0 --json body --jq .body` and confirm `verify_apros_gate.py --dupes --strict` returns `0 failure(s), 0 warning(s)`.
7. Fresh-clone verification into `$HOME/.cache/pr_stage/math0_deletion_covering_verify`:
   - `sha256sum -c SHA256SUMS` (100% OK)
   - 3× R4 Python verifier byte-identical + 0-byte stderr
   - Under `flock "$HOME/.cache/aletheia-pools/lean.lock"`: `lake build` (RC=0, zero warnings) + `timeout 240 lake env "$HOME/.local/bin/leanchecker" --fresh DeletionCovering` (RC=0)
8. Delete `$HOME/.cache/pr_stage/math0_deletion_covering`, `$HOME/.cache/pr_stage/math0_deletion_covering_verify`, and `$HOME/.cache/pr_stage/math0_binary_deletion_covering`.
9. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_deletion_covering_bd/MATH0_DELETION_COVERING_PR_RECEIPT.md` with PR URL, commit SHA, R4 SHA-256, `leanchecker --fresh` RC=0 + elapsed seconds, `SHA256SUMS` count, `apros 0/0` live PR body proof, and staging cleanup verification.
