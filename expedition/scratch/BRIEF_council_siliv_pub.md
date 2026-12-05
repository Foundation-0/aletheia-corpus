# Brief: `council-siliv-pub` — Blinded Multi-Arch Tier-P1 Pre-Public-Flip Audit of `Moissanite-Labs/sili-vertical` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit (`$0`, Read-Only, DO NOT Flip Public!)
- Repo: `$HOME/Projects/expedition/repos/sili-vertical` branch **`release/public-clean @ 83dcb551718d3b688d6ef1f8558ef195d3477a19`** (`1` commit, `24` files; confirm remote is still `isPrivate: true`!).
- Issue `#1` & Repo Description Draft: `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md` (`b69f76fe`).
- Prep Receipt: `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUB_PREP_RECEIPT.md` (`e1131337`).

## Mandatory Execution (`SOP-11` + `SOP-14` + `SOP-24` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only, `0` Remote Mutations):**
   - Confirm `git -C $HOME/Projects/expedition/repos/sili-vertical rev-parse release/public-clean` == `83dcb551718d3b688d6ef1f8558ef195d3477a19` and confirm `git log release/public-clean --oneline` has **exactly 1 commit** (zero ancestral internal commit history!).
   - Scan `git log release/public-clean -p` + `SILI_VERTICAL_PUBLIC_ISSUE1.md` for ANY internal IDs (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`, `#4xxx`, `feat/track2b`, `chabi`, `[REDACTED_SECRET:unix_home_path]`, private `ahrazzle/*-v2` repo names, secrets/tokens, `ELF`, `WEIGHTS`, `PYCACHE`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check` on a clean `git archive` export of `release/public-clean` (with `--safety-scan --include-host-hygiene`) + verify `README.md` links & Lean `4.36.0` `17/17 []` + `leanchecker --fresh` + `3x -I` bit-exact.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Export `release/public-clean @ 83dcb551` via `git archive` + copy `SILI_VERTICAL_PUBLIC_ISSUE1.md` into clean read-only snapshot `$HOME/.cache/aletheia-snaps/siliv_pub_audit/` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!).
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Adversarial pre-public-release audit focus:
     - Zero leaks (internal IDs, private repo names, host paths, credentials, internal swarm/board refs, unverified claims).
     - `README.md` & `SILI_VERTICAL_PUBLIC_ISSUE1.md` accuracy vs actual code/Lean proofs/SASS counts (honest scope/oracle attribution, no broken links, no overstated benchmarks, natural technical voice without stock hype).
     - Code/Lean/C11/CUDA soundness & license hygiene (valid LICENSE, proper upstream attributions, `0` copied proprietary code, `0` bare `assert`s or unsafe file handling).
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_VERTICAL_PUB_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIV_PUB_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`CLEAR_FOR_PUBLIC_FLIP` / `BLOCK_PUBLIC_FLIP`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
