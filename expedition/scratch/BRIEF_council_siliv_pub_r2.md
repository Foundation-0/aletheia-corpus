# Brief: `council-siliv-pub-r2` — Blinded Multi-Arch Tier-P1 R2 Pre-Public-Flip Audit of `Moissanite-Labs/sili-vertical` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit (`$0`, Read-Only, DO NOT Flip Public!)
- Repo: `$HOME/Projects/expedition/repos/sili-vertical` branch **`release/public-clean @ 6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d`** (`1` orphan commit, `0` parents, `24` files; confirm remote is still `isPrivate: true`!).
- Issue `#1` & Repo Description Draft: `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md` (`2811e3a2`).
- Prep Receipt: `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUB_PREP_RECEIPT.md` (`ccc06fb7`).
- Verify R1 closures (`P1-1` full 201L Apache-2.0 `LICENSE`, `P1-2` stripped `PRE-AUDIT`/`TEAM-OPEN`/evasion comment, `P1-3` aligned `README.md` license wording, `P1-4` clean `ISSUE1.md` + `k_fwht64` memory figures, `P1-5` fail-closed `_checked_greedy_argmax`/`_checked_moe_router_topk`/`_checked_block_topk` + `16` neg controls, plus `7` closed `P2`s) WITHOUT leaking prior audit verdicts into the clean external CLI snapshot/prompts!

## Mandatory Execution (`SOP-11` + `SOP-14` + `SOP-24` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only, `0` Remote Mutations):**
   - Confirm `git -C $HOME/Projects/expedition/repos/sili-vertical rev-parse release/public-clean` == `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` and `1` commit / `0` parents.
   - Verify `git log release/public-clean -p` + `SILI_VERTICAL_PUBLIC_ISSUE1.md` = `0` internal IDs, `0` private `ahrazzle/*-v2` repos, `0` host paths, `0` secrets, `ELF=0 WEIGHTS=0 PYCACHE=0 CRLF=0`.
   - Re-verify `audit-check --safety-scan --include-host-hygiene` on clean `git archive` export + `ISSUE1.md`, plus Lean `4.36.0` `17/17 []` + `leanchecker --fresh RC=0`, `3x -I` bit-exact, and `--dry-run-all --namespace M-Labs 11/11 PASS`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Export `release/public-clean @ 6cc10d20` via `git archive` + copy `SILI_VERTICAL_PUBLIC_ISSUE1.md` into clean read-only snapshot `$HOME/.cache/aletheia-snaps/siliv_pub_r2_audit/` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!).
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_VERTICAL_PUB_R2_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIV_PUB_R2_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`CLEAR_FOR_PUBLIC_FLIP` / `BLOCK_PUBLIC_FLIP`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
