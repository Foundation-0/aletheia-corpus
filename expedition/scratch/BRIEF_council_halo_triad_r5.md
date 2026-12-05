# Assignment: R5 Delta Blinded Pre-Spend Audit (Pareto Tier-P1 Panel!) — HALO OrthTriad + Meta Dec-9 Launch

## Scope & Target Commits
- **Repo 1 (`wc-opti`):** `$HOME/Projects/expedition/repos/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 1b47eb9f350eb9c13412f139bf7a8f44a5aaf0a0`)
- **Repo 2 (`wc-spec`):** `$HOME/Projects/expedition/repos/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 933cfab0bcf999ff89f13d6fedbe87600c27bd2c`)
- **R5 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R5_RECEIPT.md` (`sha256: 6da9855e...`)
- **Prior R4 Audit Critiques:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R4_CRITIQUES.md` (verify `5/5` R4 P1s and `6/6` R4 P2s are truly CLOSED with ZERO regressions!)

## Hard Rules (`SOP-11`, `H4`, Pareto Quota Efficiency, `profiles/council-router.md`)
1. **ZERO LIVE SPEND (`$0.00`)** — do NOT run `--live`, do NOT hit Modal/Meta/HALO paid APIs, do NOT touch `chabi/*` secret values, and do NOT touch `wc-showcase#1`.
2. **PARETO MODEL SELECTION (`H4` 0-Claude, 0 `opencode-go`, 0 `grok`):**
   - Because this is a tight R5 delta audit (R1-R4 already audited the full codebase), **DO NOT waste heavy Tier-P2 frontier (`deepseek-v4-pro`, `qwen4-max`, `muse-wonder-full-1.0`) unless an ambiguity arises!**
   - Select a crisp **2-arch Tier-P1 high-Pareto panel** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     - Auditor 1: `hermes` or `commandcode` (upgraded tier; off-peak) -> **`deepseek-v4.1-flash-1017`** (or `glm-5.3` on `commandcode` if peak DS hours!)
     - Auditor 2: `$HOME/.local/bin/vibe` -> **`mistral-large-4-0`** (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash) OR `muse` -> **`wonder-1.0`** (different CLI + different family from Auditor 1!).
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external auditor prompts!
3. **Single Ephemeral Snapshot:**
   - Stage clean read-only snapshot of changed/relevant `wc-opti` + `wc-spec` files into `$HOME/.cache/aletheia-snaps/halo_triad_r5_audit/` (strip `.git`, caches; NEVER copy `chabi/*`).
   - Verify specifically ALL 5 R4 P1 closures (`P1-1` RO snapshot + cold RW download `HF_HUB_OFFLINE=0`, `P1-2` plain uncompressed PDF stream fail-closed, `P1-3` non-UTF-8 hex fail-closed, `P1-4` linear $O(N)$ `bytes.find` stream scan `0.18 ms`, `P1-5` `try/finally` `start_new_session`+`killpg` reap on probe `RuntimeError`) + `P2-1..6` + zero regressions!
   - Delete snapshot completely post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, verify `SNAP_GONE=1`).
4. **Independent Host CPU/Lean Verification (`$0`):**
   - Independently verify `3x -I` determinism, `unittest`/`pytest`, `6/6` `halo.cli --dry_run RC=0`, `38/38 []` Lean `--check`, `audit-check --safety-scan PASS`, and clean git status.
5. **Verdict, Reports & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R5_DEC05.md` and raw critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R5_CRITIQUES.md` (`audit-check PASS`), append verdict to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Verdict: **`CLEAR_FOR_LIVE_SPEND`** ONLY IF `P0 == 0` AND `P1 == 0` across BOTH auditors + host verification; else **`BLOCK_SPEND`** with exact `P0`/`P1` file:line findings.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `CLEAR_FOR_LIVE_SPEND` or `BLOCK_SPEND`, `P0|P1|P2` per auditor, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
