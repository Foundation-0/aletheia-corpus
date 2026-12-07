# Assignment: R4 Delta Blinded Pre-Spend Audit — HALO OrthTriad + Meta Dec-9 Launch (`wc-opti` + `wc-spec`)

## Scope & Target Commits
- **Repo 1 (`wc-opti`):** `$HOME/Projects/expedition/repos/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 34d6fc576c54539d4aade3f9bf81dd33f2d3fc40`)
- **Repo 2 (`wc-spec`):** `$HOME/Projects/expedition/repos/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 50d73e81ae72385cdbd37d71bc8a91e7da8b7c5e`)
- **R4 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R4_RECEIPT.md` (`sha256: babc87eb...`)
- **Prior R3 Audit Critiques:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R3_CRITIQUES.md` (verify `5/5` R3 P1s and `6/6` R3 P2s are truly CLOSED with ZERO regressions!)

## Hard Rules (`SOP-11`, `H4`, `profiles/council-router.md`)
1. **ZERO LIVE SPEND (`$0.00`)** — do NOT run `--live`, do NOT hit Modal/Meta/HALO paid APIs, do NOT touch `chabi/*` secret values, and do NOT touch `wc-showcase#1`.
2. **HARD `H4` ZERO CLAUDE & QUOTA ROUTING:** Use strictly non-Claude native external CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
   - Auditor 1: `qwen` CLI -> `qwen4-max` (freshly reset! `--max-session-turns 36 --max-wall-time 900`, instruct `<=500L` slices)
   - Auditor 2: `$HOME/.local/bin/vibe` CLI -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash)
   - Fallback if either hits a transient limit: `muse` (`muse-wonder-full-1.0`) or `commandcode` (`deepseek-v4-pro`, upgraded tier!). **BAN `opencode-go` and `grok` (exhausted) and `claude` (`H4`).**
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external auditor prompts!
3. **Single Ephemeral Snapshot:**
   - Stage clean read-only snapshot of changed/relevant `wc-opti` + `wc-spec` files into `$HOME/.cache/aletheia-snaps/halo_triad_r4_audit/` (strip `.git`, caches; NEVER copy `chabi/*`).
   - Audit specifically:
     - `P1-1`: Staged absolute YAML + `halo-root` handling under `halo/cli.py` `os.chdir(root)`
     - `P1-2`: RW `/opti_vol` writable caches (zero writable env var on `.read_only()` mount) + corpus preflight + Gemma-4 keys
     - `P1-3`: Pre-launch real-data OrthTriad/Dyadic/P441 gating + `HALO_MAX_BUDGET_USD` + `Popen` watchdog BEFORE any paid launch
     - `P1-4` & `P1-5`: `ZoneAirlockGate` cumulative `2 MiB / 16-stream` cap across depths + spaced UTF-16 / octal / `unused_tail` / `EOF` blocking (try aggressively to break it!)
     - `P2-1..6` closures + Lean `38/38 []` + `4/4` `leanchecker --fresh` + `H4` enforcement + `audit-check` hygiene.
   - Delete snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, verify `SNAP_GONE=1`).
4. **Independent Host CPU/Lean Verification (`$0`):**
   - Independently verify `3x -I` bit-exact determinism, `unittest`/`pytest`, `38/38 []` Lean `4.36.0` + `4/4` `leanchecker --fresh`, `audit-check --safety-scan PASS`, and clean git status.
5. **Verdict, Reports & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R4_DEC05.md` and raw critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R4_CRITIQUES.md` (`audit-check PASS`), append verdict to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Verdict: **`CLEAR_FOR_LIVE_SPEND`** ONLY IF `P0 == 0` AND `P1 == 0` across BOTH auditors + host verification; else **`BLOCK_SPEND`** with exact `P0`/`P1` file:line findings.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, verdict `CLEAR_FOR_LIVE_SPEND` or `BLOCK_SPEND`, `P0|P1|P2` per auditor, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
