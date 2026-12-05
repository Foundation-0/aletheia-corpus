# Assignment: HALO OrthTriad + Meta Dec-9 R7 Final Delta Audit (Pareto Tier-P1 Panel!)

## Scope & Target Commits
- **Repo 1 (`wc-opti`):** `$HOME/Projects/expedition/repos/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ b584848eadc6ea3a02f64f797787c8ecf9f68253`)
- **Repo 2 (`wc-spec`):** `$HOME/Projects/expedition/repos/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 9d4545ec73c72c1c857d6196fffc82a9e7ecf6a7`)
- **R7 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R7_RECEIPT.md` (`sha256: 1b7c542d...`)
- **Prior R6 Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R6_DEC05.md` (`2/2 P1 + 5/5 P2` to confirm closed; `0` P0!).

## Hard Rules (`SOP-11`, `H4`, Pareto Model DB, `$0.00` Audit Only!)
1. **ZERO LIVE SPEND (`$0.00`)**, **0 `chabi/*` reads/prints/commits**, **`wc-showcase#1` untouched**.
2. **Pareto Tier-P1 Panel (`H4` 0-Claude):** Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json` (0 Claude `H4`, 0 `opencode-go`, 0 `grok`; clean neutral prompts with ZERO model/vendor/CLI names!).
3. **Single Ephemeral Snapshot:** Stage ONLY changed/relevant `wc-opti` + `wc-spec` files + `halo_client.py` into `$HOME/.cache/aletheia-snaps/halo_triad_r7_audit/` (NEVER copy `chabi/*`). Verify `P1-1` (`paren_depth > 0` + lossless `outer_raw`, `8/8` repros blocked, benign literal string clears), `P1-2` (`HaloClient` fail-closed `LLM|` rejection `0` HTTP + strict White Circle vs Meta domain isolation), `P2-1..5`, zero regressions. Delete post-verdict (`SNAP_GONE=1`).
4. **Independent Host CPU/Lean Checks (`$0`):** Verify `10/10` `3x -I`, `unittest`, `pytest`, `6/6` `halo.cli --dry_run RC=0`, `38/38 []` Lean `--check`, `halo_client 10/10`, `audit-check --safety-scan --include-host-hygiene PASS`, and clean git status.
5. **Verdict, Report & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R7_DEC05.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Verdict: **`CLEAR_FOR_LIVE_SPEND`** ONLY IF `P0 == 0` AND `P1 == 0` across BOTH auditors + host checks; else **`BLOCK_SPEND`**.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `CLEAR_FOR_LIVE_SPEND` or `BLOCK_SPEND`, `P0|P1|P2` per auditor, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
