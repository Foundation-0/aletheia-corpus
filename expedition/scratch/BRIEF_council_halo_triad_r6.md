# Assignment: HALO OrthTriad + Meta Dec-9 R6 Final Delta Audit (Pareto Tier-P1 Panel!)

## Scope & Target Commits
- **Repo 1 (`wc-opti`):** `$HOME/Projects/expedition/repos/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 8d25020bc64500dbb36b47966b73f497e9164245`)
- **Repo 2 (`wc-spec`):** `$HOME/Projects/expedition/repos/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ d3b9e217d9fba4c797492b6e604fed70993ede76`)
- **R6 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R6_RECEIPT.md` (`sha256: 350753ec...`)
- **Prior R5 Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R5_DEC05.md` (`2/2 P1 + 4/4 P2` to confirm closed; R5 external auditors already scored `0|0|1` & `0|0|0`!).

## Hard Rules (`SOP-11`, `H4`, Pareto Model DB, `$0.00` Audit Only!)
1. **ZERO LIVE SPEND (`$0.00`)**, **0 `chabi/*` reads/prints/commits**, **`wc-showcase#1` untouched**.
2. **Pareto Tier-P1 Panel (`H4` 0-Claude):** Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task delta_audit --domain rl_ml --count 2 --json` to pick the optimal non-Claude 2-arch Tier-P1 panel (0 Claude `H4`, 0 `opencode-go`, 0 `grok`; clean neutral prompts with ZERO model/vendor/CLI names!).
3. **Single Ephemeral Snapshot:** Stage ONLY changed/relevant `wc-opti` + `wc-spec` files into `$HOME/.cache/aletheia-snaps/halo_triad_r6_audit/` (NEVER copy `chabi/*`). Verify `P1-1` (`b"\n".join` + O(N) `%`-comment-aware stream scan blocking `7/7` `% stream\n` repros), `P1-2` (`30s` throttle, 3-strike, `$28` delta vs `$500` pool, Meta key order), `P2-1..4`, zero regressions. Delete post-verdict (`SNAP_GONE=1`).
4. **Independent Host CPU/Lean Checks (`$0`):** Verify `10/10` `3x -I`, `unittest`, `pytest`, `6/6` `halo.cli --dry_run RC=0`, `38/38 []` Lean `--check`, `audit-check --safety-scan --include-host-hygiene PASS`, and clean git status.
5. **Verdict, Report & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R6_DEC05.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Verdict: **`CLEAR_FOR_LIVE_SPEND`** ONLY IF `P0 == 0` AND `P1 == 0` across BOTH auditors + host checks; else **`BLOCK_SPEND`**.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `CLEAR_FOR_LIVE_SPEND` or `BLOCK_SPEND`, `P0|P1|P2` per auditor, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
