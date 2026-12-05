# Brief: `council-halo-r10` — Blinded Multi-Arch Tier-P1 R10 Delta Pre-Spend Audit of `wc-opti @ 14df69e7` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit (`$0`, Read-Only, ZERO Live Modal/WC Calls!)
- Repo: `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 14df69e7d855b29983e89282dd9413929499db89`)
- Verify R9 closures (`P0-1` 3-tuple `credit_summary`, `P0-2` Gemma-4 `<turn|>`/`<|tool_response>` + `add_special_tokens=False`, `P1-1..5`: deleted `host_mock_no_workspace`, fail-closed `chat_template`, `_H4_CONFUSABLE_MAP` leakage hash, `_infer_is_benign`, public `enforce_public_modal_profile`, `38/38` real-signature/GPU-mock/watchdog tests) WITHOUT leaking prior audit verdicts into the clean external CLI snapshot/prompts!
- Verify `0` `halo-private` files committed to `wc-opti` git & `wc-showcase#1 @ c027fc8a` untouched.

## Mandatory Execution (`SOP-11` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only, `0` Live Modal/WC Calls):**
   - Confirm `wc-opti` HEAD == `14df69e7d855b29983e89282dd9413929499db89` (`dirty=0`) and `0` `halo-private` files in git.
   - Re-run `test_orthtriad_qsi_gate.py` (`26/26`) and `test_halo_coentry2_and_eval.py` (`12/12`) `3x -I -B`, `-I -O -B`, `-I -B -W error` (bit-exact parity, `0` bare `assert`s) + all 4 dry-runs (`coentry2-3h`, `flagship1-8h`, `smoke-eval`, `full-eval`) + Modal `1.7.0` offline load under `MODAL_PROFILE=ahraz-arifuddin` (and fail-closed on `mlabs`/unset).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/wc-opti --safety-scan`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Stage clean read-only snapshot at `$HOME/.cache/aletheia-snaps/halo_r10_audit/` containing the modified/added files from `wc-opti @ 14df69e7` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!).
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_R10_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_R10_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`CLEAR_FOR_LIVE_SPEND` / `BLOCK_SPEND`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
