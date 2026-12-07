# Brief: `council-metaw2-r4` — Blinded Multi-Arch Tier-P1 R4 Delta Audit of Meta Wave-2 `--mode chat` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit
- Directory: `$HOME/Projects/expedition/scratch/meta_wave2_synth/`
  - `run_meta_wave2.py` (`c7dba372`) — focus specifically on the `--mode chat` (`POST /v1/chat/completions`) delta added atop R3-cleared `715059e9`!
  - `test_meta_wave2.py` (`602ab673`)
  - `staged/SHA256SUMS` (`b922e506`, `14/14 OK`), `staged/state.json` (`520366d2`)
  - Receipt: `$HOME/Projects/expedition/scratch/META_WAVE2_CHAT_PIVOT_RECEIPT.md` (`78b17393`)
- **DO NOT RUN `--live`!** `$0` host verification + blinded external CLI audit only.

## Mandatory Execution (`SOP-11` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only, `0` `--live`, `0` `chabi/*`):**
   - Verify SHA-256 of `run_meta_wave2.py` (`c7dba372`), `test_meta_wave2.py` (`602ab673`), and `sha256sum -c staged/SHA256SUMS` (`14/14`).
   - Run `test_meta_wave2.py` `3x -I -B` (confirm `22/22` bit-exact SHA-256, `t10_lc=True`, `t18_lc=True`) + `--mode chat --dry-run` (`$26.969704 <= $28.00`, `5,604` rows) + `--mode chat --only-shard track_b_ember_stem_p1 --max-rows 5 --dry-run` (`$0.005571`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/meta_wave2_synth --safety-scan --include-host-hygiene`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Stage clean read-only snapshot at `$HOME/.cache/aletheia-snaps/metaw2_r4_audit/` containing `run_meta_wave2.py`, `test_meta_wave2.py`, `staged/SHA256SUMS`, `staged/state.json` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!).
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Audit focus (pre-live-spend adversarial review of `--mode chat`):
     - Thread-safety & concurrency races (`ThreadPoolExecutor` shared budget lock, reservation accounting before dispatch, reconciliation on exception/timeout/ambiguous-200, cross-mode spend, crash mid-write of `results_chat/<shard>.jsonl` / `ledger.json` / `state.json`).
     - Resume idempotency (`shard|idx|cid` canonical key, partial/corrupted trailing JSONL line recovery on crash, zero double-spend on restart).
     - HTTP error handling (`429`/`5xx` bounded backoff + `Retry-After` parsing/bounds, immediate `0`-retry halt on `400/401/403/404`, socket timeout, secret redaction in exception strings/logs).
     - Output-to-verifier fidelity: ensuring `--mode chat` outputs feed cleanly into the Track A verifier and Track B Lean `4.36.0` `leanchecker --fresh` Victory Auditor without bypassing row-index keying or duplicate-ID checks.
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R4_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_WAVE2_R4_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`CLEAR_FOR_LIVE_SPEND` / `BLOCK_SPEND`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait` in the same final turn.
