# Brief: `council-metaw2-r5` — Blinded Multi-Arch Tier-P1 R5 Delta Pre-Spend Audit of Meta Wave-2 `--mode chat` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit (`$0`, Read-Only, ZERO `--live` Calls!)
- Directory: `$HOME/Projects/expedition/scratch/meta_wave2_synth/`
  - `run_meta_wave2.py` (`5180b3b7`)
  - `test_meta_wave2.py` (`26d0e885`)
  - `staged/SHA256SUMS` (`b922e506`, `14/14 OK`)
  - Receipt: `$HOME/Projects/expedition/scratch/META_WAVE2_CHAT_PIVOT_RECEIPT.md` (`000d48c9`)
- Verify R4 closures (`P0-1` `HTTPException`/`IncompleteRead` tombstone, `P1-1` `ambiguous_rows[shard|idx|cid]` deduplicated union / zero double-POST / single worst-case billing, `P1-2` `partial_canary` isolation from `verified_outputs/`, `P2-1/2/6/7`) WITHOUT leaking prior audit verdicts into the clean external CLI snapshot/prompts!

## Mandatory Execution (`SOP-11` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only, `0` `--live`, `0` `chabi/*`):**
   - Verify SHA-256 of `run_meta_wave2.py` (`5180b3b7`), `test_meta_wave2.py` (`26d0e885`), and `sha256sum -c staged/SHA256SUMS` (`14/14 OK`).
   - Run `test_meta_wave2.py` `3x -I -B` (`25/25`, bit-exact `4aae6f50`, `t23..t25` loopback reproducers + live `leanchecker --fresh`) + `--mode chat --dry-run` (`5,604` rows, `$26.969704 <= $28.00`; 5-row canary `$0.005571`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/meta_wave2_synth --safety-scan --include-host-hygiene`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Stage clean read-only snapshot at `$HOME/.cache/aletheia-snaps/metaw2_r5_audit/` containing `run_meta_wave2.py`, `test_meta_wave2.py`, `staged/SHA256SUMS`, `staged/state.json` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!).
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R5_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_WAVE2_R5_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`CLEAR_FOR_LIVE_SPEND` / `BLOCK_SPEND`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
