# Brief: `council-meta-p2b-r5` (Final Delta R5 Blinded 2-Arch H4 Pre-Spend Clearance — Meta Wave-2 Phase-2b)

## Mission
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` and run the **final R5 delta-focused blinded 2-architecture strict-H4 pre-spend audit** of Meta Wave-2 Phase-2b (exact paths in `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_FIX_R4_RECEIPT.md`, bounded `<=80L` slice; **`$0.00` live spend, ZERO key reads, ZERO edits to runner/tests/A1/`staged_phase2b/`**!).

## Strict Rules (H4 + Erlang K-06)
- **STRICT H4 (ZERO CLAUDE):** Route ONLY to 2 independent non-Claude architectures via `scripts/ext_worker_run.py`:
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`, 0 bash)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO, `--max-wall-time 600`; fallback `devin` `swe-2-1-*` RO `--config` only if `hermes` fails).
- Stage a single read-only snapshot under `$HOME/.cache/aletheia-snaps/meta_p2b_r5_audit/` (include `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, and manifest/summary JSONs — NEVER copy `chabi/*` or `0600` raw API outputs!). Zero model/vendor/tier/CLI names inside the external-CLI prompt! Clean up snapshot (`SNAP_GONE=1`) before finishing.
- **Erlang K-06:** Run host `leanchecker` strictly 1 proc at a time!

## R5 Verification Focus (Delta + Full Safety Invariants)
Verify clean closure of **R4 `P1-1R4` + `P1-2R4` + `P2-1R4..6R4`** with ZERO new regressions:
1. **`P1-1R4`:** Confirm partial canary / `--max-rows` failure sets `partial_verification_failed` (NOT bricking `output_dir`), invalidates canary receipt pre-key-read until a fresh canary passes, blocks anti-shrink (`40->5`, `5->2`), and supports clean offline re-verify + fresh-shard canary -> `--wave-mode auto` recovery.
2. **`P1-2R4`:** Confirm `staged_phase2b/chat_dryrun_manifest.json` (`7e2840bd`) has `files_checked=30`, `max_expected_plus_wave_worst_case_usd=33.072301`, updated wave keys, and `25/25 SHA256SUMS` (`22b08521`) & `phase2b_manifest.json` (`95180812`) intact.
3. **`P2-1R4..6R4`:** Confirm verified SHA req + dirty downgrade, canary A1 dedup preserve, `SHARD_KEY_SET` check, fail-closed A1 `verified_outputs`, `--max-rows` A1 dedup, and `test_08` assertions.
4. **Host Parity (`$0.00`):** Verify `run_meta_wave2_p2b.py` (`c424af3f`), `test_meta_wave2_p2b.py` (`2d5849ca`), `run_meta_wave2.py` (`89125640`), sequential live `leanchecker --fresh` `11/11 PASS`, `3x -I` test + dry-run parity, `0` overlap vs `14,404` prior rows (`17,280` P2b), `NON600=0`, `PYCACHE=0`, `audit-check PASS`. Independently repro any claimed P0/P1 in `/tmp`!

## Deliverables & Mandatory Final Turn (`SOP-17`)
- Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_R5_DEC06.md` and raw critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_R5_CRITIQUES.md`.
- Append entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Verdict MUST be `CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD (P0: X | P1: Y | P2: Z)`.
- End FINAL turn with `post_message` (`<=8L`, `<=1,500 B`, `[done]`, verdict, panel breakdown, report+critique paths + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
