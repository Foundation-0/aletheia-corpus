# Brief: `council-meta-p2-r2` — Blinded 2-Arch Pre-Spend R2 Audit (Meta Wave-2 Phase-2)

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first and follow ALL `SOP-11`, `H4`, Clean-Prompt, Snapshot, and `SOP-17` rules strictly.

## Absolute Constraints
- **`$0.00` live Meta API spend.** NEVER execute live HTTP calls against Meta API and NEVER read, open, copy, or print `$HOME/Documents/aletheia/setup/chabi/meta.txt` or any file under `chabi/`.
- **H4 (0 Claude):** Do NOT invoke Claude on this track. Use 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1 preferred: `hermes` w/ `deepseek-v4.1-flash-1017` + `vibe` w/ `mistral-large-4-0`; fallback `opencode-go` w/ `glm-5.3` or `qwen` w/ `qwen4-max` if needed).
- **Clean-Prompt Discipline:** ZERO model/vendor/tier/CLI names in the auditor prompt files; log CLI/model identities ONLY in the final audit report and `AUDIT_LOG.md`.
- **Single Snapshot Hygiene:** Stage a clean read-only snapshot under `$HOME/.cache/aletheia-snaps/meta_p2_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`, 0 secrets/keys/large Phase-1 outputs if unnecessary — include scripts, tests, receipts, staged Phase-2 manifests/SHA256SUMS, and R1 audit baseline). Clean up (`chmod -R u+w` + delete + `rmdir`) after verdict.
- **Context Discipline:** Keep your own context `<250K` (`rg -n` + `<=120L` slices; let external CLIs read full files inside the snapshot).

## Audit Scope & Baseline
1. **R1 Baseline:** `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R1_DEC05.md` (`sha256:006ab87d76bc4025f8ab8c4aec356e1ac3f48fe46...`)
2. **R2 Closure Receipt:** `$HOME/Projects/expedition/scratch/META_WAVE2_P2_R2_CLOSURE_RECEIPT.md` (`sha256:df0e76939374daa1256628afac207b0713288c3c9af94804100ca363e380052d`)
3. **Target Artifacts (verify exact paths & SHA-256s from R2 closure receipt):**
   - `run_meta_wave2.py` (`db62bd43bbd8f8380a0db03d860a6d4d1001678ac62374aebb08e9cdb282468c`)
   - `test_meta_wave2.py` (`2a3a97861545e9a788a402a5328611a094fb562171b1b4387784d01a0dcace8c`)
   - Phase-2 preparation receipt (`8e355405...`) and `staged_phase2/` (`SHA256SUMS`, `17/17`, `$55.902401 <= $56 <= $58` hard cap inside `~$62.852681` remaining balance expiring `2026-12-09 15:00 PST`)
   - Phase-1 integrity check: confirm Phase-1 `staged/` (`14/14`, `b8292476...`) & `state.json` (`df27436d...`) were NOT mutated.

## Independent Verification Required
1. Independently verify `3x -I -B`, `-I -O -B`, and `-I -B -W error` runs of `test_meta_wave2.py` (`39/39 PASS`, `0 B` stderr, `PYCACHE=0`) and `sha256sum -c` on `staged_phase2/SHA256SUMS` (`17/17 OK`) and Phase-1 `staged/SHA256SUMS` (`14/14 OK`) — strictly offline (`$0.00` spend).
2. Instruct BOTH independent external auditors to adversarially check:
   - Full closure of R1 `P1-1`, `P1-2`, `P1-3` and `P2-1..P2-9` (no vacuous guards, no bypass paths, no resume/retry double-billing, no silent `5xx` re-dispatch, no missing 3-family canary gate or revocation gap).
   - Hard spend safety (`--phase2-canary <= $1.00`, full Phase-2 worst-case `<= $58.00` hard cap, exact `Fraction` accounting, `2.0896x` BPE calibration, `0600` tombstone/state hygiene).
   - Offline Lean `4.36.0` + `leanchecker --fresh` anti-triviality/axiom-whitelist (`ALLOWED_LEAN_AXIOMS`) verification soundness, skeleton dedup against Phase-1 verified outputs, and zero secret/ToS leakage (Phase-2 outputs remain strictly private/local, NEVER uploaded public to HF).
   - Any newly introduced `P0`/`P1`/`P2` bugs or regressions in R2 edits.

## Deliverables
1. Save blinded R2 report to `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R2_DEC05.md` with exact verdict:
   - `CLEAR_FOR_LIVE_SPEND (0 P0 | 0 P1 | <N> P2)` OR `HOLD_LIVE_SPEND (<P0> P0 | <P1> P1 | <P2> P2)` with exact file/line evidence.
2. Append concise verdict entry + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
3. Verify snapshot directory is deleted and `PYCACHE=0`.
4. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` containing verdict, P0/P1/P2 counts, auditor families/RCs, report path + SHA-256, and call `swarm_wait` in the same turn.
