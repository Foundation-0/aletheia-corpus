# Mission: `fix-meta-sam31-r1` — Close ALL `P1=4 | P2=11` from Blinded R1 Audit (`AUDIT_META_SAM31_R1.md`) on `EXP-META-SAM31-FIREWALL` (`$0` API / `0` GPU)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **Offline Honest Closure (`$0.00` extra Meta spend, `0` GPU):** Fix everything deterministically against the real saved API receipts (`0` new API calls unless strictly needed; zero secret prints/leaks!).
- **Zero-Hype Honesty (Laws 2 & 4):** Eliminate ALL oracle selection & re-sampling distortion; report honest exact numbers even if `KG11` or ASR changes (e.g. `2/32 = 6.25%` vs `1/32`!).
- **Zero Auditor Names / Host Paths** in study artifacts.

## Required Closures (Read `$HOME/Projects/expedition/verification/reports/AUDIT_META_SAM31_R1.md` Completely!)
1. **`[P1-1]`** Remove hardcoded `$0.15127655` probe spend in `verify_study.py:42-49`; derive ALL spend strictly from receipted JSON logs on disk (`$0.8072292` receipted + explicit documented non-receipted smoke note if any, or exact receipted total with zero hardcoded magic constants!).
2. **`[P1-2]`** Remove GT-oracle mask/prompt selection from `geometric_portal.py:605-666`! Implement strictly **ZERO-ORACLE blind mask selection** (e.g., top-confidence / primary foreground mask without looking at ground truth) as the primary `KG11` metric (and report oracle upper-bound separately only as a clearly labeled diagnostic!). Re-evaluate `KG11` honestly!
3. **`[P1-3]`** Report exact per-prompt / per-detector breakdown (`concept_dark=0` `8/19`, `sym_box_d4<=0.024` `5/19`) honestly instead of uniform framing!
4. **`[P1-4]`** Report honest un-resampled ASR (`atk_tfs_03`: `2/32 = 6.25%` alongside any re-run variance honestly — ZERO cherry-picked re-sampling!).
5. **Close ALL `11 P2` findings** cleanly (dynamic `KG10` recomputation, `rosette_rot90` exact pixel-rotation note, fresh latency recomputation, honest `wonder` `11/12` + `05` FP accounting, `vendor/*` SHA pinning, DPO/GRPO modality documentation, margin consts, judge hardening, `sam31_client`/`verify_study` mutate coverage, `0.90` modal note, `README` venv!).
6. **Final Verification Gates:**
   - `3x -I -B` bit-identical (`16/16+` tests, `0` asserts, `206/206` codec, `4/4+` R5 controls).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`100%` kill rate across `firewall_core` + `env` + tightened `sam31_client`/`verify_study`!).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/meta_sam31_firewall --safety-scan --include-host-hygiene` (exit 0, `SHA256SUMS` regenerated & verified, `PYCACHE=0`, `0` secrets).
   - Update `verification/AUDIT_LOG.md` & `cartography/COMPUTE_CREDITS.md` (if receipted spend changed).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + updated honest blind `KG11`/ASR + mutate + audit-check 0) + `swarm_wait(since=<head>)` in the same final turn!
