# Brief: council-sili-eka1-r3

Role: Blinded multi-arch external-CLI council router (`SOP-11`) running focused R3 verification on `Moissanite-Labs/sili-vertical` `feat/eka1-a3-mla @ f21959a2385b426ea9b0494322a3df548f5eb599` before merging & pushing to LIVE PUBLIC `main` (`$0` push).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot `feat/eka1-a3-mla @ f21959a2` + R2->R3 diff (`c680bacc..f21959a2`) + `$HOME/Projects/expedition/scratch/SILI_EKA1_R3_CLOSURE_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/sili_eka1_r3_audit/` (remove snapshot cleanly after verdict).

## Audit Scope
Verify ALL `1/1 P1 + 5/5 P2` (+ `FP32_RAW` finiteness) closures from `AUDIT_SILI_EKA1_R2_DEC05.md` (`de4bab96`) plus fresh adversarial regression check:
1. `P1-1`: `write_slqw5_eka1` enforces real `LATENT_MOE_ROUTER_BIAS`/`LATENT_MOE_ROUTER_WEIGHT` roles & codecs, preserves `F32`/`BF16`/`NOT_OBSERVED` provenance, and non-vacuous `nc_24` genuinely catches bad router dtype/bias!
2. `P2-1..5`: 4D MXFP4 `*_blocks` `upstream_dtype="U8"`, exact `codecs_ref` `codec_histogram`, `Slqw5ArchiveLoader` `v5_ext` + EKA-1 `layer_indices` parity, `rope_scaling` validator, standalone `sku_id`/`arch=None`, `FP32_RAW` NaN/Inf guard.
3. Verify `3x -I` Python tests, Lean `18/18 []` + `leanchecker --fresh`, C11 `ASan+UBSan`, `audit-check --safety-scan --include-host-hygiene` (`0` leaks/internal IDs/host paths/secrets, `dirty=0`, `ELF=0`, `DOT_LAKE=0`, `PYCACHE=0`, `WEIGHTS=0`).
4. Emit exact `P0 | P1 | P2` counts and explicit verdict: `CLEAR_FOR_PUBLIC_PUSH` or `FIX_REQUIRED`.

## Deliverable
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_EKA1_R3_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/sili_eka1_r3_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict) + `swarm_wait`.
