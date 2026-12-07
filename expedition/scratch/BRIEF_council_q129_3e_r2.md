# Brief: `council-q129-3e-r2` — Blinded External R2 Verification of `Arm 3E` (`arm3e_simplex_polymer`)

## Mandate
Run a blinded independent external-CLI **Round 2 (R2)** verification of `track-s261-transverse-interpretability/arm3e_simplex_polymer/` after `fix-q129-3e` closed all `15/15` R1 findings (`P1-1..4`, `P2-1..11`) from `verification/reports/AUDIT_S261_Q129_ARM3E_R1.md` (`22ce2f78`) and completed a fresh 10-stage guarded live GPU rerun.

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.

## Strict Rules (`SOP-11` / `H4` / `SOP-20`)
- **HARD NO-CLAUDE (`H4`):** Primary external CLI: **`qwen` / `qwen4-max`** (`--max-session-turns 48 --max-wall-time 900`, instruct `<=500L` read slices). Fallback if quota/error: **`opencode` / `opencode-go/glm-5.3`**. Run strictly via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`.
- **CPU-only:** `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`. Do NOT touch local GPU or mutate `arm3e_simplex_polymer/` source/artifacts!
- **ZERO model/vendor/tier/CLI names inside the blinded prompt** (only record provenance in the final report header + `AUDIT_LOG.md`).
- **Single Snapshot Hygiene:** Copy ONLY `arm3e_simplex_polymer/` + `verification/reports/AUDIT_S261_Q129_ARM3E_R1.md` (clean read-only snapshot, excluding `__pycache__`/`.pyc`) into `$HOME/.cache/aletheia-snaps/arm3e_audit/` (`chmod -R u+w` any prior dir first). After the verdict is written, `chmod -R u+w` and remove `$HOME/.cache/aletheia-snaps/arm3e_audit/` + `rmdir` cleanly!
- **Context cap (`SOP-20`):** Do NOT inline large files in `@council-q129-3e-r2` (use `rg -n` / `<=120L` slices; let the external CLI inspect the full snapshot tree).

## R2 Verification Checklist (for the Blinded External Verifier)
1. **Verify Closure of ALL 15/15 R1 Findings (`P1-1..4` & `P2-1..11`):**
   - `P1-1`: Live `P(\n)` ablation at `l_cross` actually runs live models (no mismatch/fallback mask); `live_helpers=0/3` matches exact logs/JSON.
   - `P1-2`: `n=0` `c->r` fallback & `periodic=N/A` live-evaluated (`Block-H4` `r_sub`-vs-prose `delta=+0.0893`, `p=0.0005 < 0.05` but `< 0.10` → `siligemma_delta=False`, zero hardcoded `False`).
   - `P1-3`: Un-preregistered `or self_2x2_ok` waiver removed; strict-AND `partial=4/4` enforced.
   - `P1-4`: Gemma-4 proportional `512.0` RoPE norm matches exact Gemma-4 RoPE (`max_err=5.96e-8`, zero `128.0` confounder); `SiliGemma V2` vs `Had.16.3` (`peak_drop 0.0878 vs 0.0430`, `2.04x` lower) verified mathematically & empirically.
   - `P2-1..11`: All 11 minor issues verified closed + `37/37` R5 domain-valid controls, strict JSON/AST/verifier parity, `11/11` anchors untouched, K-06 memory/NVML telemetry (`max_VRAM=4.473`, `max_RSS=2.491`, `post_exit=2.0 MiB`).
2. **Fresh Adversarial Hunt:** Check for ANY newly introduced `P0`/`P1`/`P2` regressions (AST bypasses, R5 tautologies, JSON strictness, `STAGE1_VERDICT.json` ↔ `STAGE1_REPORT.md` ↔ `PREREG` hash/number parity, hidden scope creep, or unverified claims).
3. **Require Explicit Structured Verdict:** `PASS` / `NEEDS-FIX` / `FAIL` + exact counts `X P0 | Y P1 | Z P2` + table of `P1-1..4` and `P2-1..11` closure statuses + any new findings.

## Outputs & Gates
- Write the full report to `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3E_R2.md` (with `sha256sum` + exact CLI/model provenance header + R2 verdict + full findings).
- Append a concise R2 entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3E_R2.md" --safety-scan --include-host-hygiene` (must PASS `0` findings!).
- Delete `$HOME/.cache/aletheia-snaps/arm3e_audit/` cleanly.
- Post a `<=8`-line / `<=1,500 B` `[done]` message to `@coordinator` with verdict (`PASS`/`NEEDS-FIX`), `P0/P1/P2` counts, closure count (`15/15`), report path + SHA-256, and call `swarm_wait` in the same final turn!
