# Brief: `council-pcwsc-v2-r2` (Blinded 2-Arch H4 R2 Pre-Spend Audit — `EXP-PC-WSC-V2.1-CLOUD`, `Qwen/Qwen3.5-9B` + `google/gemma-4-E4B-it`)

## Mission
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` and run the **R2 blinded 2-architecture strict-H4 pre-spend audit** of `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/` (`$0.00` live spend, **ZERO Modal runs/deployments**, ZERO edits to the study dir!).

## Strict Rules (H4 + Erlang K-06)
- **STRICT H4 (ZERO CLAUDE):** Never invoke Claude (`claude -p` or any Claude route).
- Route to **2 independent non-Claude architectures** via `scripts/ext_worker_run.py`:
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`, 0 bash)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO, `--max-wall-time 600`; fallback `devin` `swe-2-1-*` RO `--config` only if `hermes` fails).
- Stage a single read-only snapshot under `$HOME/.cache/aletheia-snaps/pcwsc_v2_r2_audit/` (`PYTHONDONTWRITEBYTECODE=1`, ZERO model/vendor/tier/CLI names inside the prompt given to external CLIs, clean up `SNAP_GONE=1` before finishing!).
- **Erlang K-06:** Run any host `leanchecker` checks strictly 1 process at a time!

## R2 Verification Focus
Verify clean closure of **ALL 3 P0s and ALL 9 P1s** from `AUDIT_PCWSC_V2_CLOUD_PRESPEND_DEC06.md` (`2d9ab574`) + `PREREG_AMENDMENT_V2_1`:
1. **`P0-1` (Runtime Feasibility & 0 Drops):** Confirm GPU-batched activations + blocked GPU EF + zero silent grid drops for `Qwen/Qwen3.5-9B` + `google/gemma-4-E4B-it` (`555.5s <= 900s`, `~$0.77`, `0` legacy `Qwen2.5`).
2. **`P0-2` (Zero Hardcoded/Tautological Certs):** Confirm zero hardcoded `cone_bound`/budget/`eps` patches and non-tautological Lean refutation when thresholds fail.
3. **`P0-3` (Real Multi-Second NVML Decode + Prefill `KG-CLOUD-5`):** Confirm cuBLAS warmup + chunked logits + prefill vs `>=5s` decode with `50ms` NVML polling (`>=30` samples).
4. **`P1-1..9`:** Fail-closed `modal --profile ahraz-arifuddin app list`, signed H4 + frontier allowlist, Gemma-4/Qwen3.5 discovery + crash-proof `try/finally` spend receipt, `KG-4`/`KG-5`, HF/SafeTensors `pcwsc compile` + standalone Lake + default live `verify`, full `weights_sha256`, true `rank=8` cone, dynamic `down_proj`+attn, and all 7 AST/Lean bypass closures (`17/17` R5).
5. **Host Parity (`$0.00`):** Verify `SHA256SUMS 47/47`, `3x -I` oracle + `17/17x3` R5 + `live --check` (sequential `4/4` `leanchecker --fresh RC=0`, `--static RC=1`), `--cpu-selftest`, `modal --profile ahraz-arifuddin app list == []`, `PYCACHE=0`/`0 .lake/`, `audit-check PASS`. Independently repro any claimed P0/P1 in `/tmp`!

## Deliverables & Mandatory Final Turn (`SOP-17`)
- Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V2_CLOUD_R2_DEC06.md` and critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_V2_R2_CRITIQUES.md`.
- Append entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Verdict MUST be `CLEAR_FOR_LIVE_SPEND (0|0)` or `HOLD (P0: X | P1: Y | P2: Z)`.
- End FINAL turn with `post_message` (`<=8L`, `<=1,500 B`, `[done]`, verdict, panel breakdown, report+critique paths + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
