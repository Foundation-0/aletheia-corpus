# Brief: `@fix-q129-3c` — Remediate R1 `P1-1` (Strict C2 Disjoint Split) & `P2-1..9` in `Track S261 / EXP-Q129 Arm 3C` (**SOLE GPU WORKER!**)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (and `AGENTS.md` Rules 3, 11, 20 / `K-06`).

## Target & R1 Audit Report
- Target directory: `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily/`
- Blinded R1 Report (`qwen / qwen4-max`, `NEEDS-FIX`: `P0=0 | P1=1 | P2=9`): `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM3C_R1.md` (`sha256:0b943b69...`).
- **CRITICAL SEALED-ANCHOR GUARD:** NEVER touch `../PREREG_Q129.md` (`6bde60c6`), `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b`), or `arm1..3b` / `arm3d` / `arm4*`!

## Required Remediations (Read `AUDIT_S261_Q129_ARM3C_R1.md` in `<=120L` slices and close ALL 10 findings!)
1. **`P1-1` (Blocking — C2 Cross-Family Corpus Train/Test Split Disjointness):**
   - In Arm 3C C2 (`Gemma-4-E2B` <-> `Qwen2.5-1.5B`), the prior corpus split only checked namespaced `entity_key`, leaking Test countries (`France/Italy/Spain/Germany`), `light`, `tall/clean`, and 25 targets into Train!
   - Enforce **strict global surface + normalized entity + normalized target-token disjointness** between Train and Test (zero shared entities, zero shared surface stems, zero shared target answers across ALL task templates!), with an automated hard fail-closed disjointness assertion (`assert_strict_disjointness`) + dedicated R5 negative test confirming any leaked entity/surface/target causes immediate rejection!
   - Re-run C2 live on GPU (`Gemma-4-E2B` <-> `Qwen2.5-1.5B`) under the strict disjoint split so ALL C2 numbers (`sR` vs `W_lin` vs `P_obl`, `LT` vs `FP` self-swap & zero-shot graft KL/Top-1, `mKNN` vs causal swappability) are 100% leak-free and newly measured! (Keep C1's already-verified 4-fold nested-CV `tr_eap` finding intact and re-verified!)
2. **All `9` `P2` Findings (`P2-1`..`P2-9`):**
   - Read every `P2-1..9` from `AUDIT_S261_Q129_ARM3C_R1.md` and close ALL of them — including:
     - Wrapping live GPU execution via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds <N>` (if `MemAvailable` is temporarily `7-11 GiB` due to host `agy`, check `free -h` and use safe RSS `<2.3 GiB`/proc staged extraction like `arm3d_whitened_platos_key/`! Verify `host_resource_guard.py` usage per `AUDIT_S261_Q129_ARM3C_R1.md`!).
     - Fixing `P_obl` rank `k < m` (never `k = m = 256` degenerate!).
     - Using NW-HAC + CBB/MBB + block-permutation autocorrelation-adjusted p-values for `mKNN` depth curves (never raw i.i.d. `p`!).
     - `0700` private `mkdtemp` staging cleaned post-run, 20 Hz NVML telemetry (`NvmlEnergyMonitor` `Lock` + `not thread.is_alive()` pre-`nvmlShutdown()`), `nvidia-smi < 50 MiB` post-exit, `memory_allocated() == 0`, strict JSON + R5 controls!

## Hard Host & Verification Gates (`K-06` — You Are the SOLE GPU Worker!)
1. Follow `1-Pass GPU` (`profiles/probe.md`): run `--cpu-selftest` & `--torch-selftest` FIRST before touching live BF16 GPU weights; keep RSS `<2.3 GiB`/proc; `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`; release GPU cleanly (`nvidia-smi < 50 MiB` post-exit).
2. Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) verifier `--check --test` -> bit-identical PASS + ALL R5 controls PASS (including new R5 for strict C2 disjointness!).
3. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> MUST PASS (`0` findings).
4. Zero weights/`.npy`/`.pt`/`__pycache__`/`/tmp` leftovers; update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and append `verification/AUDIT_LOG.md`.
5. Close cleanly (`SOP-17`): `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` with exact post-fix C1 & leak-free C2 numbers, all `P1-1`+`P2-1..9` closed, `3x -I` hash, `nvidia-smi` post-exit, `audit-check PASS`, key SHAs) + `swarm_wait` in the same final turn.
