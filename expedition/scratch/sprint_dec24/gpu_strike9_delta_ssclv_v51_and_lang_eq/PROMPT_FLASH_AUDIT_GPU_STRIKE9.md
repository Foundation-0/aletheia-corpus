You are an independent blinded systems, CUDA, and empirical ML auditor. Do NOT speculate about author identity.

EXECUTION RULE (CRITICAL — READ FIRST):
- NEVER call `self.wait` or sleep/poll background processes!
- Run EVERY verification command synchronously inside consolidated bash commands (`&&` / `;`), completing cleanly in ~3–4 minutes!
- STRICT GPU RULE: DO NOT USE THE GPU! Always set `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`. This is a CPU-only audit of the sealed deliverable, source code, CUDA syntax/flags, telemetry integrity, and CPU replay!
- NEVER write `__pycache__/` or temp files into the source deliverable directory! Copy the deliverable to `/tmp/audit_g9_sandbox` (`cp -a`) for all verification runs, and delete `/tmp/audit_g9_sandbox` before finishing.

TARGET DELIVERABLE TO AUDIT (READ-ONLY SOURCE):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/deliverable/`
(Also cross-check against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/GPU_STRIKE9_RECEIPT.md` for consistency only — do NOT cite internal receipt names inside public files.)

PRIMARY OUTPUTS TO WRITE:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/AUDIT_FLASH_GPU_STRIKE9_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/SOP27_WHY_PEEL_GPU_STRIKE9.md`

PERFORM ALL 7 BLINDED AUDIT GATES RIGOROUSLY:
1. **Gate 1 (Manifest, Size, Weights=0, Hygiene & `apros`):**
   - In source deliverable, run `sha256sum -c SHA256SUMS` (must be `112/112 OK`).
   - Verify total size (`~10.9 MiB`), ZERO model weights (`*.pt`, `*.pth`, `*.bin`, `*.safetensors`, `*.gguf`, `*.ckpt`, `*.npy`, `*.npz` = 0), ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `.log` in `SHA256SUMS`, ZERO `/home/` host paths, ZERO internal IDs (`GPU_STRIKE*`, `OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO model/vendor/agent names, ZERO secrets.
   - Verify the uncontrolled-laptop board-only NVML disclaimer appears in **BOTH `README.md` AND `RESULTS.md`** AND in all `*.nvml.json` metadata files!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict` -> must be `0/0`.

2. **Gate 2 (CPU-Only 3-Mode Byte-Identical Replay in `/tmp/audit_g9_sandbox`):**
   - Run `reproduce_cpu.sh` (or the underlying verifier script across `-I -B`, `-I -O -B`, `-I -B -W error` with `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`).
   - Confirm exit code 0 in all 3 modes and byte-identical stdout SHA-256 across all 3 modes!

3. **Gate 3 (Python & CUDA Static Hygiene — CodeQL Cleanliness):**
   - AST scan ALL `.py` files in `deliverable/src/`: 0 bare `assert` statements, 0 shadowed nested loop variables (CodeQL), 0 dangerous `eval`/`exec` calls.
   - Inspect ALL `.cu` files (`chunk.cu`, `chunk_gemv_bf16.cu`, `dispatcher.cu`, `build.sh`): verify ZERO experimental `cuGraphInstantiateWithFlags` conditional nodes, verify `nvcc -Wall -Wextra -Werror -Wconversion` (or dry syntax compile check with `-fsyntax-only` / compile to `/tmp/audit_g9_sandbox` WITHOUT running on GPU!), explicit casts, no UB.

4. **Gate 4 (Zero-Shared-Code Numerical Cross-Check of Headline Claims from Raw JSON/CSV):**
   - Write a short throwaway script `/tmp/audit_g9_zsc.py` (delete afterward) reading ONLY raw files in `deliverable/results/` to independently verify:
     * `SSCLV`: `13,824/13,824` exact tokens and `108/108` exact cache hashes across settings `24, 34, 26, 36, 28, 38`, best paired speed `0.51608x`, honest `FAIL` verdict!
     * `chunk_gemv_bf16.cu`: `0 / 37,306,368` mismatches (`0` ULP) and isolated speedups `2.395x` (`W=4`), `2.245x` (`W=6`), `2.892x` (`W=8`)!
     * `SphereMap v5.1`: KL `0.048625` vs `v4` `0.051950` vs `NF4` `0.060461`, Top-1 `88.67%` vs `87.99%` vs `85.60%`, Raw PPL `21.101` vs `v4` `21.016` (honest `NO-GO`, keep `v4`!), and `NF4` speed `24.72 tok/s` vs `v4` `19.60 tok/s`!
     * Causal WikiText-2 Adaptive LM: all 3 seeds (`11, 22, 33`) beat 4-pass `B` on PPL (`-12.6%..-14.8%`) and speed (`1.54x..1.55x`), yet lose to dedicated 2-pass `A` (`71.75..72.15` vs `74.43..75.15`), honest `FAIL`!
     * NVML telemetry integrity: all 19 `*.nvml.json` & `*.mib` files present, peak board memory `<= 5.8 GiB` (`4291.2 MiB`), post-exit `2 MiB`, live tensor bytes `0`!

5. **Gate 5 (Honest Framing & Claim Discipline):**
   - Confirm `README.md` and `RESULTS.md` honestly report ALL THREE strict gate failures (`SSCLV` speed fail, `SphereMap v5.1` no-go / keep `v4`, Adaptive LM beat by 2-pass `A`) alongside the verified wins (`chunk_gemv_bf16.cu` `2.24–2.89x` bit-exact, `per_loop` exact independence `0.0` diff, `13,824/13,824` SSCLV parity, `1.54–1.55x` two-graph batch-1 C++/CUDA dispatch).

6. **Gate 6 (`SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peel):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/SOP27_WHY_PEEL_GPU_STRIKE9.md`:
   - Stage A->B bare-operator extraction (strip LLM names -> exact floating-point reduction-tree associativity equivalence in `chunk_gemv_bf16.cu`, memory-bandwidth amortization over weight-read reuse `W` vs draft-cost/acceptance ratio `Commit / (t_draft + t_verify)`, diagonal second-moment vs cross-entropy tail curvature mismatch in `SphereMap v5.1`, and depth-monotonicity precondition `L(K_deep) < L(K_shallow)` required for adaptive early-exit Pareto dominance).
   - Future-Back Inversion + 5-Layer Recursive "Why?" peel down to certified bedrock (with explicit T1–T4 false-bedrock sieve check) explaining ALL THREE honest fails and the ONE huge `2.89x` bit-exact kernel pass, plus concrete bare-operator transfers for the next GPU strike (`v4-Turbo` LUT4 kernel vs `NF4`, single-weight-read `chunk_lut4_gemv` + zero-weight suffix verification, and depth-essential damped-residual benchmarks).

7. **Gate 7 (Teardown & Final Verdict):**
   - Delete `/tmp/audit_g9_sandbox` and `/tmp/audit_g9_zsc.py`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike9_delta_ssclv_v51_and_lang_eq/AUDIT_FLASH_GPU_STRIKE9_VERDICT.md` with clear top-line `VERDICT: PASS` or `VERDICT: FAIL`, defect counts (`R1_critical`, `R2_major`, `R3_minor`), exact command receipts, SHA-256 digests, and ZSC verification results.
