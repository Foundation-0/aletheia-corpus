# Worker Brief: `s193-r2-fix-gpu` — Close ALL R1 Audit Findings (`3H / 3M / 5L`) in Track S193 (`Gemma-4-E4B-it` `8B` + `U-1` `Had.16.3 + Zero-Perm ActGram-EF`)

## Mission & Strict Resource Constraints (`K-06` + Kaizen #39–#40!)
- **SOLE GPU WORKER ON RTX 3080 (`8 GiB` VRAM, `31 GiB` RAM).** Launch ONLY when GPU is idle (`nvidia-smi < 300 MiB`).
- **HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` RULE:** NEVER invoke Claude anywhere!
- **Wrap ALL GPU/multi-GB runs with `host_resource_guard.py`:**
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script> <args>`
- **1-Pass Live-GPU Discipline (`profiles/probe.md`):** Pass ALL CPU/AST/SASS/`--torch-selftest`/mock-verdict preflights BEFORE running ONE clean live GPU pass; flush `STAGE1_VERDICT.json` + `STAGE1_REPORT.md` BEFORE isolated helper-frame teardown (`memory_allocated() == 0`, post-exit `nvidia-smi < 50 MiB`).
- **Zero `unix_home_path` leaks & `WEIGHTS=0` in `expedition/`** (keep `.slgb` strictly in `$HOME/hf-releases/siligemma-4-e4b-stage1/`).

## Mandatory Source to Read First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S193-GEMMA4-E4B-R1.md` (`sha256: f6f0fc6a...`) in bounded slices (`<= 120L`) and close **ALL `11/11` findings (`3H / 3M / 5L`)**!

## Exact 11-Item Closure Checklist (`$HOME/Projects/expedition/track-s193-gemma4-e4b/`)
1. **3 HIGH Blockers (`H1–H3`):**
   - **`H1` (Eliminate BF16-Eval vs Quantized-Ship Mismatch):** Score `WT2` and `GSM8K` held-out NLL using the **EXACT quantized `embed_tokens`/`lm_head` AND `per_layer_model_projection` weights shipped in `.slgb v3`** (or honestly align `.slgb` and eval so 100% of evaluated tensors match the shipped `.slgb` bit-for-bit, reporting BOTH exact quantized-shipped NLL and BF16-head ablation transparently!).
   - **`H2` (Fail-Closed Pre-Load `--verify` & Bounds/CRC/ECC in `E4BSlgbModel::load`):** Harden `s193_e4b_bench_sm86.cu` `load()` with `open(..., O_RDONLY | O_NOFOLLOW | O_NONBLOCK)` + `fstat` `S_ISREG` + bounds checks on all `343` descriptor/linear entries + full payload IEEE CRC-32 + persisted ECC check + standalone `--verify` CLI flag (exiting non-zero on tampered header/CRC/truncation/FIFO/symlink!).
   - **`H3` (Unconditional `--check` + PREREG Thresholds + SASS Ledger + Full Report Diff):** Update `evaluate_s193_verdict` & `--check` in `s193_gemma4_e4b_probe.py` to enforce EVERY `PREREG_W22_S193_GEMMA4_E4B.json` threshold programmatically, record the full `.o`/`.so`/bench SASS audit (`48/48` entries, `max_regs <= 48`, `0 B` spill, `0 LDL/STL`) inside `STAGE1_VERDICT.json`, and diff the ENTIRE rendered `STAGE1_REPORT.md` + `sqnr_summary` (zero 2-substring shortcuts!).
2. **3 MED Findings (`M1–M3`):**
   - **`M1`:** Fix non-atomic `last_syndrome_u32` (`atomicAdd`/`atomicExch`), remove dead `a16_secded_syndrome_cpu`, implement pre-commit DED rollback + all-tile SECDED/IRIS coverage accounting honestly (explicitly documenting scope of protected weight words vs fp16 scales/KV).
   - **`M2`:** Expand HF layer parity check to include BOTH sliding-attention AND full-attention layers, AND add a live `cuda_parity` check directly against real HF BF16 logits (in addition to Python `.slgb` interpreter parity!).
   - **`M3`:** Verify `128K` context KV-cache addressability cleanly (honestly documenting synthetic prefill + `pos=131071` decode + exact arena byte accounting).
3. **5 LOW Findings (`L1–L5`):**
   - **`L1`:** Measure NVML over the EXACT SAME timed token window so `energy_j_per_tok == nvml_avg_power_w / tok_per_s` within floating-point precision!
   - **`L2`:** Remove/fix any pre-selection `LoopCD` header side effect (keep `LoopCD` cleanly unpromoted).
   - **`L3`:** Fix `--dump-logits` `B > 1` ID/PLE layout mismatch.
   - **`L4`:** Explicitly tag `rot=0` timing-only ablation or load matched unrotated `.slgb`.
   - **`L5`:** Fix `PREREG` `GSM8K` tolerance comparator vs `min(Arm A, Arm B)`.
4. **Full Re-Verification & Hygiene:**
   - Rebuild & verify `nvcc sm_86` SASS (`<=48` regs, `0 B` spill, `0 LDL/STL` across ALL `.o`/`.so`/bench targets!) + `make clean` safe guard.
   - Execute 1-pass live RTX 3080 verification (recording real shipped-`.slgb` `WT2`/`GSM8K` NLL, `U-1` SQNR, `B=1`/`B=16` throughput & aligned `100 Hz` NVML, `--verify` pass + tamper fail-closed test, `nvidia-smi < 50 MiB` post-exit).
   - Verify `3x -I` `test_s193_cpu.py` + `3x -I` `--check STAGE1_VERDICT.json` bit-identical + `aletheia audit-check --scripts --safety-scan --include-host-hygiene --strict-ancestors PASS (0 leaks, WEIGHTS=0, ELF=0, PYCACHE=0)`.
   - Append R2 remediation receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `11/11` R1 findings closed, updated shipped-`.slgb` `WT2`/`GSM8K` NLL & `U-1` SQNR, `B=1`/`B=16` tok/s & aligned NVML `J/tok`, SASS `<=48/0`-spill, `nvidia-smi < 50 MiB`, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
