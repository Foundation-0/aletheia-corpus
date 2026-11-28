# Brief: Track S189 (`EXP-Q89` — `SiliSphere`: `HoloSphere-V5` Trained Bare-Metal `sm_86` Flagship)

**Role:** Architecture Training & Bare-Metal `sm_86` Verification Probe (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`, Invariants 1–9 including Kaizen #32/#34 AST + mock dry-run + `*_bench` smoke preflight!).
**Model:** `gemini-4-hydrogen-xhigh` ONLY (HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` rule).
**Host Guard:** SOLE GPU/PyTorch occupant (`host_resource_guard.py --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 --exec`; wrap any compiled CUDA binary in `timeout -k 5 60`; place `time` BEFORE `host_resource_guard.py`, never after `--`!).
**Timebox:** **STRICT `<= 75 minutes` total** (clean, decisive Stage-2 training + bare-metal `sm_86` verification + staging!).
**Workspace:** Create clean sibling directory `$HOME/Projects/expedition/track-s189-silisphere-v5/` (keep `$HOME/Projects/holosphere/`, `track-s180*`, and `$HOME/hf-releases/holosphere-v4-*` strictly immutable!). Stage weights ONLY under `$HOME/hf-releases/staging-silisphere-1.0/` (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0` in `$HOME/Projects/expedition/`).

## 1. Ground Truth Inputs & Flagship Goal
Complete the 4th and final family slot in **`SiliQuant Flagships`** (`ahrazzle/SiliSphere` alongside `SiliQwen-1.0`, `SiliGemma-2.0`, and `Silqing`) + update **`Moissanite-Labs/holosphere`**:
- **Verified `S180c` Silicon Foundation (`$HOME/Projects/expedition/track-s180c-hoist-optimization-s1/` & `$HOME/Projects/holosphere/`):** `HoloSphere-V5` `6L` `Cayley-SU(2)` ($S^3$, strictly respecting `P224c` 4D-vs-8D `BimoduleOctonions` obstruction!) achieved **`1,887–1,895 tok/s`**, **`40.15 tok/J` (`0.0249 J/tok`, `47.05 W`, `69 °C`)**, `0 B` spill, `<= 48` regs, `256 B` hoisted Woodbury!
- **Real Baseline & Corpus:** Compare directly against `$HOME/hf-releases/holosphere-v4-15m-flagship-ckpt/` (`HoloSphere-V4 15M`, `2,141.86 tok/s`, `49.30 tok/J`) on the exact same held-out validation split of `$HOME/hf-releases/holosphere-v3-flagship-corpus/` (zero train/val leakage — Law 3!).

## 2. Exact `SiliSphere` (`HoloSphere-V5`) Stage-2 Scope
1. **Architecture (`HoloSphere-V5` `~15M` Matched-Scale Flagship):**
   - Exact `Cayley-SU(2)` ($S^3$) isometric state transport (`norm_drift <= 1e-6`) + `256 B` hoisted Woodbury low-rank updates (`overhead <= 3.0%`) + optional **`P233d` `LoopCD-Hidden`** ($h'=h_R+w(h_R-h_b)$) on the final recurrent block (calibrated strictly on a disjoint calibration slice!).
   - Quantize trained V5 weights into clean `SiliQuant A_16` (`Sloane Had.16.3` vs `Block-H4` exact ablation!) `.slhs` wire format + standard `model.safetensors` (`BF16`/`FP16`) in `$HOME/hf-releases/staging-silisphere-1.0/` with full 64-bit `Hamming(72,64)` SECDED (`3/3` SEC healed `0.0` diff, `3/3` DED `SafeHalt`) + golden-reference IRIS (`1/1` trap)!
2. **Real Training + Optional `silitrain` Zero-Backprop ES Polish:**
   - Train `HoloSphere-V5` (`~15M`, matched token budget & identical held-out split to `HoloSphere-V4 15M`!) cleanly on the RTX 3080 (`host_resource_guard.py`, `<= 25 min` training budget!) so `SiliSphere` has **real trained weights** (NOT synthetic/random weights!) with logged train/val NLL & PPL strictly compared against `HoloSphere-V4 15M` on the exact same held-out evaluation split!
   - Run a fast zero-backprop ES polish check (`0 B` backprop on top of `A_16`-quantized V5 weights, logging exact before/after held-out token-weighted NLL!) — keep the ES update iff it strictly improves held-out val NLL!
3. **Bare-Metal `sm_86` Silicon Engine & Verification (`KG-HS5-1..4`):**
   - Compile & SASS-audit BOTH `.so` AND bench (`<= 48` regs, `0 B` spill/stack, `0` SASS `LDL`/`STL`, `0`-ULP `tree_reduce`, `0 B` dynamic alloc / `1k` steps).
   - Verify non-vacuous FP32 `.slhs` vs PyTorch parity (`max_logit_err <= 1e-3`, `100%` top-1 across `B=1` & `B=16`, explicit `BOS` contract, real multi-`seq_pos` check!), full 64-bit SECDED (`3/3` SEC `0.0` diff, `3/3` DED `SafeHalt`), golden IRIS (`1/1`), exact `Cayley-SU(2)` norm conservation (`<= 1e-6`), and `256 B` hoisted Woodbury overhead (`<= 3.0%`).
   - Measure **real live 100 Hz NVML telemetry** (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_temp_c`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer) on BOTH `B=1` and `B=16` (`tok/s` & `tok/J`) directly alongside `HoloSphere-V4` baseline!

## 3. Strict Preflight, Audit-Proof Hygiene & Handoff
1. **Preregister `PREREG_W22_SILISPHERE_V5.json` BEFORE live GPU execution.**
2. **Kaizen #32/#34 Preflight:** Run `3x -I` `test_s189_cpu.py`, full-scope AST undefined-name check, mock verdict/report dry-run, AND fast `*_bench` smoke before the single clean verification pass!
3. **Audit-Proof Controls (Avoiding ALL `S186b`/`S187` Audit Findings!):** Consistent token-weighted NLL everywhere, non-vacuous parity (`max_abs(a-b) > 1e-3` on ablations), full 64-bit SECDED + golden IRIS, `.so`+bench SASS audited, zero self-exempting leak scans, zero hardcoded synthetic multipliers, zero synthetic NVML!
4. **Atomic Flush & Cleanup:** Flush `STAGE2_VERDICT.json` + `STAGE2_REPORT.md` atomically BEFORE teardown (`nvidia-smi < 50 MiB` post-exit), `make clean` (`ELF=0`, `WEIGHTS=0`, `PYCACHE=0` in `expedition/`), `3x -I` parity, per-file `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS` (`0` home leaks), and stage trained checkpoint + `SHA256SUMS` cleanly in `$HOME/hf-releases/staging-silisphere-1.0/`.
5. **Mandatory Same-Turn Handoff:** Call `post_message` (`<= 10`-line `@coordinator [done]` receipt with exact `SiliSphere` vs `HoloSphere-V4` held-out PPL/NLL, `B=1`/`B=16` `tok/s` & `tok/J`, SASS/parity/SECDED, staged SHAs) AND `swarm_wait` in the same final turn!
