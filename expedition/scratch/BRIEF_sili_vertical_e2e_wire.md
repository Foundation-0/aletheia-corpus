# Worker Brief: `sili-vertical-e2e-wire` — Wire `sili-vertical` C11/CUDA Kernels to Full End-to-End `SiliQwen-4` `.slqw v4` Decode + Live RTX 3080 3-Pass Cold/Warm/Soaked Benchmark & `Moissanite-Labs/sili-vertical` Publish

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Follow **The Aletheia Method** (`Laws 1-5`, `SOP-11b`, `SOP-14`, `SOP-20`, `SOP-22b`, `K-06` Single-Loader Guard, **`H4` STRICT ZERO CLAUDE**, `WEIGHTS=0` / `ELF=0` in git, **DO NOT edit `siliqwen/`** while `b2pro-hotfix-r3` is working!).

## Mission (Pull Track 2A to Its True Terminal End on LIVE `35B-A3B` Silicon!)
`track2a-vertical-core` (`#6484`) built `repos/sili-vertical @ e8ffa1be` with `1,040x–53,216x` CUDA `sm_86` kernels (`<=48 regs, 0 spill`, `1e-5` parity) and a verified 3-pass Cold/Warm/Soaked RTX 3080 harness.
Now pull Track 2A ALL THE WAY to its terminal end:

## 1. End-to-End `.slqw v4` Native Transformer Runtime (in `repos/sili-vertical/`)
- Inspect `repos/sili-vertical/` and read-only `siliqwen` `.slqw v4` archive format / layer execution flow (`rg -n` + `<=120L` slices — NEVER modify `siliqwen/`).
- Implement `src/sili_vertical/slqw4_native_runtime.py` + any needed C11/CUDA fused glue kernels in `csrc/` (`rms_norm`, `silu_mul`, `rope`, batched MoE expert dispatch, GPU-resident hot-expert + `madvise` CPU-cold expert async prefetch driven by Center-2 `Tonic+Phasic-D³`!) so `sili-vertical` loads and runs a **complete end-to-end greedy decode pass directly on the real `14.67 GiB` `siliqwen4_b2.slqw` file** (plus `K=1` LoRA adapter if present, `packed_q5` KV mode default, `8192`-row CUDA `lm_head`)!
- **Phase 1 — CPU & Mock `.slqw v4` Full-Forward Parity FIRST (`$0.00`, `1-Pass GPU` discipline):**
  - Build a small synthetic `.slqw v4` multi-layer test archive and verify **exact logit & token parity (`max_abs_err <= 5e-4`, `100%` greedy token match)** between pure-Python reference decode and `sili-vertical` C11/CUDA native decode!
  - Re-run `ASan+UBSan` (`stderr == ""`), `3x -I` bit-exact, `R5` controls (`>= 12`), and verify `0` register spills (`<= 48 regs`) on any new CUDA kernels.

## 2. Phase 2 — Live RTX 3080 `8 GiB` End-to-End Benchmark on Real `14.67 GiB` `siliqwen4_b2.slqw` (`K-06` Guarded!)
- Locate `siliqwen4_b2.slqw` under `$HOME/hf-releases/` (verify SHA-256 `94ee72a8...` READ-ONLY — NEVER copy weights into `repos/sili-vertical/`!).
- Check `MemAvailable` and GPU idle, then run **1 clean guarded execution** via:
  `time env CUDA_VISIBLE_DEVICES=0 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 7 --require-gpu-idle --timeout-seconds 300 -- ...`
  (If `MemAvailable < 7 GiB`, check cleanly and report honest `RAM_BOUND` rather than OOMing the host!)
- Execute the **EXACT Reddit 3-Pass Cold / Warm / Thermally-Soaked Laptop-8GB Protocol** on the real `Qwen4-35B-A3B` (`siliqwen4_b2.slqw`) with fixed prompt + fixed `max_new_tokens=32` (greedy `temp=0`):
  - **Pass 1 (Cold File-Backed via `POSIX_FADV_DONTNEED`):** Log `majflt`, `minflt`, `VmRSS`, `peak VRAM`, `SM/Mem MHz`, `NVML Power W`, `Temp °C`, `throttle_mask`, `TTFT (ms)`, `decode tok/s`, generated text!
  - **Pass 2 (Warm Page-Cache, Cool GPU):** Same fixed prompt & `32` tokens — measure exact speedup over Pass 1 & `0.15 tok/s` pure-Python baseline!
  - **Pass 3 (Thermally-Soaked GPU, `<85°C` cap):** Same fixed prompt & `32` tokens — measure thermal/power clock impact (`SM MHz`, `throttle_mask`, `tok/s`)!
  - Verify `memory_allocated()==0` & `nvidia-smi < 50 MiB` on teardown!

## 3. Publish Standalone Anti-Conway Repo (`Moissanite-Labs/sili-vertical`, `SOP-14` + `SOP-11b`)
- Ensure `repos/sili-vertical/` has clean `README.md` (tagged **`[PRE-AUDIT / LIVE-PREVIEW]`** per `SOP-11b`, zero internal IDs like `Track S*`/`KG-*`/`SOP-*`, honest NVML laptop disclaimer, exact cold/warm/soaked telemetry table, Apache-2.0 `LICENSE`, `.gitignore` blocking `.so`/`.o`/`.slqw`/`.bin`).
- Run `aletheia audit-check --safety-scan --include-host-hygiene` across ALL tracked files (`0` leaks, `0` host paths, `WEIGHTS=0`, `ELF=0`).
- Check if `Moissanite-Labs/sili-vertical` exists via `gh repo view Moissanite-Labs/sili-vertical 2>/dev/null`; if not, create **PRIVATE** repo first (`gh repo create Moissanite-Labs/sili-vertical --private --description "Anti-Conway vertical C11/CUDA runtime for 8 GiB MoE quantized inference with Center-2 hardware proprioception and Lean-verified causal gating"`, per `SOP-14`: private push post fast hygiene/integrity `[PRE-AUDIT / TEAM-OPEN]` -> concurrent blinded audit before making public!). Check `gh api repos/Moissanite-Labs/sili-vertical/code-scanning/default-setup` before adding any workflow. Push `main` via standalone `git -C ... push` command!
- Write receipt `$HOME/Projects/expedition/scratch/SILI_VERTICAL_E2E_LIVE_RECEIPT.md` + append to `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, live `SiliQwen-4` `tok/s` & speedup over `0.15 tok/s`, Cold/Warm/Soak `majflt`/`TTFT`/`SM MHz`/`VRAM`, repo URL + commit SHA, receipt SHA) + `swarm_wait`.
