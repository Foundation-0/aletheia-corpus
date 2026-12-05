# Brief: `SiliQwen-4` 8GB BANKAI Flagship Engineering & `$0` Mock Self-Test (`1-Pass GPU` Pre-Flight — ZERO Brev Spin-Up Yet!)

## Mission
Build and locally self-test (`$0` CPU + mock `--torch-selftest`, `WEIGHTS=0`, ZERO Brev spin-up yet!) the complete **`SiliQwen-4` BANKAI (`.slqw v4`)** build + inference stack for **`Qwen/Qwen4-35B-A3B`** (`56.82B` total / `35B` non-PLE / `~3B` active, `40L 3:1 GDN+QSA`, `256E` top-8 MoE, `4`-stream GatedResidual, `38.15 GiB` CPU-PLE), merging our verified latest flagship code from:
- `silqing@e2afdae` (`$HOME/Projects/silqing` or `Moissanite-Labs/silqing`)
- `siliqwen@f12b2e1` (`$HOME/Projects/siliqwen`)
- `siliquant@586d988` (`$HOME/Projects/siliquant`, incl. `T3` `D₄`/`E₈`/`BW16` + `H64` & `T2` Gauge-Respecting `PostTrain-KN`)
- `silikernels@9ce31a2` (`$HOME/Projects/silikernels`, incl. `DetReduce-Core` Fix A)
- `sililoop@bfad53c` (`$HOME/Projects/sililoop`, modular optional hook for `SiliLoop` `r=16` `SlicedLoRALinear` + Read-Only Shadow-`GDN`, cleanly toggled via `--enable-sililoop` pending `qwen4-loop-probe`'s `L5` verdict!)

## Hard Guardrails (`K-06` + `H4` + `1-Pass GPU` + `SOP-13` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `probe.md`!
- **STRICT `WEIGHTS=0` LOCALLY, ZERO BREV/CLOUD SPIN-UP YET, ZERO LOCAL GPU LOADS (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` for all tests here!), `PYTHONDONTWRITEBYTECODE=1`.**
- **HARD `H4` ZERO-CLAUDE RULE:** Zero Claude anywhere!
- **ZERO REMOTE PUSHES** (stage cleanly on a new local feature branch `feat/siliqwen4-bankai-8gb` inside `$HOME/Projects/siliqwen`, keeping existing `siliqwen` tests passing!).
- **Follow ALL Rule 11 security & numerical gates:** `O_RDONLY|O_NOFOLLOW|O_NONBLOCK` + `O_DIRECTORY|O_NOFOLLOW` + `fstat` + pre-alloc CRC/SHA-256 + `--verify` header/kill-gate check + strict JSON (`allow_nan=False`, no `-0.0`, `type(x) is int`) + zero bare `assert`s + `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`) + `NvmlEnergyMonitor` `Lock` + `not thread.is_alive()` pre-`nvmlShutdown()`!
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch mock self-tests (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).

## Exact Architecture & Code Deliverables (Read `$HOME/Projects/expedition/scratch/SILIQWEN4_8GB_FLAGSHIP_BLUEPRINT.md` & `qwen4_8gb_budget_verified.json` in `<=120L` slices FIRST!)
1. **Clean Feature Branch in `$HOME/Projects/siliqwen`: `feat/siliqwen4-bankai-8gb`:**
   Inspect `siliqwen@f12b2e1`, `silqing@e2afdae`, `sililoop@bfad53c`, `siliquant@586d988`, and `silikernels@9ce31a2` first so we reuse battle-tested `.slqw` / `SphereMap` / `Hyst2` / `SlicedLoRA` / `H64` / `NVML` modules cleanly without reinventing!
2. **Core Modules to Build & Self-Test:**
   - **(A) `siliqwen4_quant_packer.py` (Cloud Builder for Brev `sm_120` `95 GiB`):**
     - Streams `Qwen/Qwen4-35B-A3B` (`849378c8`) BF16 weights on `95 GiB` VRAM while keeping `38.15 GiB` PLE on host RAM (`65.26 GiB` VRAM peak — fits `1× g7e.4xlarge` comfortably!).
     - Applies **`T2` Gauge-Respecting `PostTrain-KN`** strictly within `Qwen4`'s exact `5.52M` `G_diag` + `262k` `GL(128)^16` PLE gauge kernel (`Δf₀ < 1e-12` verified on mock forward before quantizing!).
     - Quantizes using our **`T3` `D³`-Cancelling Spherical-Design Tower**:
       - **`B1` Pure-GPU (`6.9941 GiB` GPU, `10.32 GiB` RAM):** `D₄/4D₄* + H64` (`1.5625 bpw`, exact `D³=0`) on `256E` routed MoE + `E₈+H64` (`4.0 bpw`) on dense `GDN`/`QSA`/`shared`/`router`/`embed`/`lm_head` + INT8/BF16 CPU-PLE table (`~10 GiB` RAM!).
       - **`B2` Pro (`6.8623 GiB` GPU, `12.56 GiB` RAM):** `2.125 bpw` `D₄/E₈+H64` with `184/256` hot experts resident in GPU VRAM + `72/256` cold experts in pinned host RAM (`Hyst2` LRU/frequency cache from `sililoop@bfad53c`!).
       - **`B2-Max` (`6.94 GiB` GPU, `19.99 GiB` RAM):** `4.125 bpw` `E₈+H64` high-precision variant with hot/cold MoE cache fitting `31 GiB` host RAM!
     - Writes verified **`.slqw v4`** archive (`O_EXCL|O_NOFOLLOW` `.tmp` + atomic rename + CRC32 + `SHA256SUMS` + strict `STAGE1_VERDICT.json` / manifest with exact `bpw`, `SQNR`, `quant_calls == expected`, `calibrated_centroids`, `tokens_processed`).
   - **(B) `siliqwen4_runtime.py` (Local `RTX 3080 8 GiB` + `sm_120` Inference Engine):**
     - Loads `.slqw v4` with pre-load `--verify` (`SHA256`, header bounds, `O_RDONLY|O_NOFOLLOW|O_NONBLOCK`!).
     - Supports `Qwen4-35B-A3B` exact layer topology (`40L 3:1 GDN+QSA`, `4`-stream GatedResidual, `256E` top-8 MoE, async CPU-PLE lookup, NVFP4/FP8 KV cache for the `10` QSA layers + `62 MB` recurrent state for the `30` GDN layers).
     - Integrates **`DetReduce-Core` Fix A** optional deterministic reduction toggle (`--deterministic-fix-a`) AND optional **`SiliLoop` (`--enable-sililoop`, Shadow-`GDN` + `SlicedLoRALinear`, `alpha_0=0` identity init)**!
     - Integrates thread-safe `NvmlEnergyMonitor` (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + `SOP-13` disclaimer) and VRAM peak assertions (`<= 7.8 GiB` on `8 GiB` GPU!).
   - **(C) `run_brev_siliqwen4_build.sh` + `eval_siliqwen4_gates.py` (1-Pass Turnkey Cloud Script):**
     - Hard fail-closed kill gates: BF16 teacher vs `.slqw v4` WikiText-2 / held-out PPL & KL-divergence, mock-to-real parity, `8 GiB` VRAM simulation check (`cuda.set_per_process_memory_fraction` or explicit tensor byte sum `<= 7.5 GiB` + KV/GDN headroom!), zero secrets, auto-upload/staging manifest ready for `$HOME/hf-releases/` (`SOP-13` `ahrazzle/...`, `0` internal IDs!).
3. **Mandatory `1-Pass GPU` Pre-Flight Verification (`$0` CPU Only!):**
   - Pass `--cpu-selftest` under `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, bit-exact stdout, `0` bare `assert`s).
   - Pass `--torch-selftest` (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`): construct a faithful tiny mock `Qwen4-35B-A3B` (`4L 3:1 GDN+QSA`, `4`-stream GatedResidual, `16E` top-2 MoE, CPU-PLE, `strict=True`, `ids % mock_vocab`, `w_emb.to(hidden.dtype)`), run **end-to-end**: `Gauge-Respecting PostTrain-KN` (`Δf₀ < 1e-12`!) → pack `.slqw v4` (`B1` & `B2`) → `--verify` → reload & dequantize → run multi-token autoregressive prompt + KV/GDN cache check + `DetReduce` Fix A parity + `SiliLoop` Shadow-`GDN` toggle check + `B1/B2/B2-Max` exact `8 GiB` budget guard!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <new_files> --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths/pycache).
4. **Deliverable & Handoff:**
   - Commit cleanly on `feat/siliqwen4-bankai-8gb` in `$HOME/Projects/siliqwen` (`0` remote pushes yet!).
   - Write receipt to `$HOME/Projects/expedition/scratch/SILIQWEN4_FORGE_SELFTEST_RECEIPT.md` with commit SHA, `3x -I` & `--torch-selftest` logs, exact `Δf₀` / mock SQNR / mock PPL-delta / memory-budget verification, and exact 1-command Brev `sm_120` launch plan.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, commit SHA, and selftest summary, then call `swarm_wait`.
