# Brief: Track S187 (`EXP-Q87` — `SiliGemma V2`: Corporate/Google Flagship Upgrade)

**Role:** Bare-Metal CUDA `sm_86` + `i9 AVX-512` V2 Architecture & Kernel Probe (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`, Invariants 1–9).
**Model:** `gemini-4-hydrogen-xhigh` ONLY (HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` rule).
**Timebox:** **STRICT `<= 75 minutes` total** (clean incremental V2 upgrade atop `SiliGemma 1.0` + ONE live RTX 3080 verification pass!).
**Workspace:** Create clean sibling directory `$HOME/Projects/expedition/track-s187-siligemma-v2/` (keep `$HOME/Projects/siligemma/` and prior `track-s184*` / `track-s182*` strictly immutable!). Reuse existing `SiliGemma 1.0` packed `.slgm` / Form A weights from `$HOME/hf-releases/` (`0.0 s` re-download; if V2 packs an improved `.slgm` e.g. with `Had.16.3` / Pareto BPW, write strictly to `$HOME/hf-releases/staging-siligemma-2.0/`! Keep `WEIGHTS=0`, `ELF=0`, `PYCACHE=0` inside `$HOME/Projects/expedition/`).

## 1. Verified `SiliGemma 1.0` Baseline (`Track S184b` / `Moissanite-Labs/siligemma` to Strictly Beat)
- **Silicon & Precision (`KG-GFB1/2 PASS`):** `33/33` `sm_86` kernels `<= 48` regs, `0 B` spill/stack, `0` SASS `LDL`/`STL`; `max_logit_err = 6.509e-5` (`cos = 0.9999999999993`), `6/6` (`B=1`) & `48/48` (`B=16`) top-1 match vs FP32 HF; `2,388.06 MiB` (`2.33 GiB`) static VRAM @ `128K` ctx (`0 B` dynamic alloc / `1k` steps), `0.802%` PLE DMA stall, `1.89%` hoisted `256 B` Woodbury overhead, `0`-ULP `tree_reduce`, `3/3` SEC + `3/3` DED `SafeHalt` + `1/1` IRIS, `0` SECDED errors.
- **Throughput & NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):**
  - `B=1 K=1`: **`134.60 tok/s`** (`135.02` peak — ONLY `14.98 tok/s` shy of `KG-GFB3`'s `>= 150 tok/s` gate!), `73.49 W`, `0.546 J/tok` (`1.83 tok/J`), `70 °C`.
  - `B=1 K=2`: `106.29 tok/s`, `0.752 J/tok`.
  - `B=16 K=1`: **`869.32 tok/s`** (`873.20` peak), `79.87 W`, **`0.0919 J/tok` (`10.88 tok/J`)**, `72 °C`.
  - `B=16 K=2`: `694.43 tok/s`, `0.115 J/tok`.
- **Historic `U-4` `0 B`-KV Loop (`KG-GFB4 PASS`):** Joint `H1 Form A x L25..L33 K=2` (`44L`, `0 B` extra KV/bulk weights, `rho_hat = 0.1720`, `rho_CUDA = 0.0005`): `WT2 140.70 -> 128.41` (`-0.4344` nats vs Base `K=2`), `CD 0.8116 -> 0.7672`, `GSM8K -0.2559` nats (`p = 9.999e-5`).

## 2. Exact Breakthroughs to Port onto `SiliGemma V2` (`Silqing V2.1` + `P231` + `P233`)
Read `$HOME/Projects/expedition/track-s186b-silqing-v2-1/V2_1_REPORT.md`, `$HOME/Projects/expedition/scratch/PORTALS_P233_MATH_LOOP.md`, `$HOME/Projects/expedition/scratch/PORTALS_P233_SYS_STACK.md`, and `$HOME/Projects/expedition/scratch/PORTALS_P231_ULTRAMETRIC_2ADIC_TENSOR.md` before coding!

### Pillar 1 — `B=1` `>= 150 tok/s` (`KG-GFB3` Closure!) & `B=16` `950+ tok/s` Silicon Speedup
- Profile `SiliGemma 1.0`'s exact `B=1 K=1` (`7.41 ms/tok` -> target `<= 6.65 ms/tok`!) & `B=16 K=1` (`18.3 ms/step`) breakdown first (5s live RTX 3080 profile).
- Port ONLY verified zero-regression speedups from `Silqing V2.1` + `P233e/f/g` (confirming NO `hot_moe`-style slowdown via a 5s sanity check before the full run!):
  1. **CUDA Graph Capture / Persistent Layer-Fused Launch** for the `B=1` static decode loop (`35L` + CPU-PLE ping-pong async overlap) — eliminating host kernel-launch gap across `35` layers (alone worth `~0.6–1.2 ms/tok`, directly pushing `B=1` past **`150+ tok/s`**!!).
  2. **Merged Attention Tree Reduction + Vectorized `uint4` Coalesced `dp4a22` + `llama.cpp #33207` Carry-Free `[1..127]` SWAR Unpack + `B=1` `F32` Act Path (`#448`)** — keeping `<= 48` regs, `0 B` spill/stack, `0` SASS `LDL`/`STL`, `0`-ULP `tree_reduce`, `max_logit_err <= 1e-4` (`48/48` top-1)!
  3. **Fast `IMMA K=64` Tile Scheduling** for `B=16` aiming to lift `869.32` $\to$ **`920–1,000+ tok/s`** (`> 11.5 tok/J`)!

### Pillar 2 — `P233d` `LoopCD-Hidden` + `P233c` Norm-Gated Adaptive `K in {1, 2, 3}` on `0 B`-KV `L25..L33` Loop
- Apply **`P233d` `LoopCD-Hidden`** ($h' = h_R + w(h_R - h_b)$, `~6 KiB` scratch, `1.000x` coda/head FLOPs, $w$ calibrated strictly on a disjoint calibration slice — NEVER on eval prompts!) directly to `SiliGemma`'s `L25..L33` `0 B`-KV `K=2` (`44L`) loop — testing whether `LoopCD-Hidden` pushes `WT2` / `CD` / `GSM8K` even further below `SiliGemma 1.0`'s `128.41` / `0.7672` / `-0.2559`!
- Profile `Gemma-4-E2B`'s top residual outlier channel(s) (`Goodfire d_2027` dual) across `L0..L34` + loop passes `K=1,2,3`, guard in `FP32`, and test **`P233c` Norm-Gated Adaptive `K in {1, 2}` Halting** (easy tokens exit at blazing `K=1` `150+ tok/s`, hard math/code tokens invoke `L25..L33` `K=2` + `LoopCD-Hidden`!) + double-GS QR contractive `K=3` (`53L` `0 B`-KV, `rho < 0.618`, `s97_leak <= 1e-6`)!

### Pillar 3 — `P231b` Sloane `Had.16.3` Minimax Rotation & Pure-$\mathbb{Q}$ `#15550` Pareto BPW Ablation (`EXP-Q84b`)
- Run an exact, apples-to-apples ablation on `Gemma-4-E2B` weights comparing **Sloane `Had.16.3`** (`P231b`) vs `Block-H4` & Sylvester `H_16` on outlier/shared-KV layers (`L0..9`, `L10..14` hub, `L25..33` loop), plus pure-$\mathbb{Q}$ `#15550` Pareto-Lagrangian bit allocation diagnostic.
- **IF AND ONLY IF** `Had.16.3` / Pareto-BPW strictly improves held-out `WT2`/`CD`/`GSM` at matched register/VRAM cost (preserving `<= 48` regs, `0 B` spill, `<= 2.40 GiB` VRAM @ `128K` ctx), pack the upgraded V2 `.slgm` into `$HOME/hf-releases/staging-siligemma-2.0/`; otherwise reuse `SiliGemma 1.0`'s bit-exact `.slgm` (`0.0 s` pack) and report the honest Law-4/Law-5 ablation result!

## 3. Strict Verification & Handoff (`probe.md` Invariant 9)
1. **Preregister First:** Lock `PREREG_W22_SILIGEMMA_V2.json` BEFORE live GPU verification (preserving explicit `Gemma4Tokenizer` `bos=2` prepend + `ValueError` guard!).
2. **Host Single-Loader Guard (`K-06`):** Wrap ALL GPU runs with `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --min-mem-gib 12 --require-gpu-idle --exec -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...`.
3. **Zero-Regression Gates:** Verify `<= 48` regs, `0 B` spill/stack, `0` SASS `LDL`/`STL`, `0`-ULP `tree_reduce`, `3/3` SEC + `3/3` DED + `1/1` IRIS, `0` SECDED, `max_logit_err <= 1e-4`, `6/6` (`B=1`) & `48/48` (`B=16`) top-1 match, full 4-field NVML telemetry (`UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer), strict Pareto win over `SiliGemma 1.0`!
4. **Atomic Verdict Before Teardown:** Flush `V2_VERDICT.json` + `V2_REPORT.md` atomically BEFORE teardown (`nvidia-smi < 50 MiB` post-exit), `make clean` (`ELF=0`, `WEIGHTS=0`, `PYCACHE=0`), `3x -I` parity, per-file `aletheia audit-check --safety-scan PASS` (`0` home-path leaks).
5. **Mandatory Same-Turn Handoff:** Call `post_message` (`<= 10`-line `@coordinator [done]` receipt with exact V2 vs `SiliGemma 1.0` deltas & SHAs) AND `swarm_wait` in the same final turn!
