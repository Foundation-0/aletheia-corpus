# Mission: Wave-2.3 (`NVIDIA Brev` Blackwell `sm_120` — Cap `$16.00`) `EXP-BREV-POLYMERIZED-SM120` (Live Lean-Proved `holoemit` `U_64` PTX + `XT-07..09` + `constellation` vs `Free-Gauge` on 2026 Models!)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/probe.md` first (bounded slices `<=120L`).
Build and execute our flagship Blackwell `sm_120` silicon proof inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_polymerized_sm120/`

## Ground Truth Inputs (Read bounded slices <=120L ONLY)
- Wave-1 blinded-PASS Brev pattern (instance creation, SSH, NVML, `ncu`, clean `brev delete` teardown!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/brev_blackwell_ptx/` (recall: `RTX PRO 6000 97.9 GB sm_120`, `$3.91` spent, `BREV_INSTANCES=0`).
- Lean-proved `sm_120` `U_64` PTX kernels (`Moissanite-Labs/holoemit#3`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/holoemit_ir_lift/`!
- Polymerized ML transfer specs (`XT-07`, `XT-08`, `XT-09`, Law-5 rejects `LR-*`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/RETRO_POLYMERIZED_CONVERGENCE.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_PORTALS_REPOS.md` (`constellation` / `kc-maps`).
- `brev` CLI is already logged into `org-3MyopfBqwL8fPVGMJ6QyK2tQ6bf` (`~$96.09` balance). NEVER print any token/key from `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/setup/chabi/`.

## Exact Polymerized Silicon Objectives & Falsifiable Kill Gates
1. **Arm 1 (`XT-07`) — WORLD FIRST LIVE BLACKWELL `sm_120` EXECUTION OF OUR PURE-`Init` LEAN-PROVED `holoemit` `U_64` `.ptx` KERNELS + `cave#38` `RM(1,4)`/`bent_4` BENCHMARK:**
   - Load and execute the EXACT `107`-theorem Pure-`Init` Lean `4.36.0`-emitted `sm_120` `.ptx` Walsh-Hadamard `U_64` kernels from `studies/holoemit_ir_lift/` LIVE on real Blackwell `RTX PRO 6000` (`sm_120`) hardware via CUDA Driver API (`cuModuleLoadDataEx` / `ptxas --gpu-name sm_120`, ZERO `sm_120a` rc=255 bug!).
   - Verify **exact bit/numerical parity** against reference `FP64`/`exact-int` `U_64` across random & adversarial inputs, measure real `NVML` power/energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `GB/s`, `% DRAM BW`), and capture real `ncu` kernel telemetry if available.
   - Benchmark head-to-head against **`cave#38` `RM(1,4)` / `bent_4` phase-modulated `FWHT_16` / `Had.16.3` / `ActGram-EF`** (`XT-07`) on quantization SQNR, kurtosis reduction, and Blackwell throughput/tok-per-J!
2. **Arm 2 (`XT-08`) — `EXP-CONSTELLATION-FREEGAUGE-OT` + Real-Packed `INT4`/`NVFP4` (`wc-opti` R06) on Modern 2026 Models:**
   - On real `2026` frontier/HALO architectures fitting cleanly in `96 GB` VRAM (**select `2–3` real modern models**: e.g. **`Qwen3.5-27B` / `Gemma-4-31B-it` / `NVIDIA Nemotron-3.5-30B` / `openai/gpt-oss-20b`**, ZERO old `Qwen2.5`!):
     - Close Wave-1's fake-quant & dead-Sinkhorn nuances by running **TRUE packed bit-level `INT4_g64` & `FP4`/`NVFP4_g16` dequant-verify** (asserting exact bit-packing roundtrip!) with:
       (a) **`Free-Gauge GL(d_h)`** (and **`ReLU²` degree-2 gauge** on `Nemotron-3.5-30B`),
       (b) **`frnsco/constellation` Whitened Procrustes (`a=0.35, g=0.05`) / `OptimizedLenses`** cross-layer / cross-representation alignment,
       (c) **Live non-dead `Sinkhorn-JVP` exact OT + `SIH-Col`** (asserting non-trivial transport coupling `!= I`!),
       (d) Matched random/identity null baselines!
     - Measure exact held-out NLL / `ΔNLL`, exact layerwise SQNR, real `NVML` energy (`tok/J`), and honest pass/falsified verdicts per architecture!
3. **Arm 3 (`XT-09`) — Exact `SO(3)` Cayley / Strang-BCH vs Euler Symplectic/Orthogonality Drift (`kc-maps` Bridge):**
   - Run a fast, exact GPU/CPU verification benchmark comparing `bayt-al-hikma` C1 `SO(3)` Cayley + Strang-BCH splitting against `kc-maps`-style Langevin/Euler updates on exact orthogonality preservation (`||R^T R - I||`), energy/norm drift, and `Sinkhorn-JVP` `OT-W2`!
4. **Ironclad Brev Lifecycle, Budget & Verification Discipline:**
   - **Pre-flight CPU self-test locally FIRST** (`0` local GPU, `0` Brev dollars burned on syntax bugs!).
   - Provision **1 single Brev Blackwell `RTX PRO 6000` (`sm_120`)** instance, set a hard wall-clock budget **`<= 90 min` (`<= $16.00` hard cap)**, wrap EVERYTHING in strict teardown so **`brev delete` ALWAYS runs**, and verify **`brev ls` shows `BREV_INSTANCES=0`** BEFORE finishing!
   - Standalone deterministic verifier `verify_brev_poly_sm120.py` (`0` bare `assert`s, strict JSON, dynamic kill gates, `>=12` R5 negative controls, full receipt verification).
   - Must pass `3x -I`, `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate --guards require` (`100%`!), and `audit-check --safety-scan --include-host-hygiene` (`0` leaks!).
   - Write `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `BREV_SPEND_RECEIPT.json`, and `SHA256SUMS`.

## Hard Rules
- **ZERO Claude** (`H4`). **ZERO local GPU loading** (`K-06`). **ZERO old `Qwen2.5`!**
- **MANDATORY `BREV_INSTANCES=0` verification** in your final receipt and board post!
- Keep context `<250K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, study path, live `holoemit` `U_64` `sm_120` GB/s + `tok/J` + exactness, `XT-07`/`XT-08`/`XT-09` headline numbers across 2026 models, Brev USD spent + `BREV_INSTANCES=0`, mutate/3x-I/audit-check status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.
