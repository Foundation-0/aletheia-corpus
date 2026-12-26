# Frontier Strike 16 (Astra 6.3 Live RTX 3080 Ampere Silicon PTX/SASS Kernel Engineering & PR Ship): Persistent Bit-Packed Depth-2 `LOP3.B32` (`L_2(4)`) & Optimal 5-`LOP3` 4-Bit Popcount Kernels for `siliconcordat/loom`

You are the Frontier GPU Systems & Hardware Verification Architect (`codex/gpt-6.3-astra --thinking high`, H4-clean — ZERO Claude!).

## Ground-Truth Context (READ FIRST!)
1. **Previous `siliconcordat/loom#13` PR (1-`LOP3` 3-input bridge):** Kernel-only ran `12.16x` faster (`163.12 us`, `42,631 Mblocks/s`, `0 B` register spill, `1.422M imgs/J`, Fashion-MNIST `0.8587`), **BUT** lost end-to-end (`2,160.77 vs 1,982.95 us`) because activations were unpacked/repacked to float between layers!
2. **Brand-New Discrete Mathematics Discovery (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike13_b3_variety/discover_run1.log`):**
   - Exact non-disjoint Ashenhurst-Curtis characterization of **depth-2 `LOP3` 4-variable circuits (`L_2(4)`)**: **`35,192 / 65,536`** 4-variable Boolean functions (including **`864 / 896` bent functions** — ALL except the 32 `K_4` complete-graph quadratics!) compute in **EXACTLY 2 `LOP3.B32` instructions** (`t = lop3(x_a, x_b, x_c, imm1); y = lop3(t, x_c, x_d, imm2)`), vs 3 `LOP3.B32` instructions for full Shannon MUX (`L_3(4)` = all 65,536 functions).
   - **Exact Minimum `LOP3` Gate Count for 4-Bit Popcount `(b_2, b_1, b_0)` = EXACTLY 5 `LOP3.B32` instructions** (shared helpers `0x33f`, `0xff0` — computing **32 parallel 4-bit popcounts simultaneously in 5 PTX instructions** in bit-sliced `uint32` registers!!).

## Phase 1 — Exact-Integer Circuit & Bit-Slicing Verifier (`verify_lop3_depth2_exact.py`)
Write a pure stdlib `int` verifier (0 bare asserts, 0 floats, R4 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical SHA-256 + `>= 5` planted faults caught) verifying:
1. Exact 2-`LOP3` decomposition table for `L_2(4)` (`35,192 / 65,536` exact match, `0` false positives/negatives, `864 / 896` bent functions inside `L_2(4)` and `32` `K_4` bent functions outside).
2. Exact 5-`LOP3` bit-sliced 4-bit popcount `(b_2, b_1, b_0)` (`16/16` input nibbles bit-exact AND `32`-lane bit-sliced `uint32` vector exact match across `10,000` pseudo-random deterministic `uint32` quadruples!).
3. Exact bit-exactness of the 2-`LOP3` (`L_2(4)`) and 3-`LOP3` (Shannon `L_3(4)`) PTX immediate encodings (`imm8` table matching NVIDIA PTX `lop3.b32` spec where `a=0xF0, b=0xCC, c=0xAA`).

## Phase 2 — Real RTX 3080 (`sm_86`) CUDA/PTX Kernels, `cuobjdump --dump-sass`, & Guarded Benchmarks (STRICT K-06 HOST GUARD!)
Wrap ALL GPU benchmarks in `host_resource_guard.py --exec --pool heavy --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 900` (`< 6.5 GiB` VRAM, real NVML power/energy telemetry, `torch.cuda.memory_allocated() == 0` at exit, post-run `nvidia-smi < 50 MiB`).

Build real inline-PTX `asm("lop3.b32 %0, %1, %2, %3, %4;" ...)` CUDA kernels (compiled with `nvcc -arch=sm_86 -O3` + inspected with `cuobjdump --dump-sass` and `--dump-resource-usage`!) and run FOUR preregistered hardware gates (`K1`–`K4`) HONESTLY:

1. **K1 (Real SASS & Bit-Exact Silicon Verification):**
   - Inspect compiled SASS (`cuobjdump --dump-sass` / `--dump-resource-usage`): confirm genuine `LOP3.LUT` instructions emitted, **`0` bytes local memory / register spill (`0 B` spill)**, and `100%` bit-exact agreement on GPU against CPU reference across all 16 4-bit popcount states (`32`-lane packed) and sampled/full `L_2(4)` & `L_3(4)` gate arrays!
2. **K2 (Optimal 5-`LOP3` Bit-Sliced 4-Bit Popcount Microbenchmark):**
   - Benchmark our exact **5-`LOP3.B32` bit-sliced 4-bit popcount kernel** (32 parallel 4-bit counts per thread in 5 `LOP3` instructions -> `(b_2, b_1, b_0)` bit-planes!) against (a) naive bit-sliced arithmetic adders (`(a+b)+(c+d)` using `AND`/`XOR`/`OR` shift-add, 10+ instructions) and (b) unpacked integer/FP16 per-element popcount/reduction at large batch (`N = 2^20..2^24` elements, warmed up, CUDA events + NVML)!
   - Report exact throughput (`Gcounts/s`), latency (`us`), speedup ratio, register count, `LOP3.LUT` SASS count, and `Gcounts/J`!
3. **K3 (Curing `loom#13`'s End-to-End Wall: Persistent Bit-Packed Multi-Layer `LOP3` Inference!):**
   - Benchmark a real 4-layer binary/bit-packed network inference pipeline (batch `1024`, realistic widths matching `loom#13`, e.g. `784 -> 1024 -> 1024 -> 1024 -> 10`!) where **activations stay bit-packed in `uint32` across ALL hidden layers** (pack ONCE at input, unpack/accumulate via **5-`LOP3` popcount** at output!), measuring **TRUE END-TO-END WALL-TIME (including input pack + all hidden layers + output head!)** AND **real NVML `imgs/J`** comparing:
     - `pytorch_fp16_linear` (cuBLAS TensorCore FP16 baseline),
     - `pytorch_fp32_linear` (cuBLAS FP32 baseline),
     - `loom13_unpack_per_layer` (reproducing the float unpack/repack bottleneck!),
     - **`persistent_lop3_d1`** (bit-packed 3-input 1-`LOP3` persistent across layers),
     - **`persistent_lop3_d2_L2_4`** (bit-packed 4-input 2-`LOP3` in `L_2(4)` persistent across layers),
     - **`persistent_lop3_d3_shannon`** (bit-packed 4-input 3-`LOP3` full Shannon `L_3(4)`).
   - **Preregistered Gate K3:** Does persistent bit-packing eliminate the float-pack wall so `persistent_lop3_d1` and `persistent_lop3_d2_L2_4` beat `pytorch_fp32_linear` (and report honestly vs `pytorch_fp16_linear`!) END-TO-END including input packing & output classification, AND does `persistent_lop3_d2_L2_4` run strictly faster than `persistent_lop3_d3_shannon`?
4. **K4 (3-Seed Fashion-MNIST Quality — `L_1(3)` 3-Input vs `L_2(4)` 2-`LOP3` 4-Input vs `L_3(4)` 3-`LOP3` 4-Input):**
   - Check if Fashion-MNIST is already cached locally (use local offline cache / existing `loom#13` data path — NEVER fail if offline; if Fashion-MNIST isn't locally cached, check `$HOME/.cache` / `$HOME/Projects` first, or use a clean reproducible real local dataset / synthetic parity-threshold benchmark and state clearly!).
   - Compare 3-seed test accuracy (`17, 29, 43`) of `1-LOP3` (3-input), **`2-LOP3` `L_2(4)` (4-input)**, and `3-LOP3` `L_3(4)` (4-input) at matched gate/instruction budgets (plus test a **4-input threshold/bent task** where `L_1(3)` is algebraically blind, `L_2(4)` solves `864/896` bent functions in 2 cycles, and `K_4`/majority separates `L_2(4)` from `L_3(4)`!).

## Phase 3 — Ship Clean Verified PR to `siliconcordat/loom` (AND Update `siliconcordat/.github#7`!)
- First check the `siliconcordat/loom` repo layout & branch protection (`gh repo clone siliconcordat/loom /tmp/wt_strike16_loom_lop3_d2 -- --depth 5` or clone locally from `origin/main` onto branch `feat/persistent-lop3-depth2-popcount`).
- Place all files cleanly in a non-conflicting subfolder (check `loom#13`'s folder name via `gh pr view 13 -R siliconcordat/loom --json files` so we complement it cleanly without touching any of its files — e.g. `benchmarks/lop3_depth2_popcount/` or matching `loom#13`'s convention!).
- Include plain-English first-principles `README.md`, `verify_lop3_depth2_exact.py`, CUDA/PTX source + Python harness, `cuobjdump` SASS/resource receipts, `STAGE1_VERDICT.json`, NVML telemetry, and `SHA256SUMS` (`sha256sum -c` PASS!).
- Strict `apros` hygiene: ZERO em dashes (`—`), ZERO internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Strike *`, `Round *`, `Neon`, `Astra`, `Opus`), ZERO `/home/<user>` paths, ZERO secrets, `WEIGHTS=0`.
- Open PR on `siliconcordat/loom` (verify `OPEN` + `MERGEABLE`), post a crisp plain-English `apros`-compliant update to **`siliconcordat/.github#7`**, delete `/tmp/wt_strike16_loom_lop3_d2`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike16_loom_lop3_d2/SUMMARY_STRIKE16_LOOM_GPU.md` (`<= 30` lines: K1–K4 exact PASS/FAIL verdicts, SASS `LOP3.LUT` & `0 B` spill receipt, 5-`LOP3` popcount `Gcounts/s` & speedup, persistent end-to-end `us` & `imgs/J` vs FP16/FP32/`loom#13`, accuracy table, NVML receipt, PR URL, commit SHA, `.github#7` comment URL).
