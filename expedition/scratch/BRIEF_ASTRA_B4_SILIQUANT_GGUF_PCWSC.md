# Astra Build 4 (`PRODUCTION_SYSTEM`): SiliQuant Native GGUF v3 Bridge, Wishart-Protected (`PC-WSC`) Direct `Q4_K` C11 Quantizer & `E8Y`/`Q4_K`/`PRQ`/`E2M1->E4M3` Distortion Oracle

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: One condensed PR on Moissanite-Labs/siliquant (feat/gguf-pcwsc-bridge) implementing a zero-dependency bit-exact GGUF v3 writer/reader, a C11-accelerated Wishart-regularized (H_a = H + aI) direct Q4_K quantizer + SQ4_E8Y-to-GGUF bridge unlocking native llama.cpp/ollama deployment, and a matched-bit-budget distortion/throughput oracle comparing RTN Q4_K, PC-WSC Q4_K, SQ4_E8Y, Piecewise-Rational Quantization (PRQ), and 5-instruction E2M1->E4M3 FP4-to-FP8 dequantization.
WHY_FRONTIER_ULTRA: Combining exact llama.cpp block_q4_K 144-byte super-block bit packing with Wishart-regularized Cholesky/Hessian error compensation (H_a = H + aI) in portable C11 while proving bit-exact GGUF v3 parity and quantitatively mapping the exact distortion-vs-ecosystem Pareto frontier against E8 lattice quantization, piecewise-rational codebooks, and FP4-to-FP8 bit-level dequantization requires deep quantization theory, numerical linear algebra, and low-level systems engineering.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero duplicate PRs; directly bridges SiliQuant's Wishart-protected quantization onto the dominant GGUF/llama.cpp distribution format to unlock real downstream adoption on flagship models.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/siliquant-gguf` on fresh branch `feat/gguf-pcwsc-bridge` off `origin/main` (`Moissanite-Labs/siliquant`). Do NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` (`feat/sq4-e8y-fused-linear`, PR #151).
- **Host Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX GPU has Xid 119, NEVER invoke CUDA!), peak RAM strictly `< 1.5 GiB` (benchmark on realistic synthetic single-layer weight matrices like `1024x1024`, `4096x1024`, `4096x4096` — NEVER load multi-GB LLM checkpoints into RAM!). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `python3 -I -B`.
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0` (do NOT commit binary `.gguf` or `.safetensors` artifacts!), zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`Track S*`/`P573`), natural prose in PR/README/code.
- **Inspect Existing Code First:** Inspect `siliquant/`, `Makefile`, `tests/`, and `git log -n 5 --oneline` in `[REDACTED_SECRET:unix_home_path]/Projects/siliquant-gguf` to align cleanly with the repo's exact conventions, C11 build style, and `PC-WSC` / `SQ4_E8Y` APIs.

## Core Technical Deliverables
1. **Zero-Dependency Bit-Exact GGUF v3 Writer & Independent Reader:**
   - Implement a clean, pure-Python + C11-compatible GGUF v3 binary writer and independent zero-shared-code binary parser supporting GGUF v3 header (`GGUF`, version 3), KV metadata types (scalars, strings, arrays), 32-byte tensor data alignment, and exact `llama.cpp` tensor types:
     - `GGML_TYPE_Q4_K` (type id `12`, `QK_K = 256`, `144` bytes per super-block: `fp16 d`, `fp16 dmin`, `uint8 scales[12]` with exact 6-bit scale/min packing, `uint8 qs[128]` with exact low/high nibble ordering for the 4×64-weight chunks!),
     - `GGML_TYPE_Q4_0` (type id `2`, `QK4_0 = 32`, `18` bytes per block),
     - `GGML_TYPE_Q8_0` (type id `8`, `QK8_0 = 32`, `34` bytes per block),
     - `GGML_TYPE_F16` (`1`) and `GGML_TYPE_F32` (`0`).
   - Verify exact binary layout parity (struct byte sizes, 6-bit `get_scale_min_k4` bit-unpacking, nibble ordering, round-trip SHA-256 & exact dequantization parity; cross-check against installed `gguf` Python package if present, plus an independent reference oracle!).

2. **Wishart-Protected (`PC-WSC`, $H_a = H + aI$) Direct `Q4_K` Quantizer + C11 Fast Kernel & `SQ4_E8Y`→GGUF Bridge:**
   - Standard RTN `Q4_K` suffers severe distortion on ill-conditioned / spiked-outlier activation Hessians (`cond >= 10^4`, e.g., `Qwen3.5` and `Gemma-4` sandwich post-norm layers).
   - Implement a **Wishart-regularized `PC-WSC` (`H_a = H + a I`, default `a = 0.15` scaled to trace) block-wise Hessian-compensated `Q4_K` quantizer** (exact Cholesky inverse error feedback + importance-weighted 6-bit super-block scale/min optimization) that outputs **100% standard `llama.cpp`-runnable `GGML_TYPE_Q4_K` super-blocks** (`4.5 bpw`)!
   - Implement a portable **C11 kernel** (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean, ctypes bridge) for fast `Q4_K` quantization, packing, and dequantization + a streaming safetensors/tensor-dict -> `.gguf` CLI/API converter (supporting both raw FP32/BF16/FP16 weights with optional Wishart Hessian/imatrix AND direct re-export from `SQ4_E8Y`-dequantized layers into standard GGUF `Q4_K`/`Q8_0`!).
   - Verify exact C11-vs-Python numerical parity (`< 1e-6` or bit-exact packed bytes) and measure CPU packing & dequantization throughput (`Mparams/s` and `MB/s`).

3. **Matched-Bit-Budget Frontier Quantization Oracle (Strict Win-vs-Obstruction Honesty):**
   - Run a deterministic, reproducible CPU benchmark across BOTH well-conditioned Gaussian matrices AND ill-conditioned spiked-Wishart / heavy-outlier layers (`cond = 10^4`, sandwich-norm heavy tails, matched `4.5 bpw` / 4-bit family):
     1. **RTN `Q4_K`** (baseline `4.50 bpw`),
     2. **`PC-WSC` Wishart-Protected `Q4_K`** (`4.50 bpw`, standard `llama.cpp` compatible),
     3. **`SQ4_E8Y` (`E8` lattice)** (`4.50 bpw` reference, using repo's `E8` quantizer or exact Coset/E8 lattice oracle),
     4. **Piecewise-Rational Quantization (`PRQ`)** (rational-grid nonlinear 4-bit codebook with exact rational LUT evaluation),
     5. **Hopper-style 5-instruction `E2M1 -> E4M3` FP4-to-FP8 dequantization** (exact IEEE/OCP MXFP4 `E2M1` to `E4M3` bit-manipulation map verified exhaustively across all 16 4-bit patterns `0..15`, checking exact 0-ULP equivalence vs float reference and distortion vs `Q4_K`/`E8Y`!).
   - Measure exact Hessian-weighted error $\operatorname{tr}(\Delta W H_a \Delta W^\top) / \operatorname{tr}(W H_a W^\top)$, relative Frobenius error, worst-row error, and CPU C11 throughput. Report exact wins AND exact obstructions honestly (e.g., how much of `SQ4_E8Y`'s gain `PC-WSC Q4_K` captures while remaining 100% drop-in `llama.cpp` compatible, and where `E8Y` or `PRQ` strictly dominates or loses!).

4. **Full Verification & Condensed PR:**
   - Pass all existing + new tests in 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library modules).
   - Build & test C11 library with `-O3 -Wall -Wextra -Werror` AND ASan/UBSan (`-fsanitize=address,undefined`).
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` (`PASS`, `0` secrets, `0` host paths, `WEIGHTS=0`).
   - Commit cleanly on `feat/gguf-pcwsc-bridge`, push to `origin`, and open **ONE condensed PR** on `Moissanite-Labs/siliquant`.

## Deliverable
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B4_SILIQUANT_GGUF_DEC12.md` with: PR URL + commit SHA, exact GGUF v3 `Q4_K`/`Q4_0`/`Q8_0` round-trip & C11 throughput numbers, full head-to-head distortion table (`RTN Q4_K` vs `PC-WSC Q4_K` vs `SQ4_E8Y` vs `PRQ` vs `E2M1->E4M3` across Gaussian and spiked-Wishart layers), exact `16/16` `E2M1->E4M3` bit-map verification, and 3-mode + ASan/UBSan + `audit-check` verdicts.
