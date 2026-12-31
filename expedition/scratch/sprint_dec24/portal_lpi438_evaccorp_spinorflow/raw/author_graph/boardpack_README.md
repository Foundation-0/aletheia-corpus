<p align="center">
  <img src="assets/boardpack_logo.png" alt="BoardPack Emblem" width="164">
</p>

# BoardPack — AOT WebGL2 + WASM Kernel Fusion Compiler & Neural Board-Game Suite

BoardPack compiles compact neural board-game models (`.ctrl1` Poincaré H³ / Möbius S² / Hybrid-ConvViT and `.mars` S² Spinor LLG + Kadanoff V-Cycle) together with freestanding C game rules and physical tabletop renderers into **single-file, zero-dependency, offline `.html` applications** (110–260 KiB each) built end-to-end with **Bazel**.

Every standalone HTML embeds its compressed neural weights, AOT-fused WebGL2 GLSL ES 3.00 shaders, zero-import WASM SIMD128 rules + 3-wave Async PBO PUCT MCTS engine, interactive 1-turn board replays with transcript import/export, empirical Elo scaling curves, and an illustrated 4-step *How to Play* guide — with **zero external URLs, zero PII, zero WASM imports, and bit-verified GPU ↔ WASM FP32 parity (`glErr=0`)**.

---

## Repository Architecture

The codebase cleanly separates the **engine + kernel fusion compiler** from **each board game instance**:

```text
.
├── MODULE.bazel                 # Bzlmod configuration & auto-discovered Python/Zig toolchain
├── bzl/
│   ├── toolchain.bzl            # Cross-platform Bzlmod extension (@boardpack_tools)
│   └── boardpack.bzl            # Starlark rules: boardpack_fuse, boardpack_wasm, boardpack_pack,
│                                #   boardpack_audit_test, boardpack_rules_test, boardpack_game
├── engine/                      # <<< ENGINE + WEBGL2/WASM KERNEL FUSION COMPILER >>>
│   ├── compiler/                # Multi-pass AOT IR, vertical/MRT fusion passes, GLSL/WASM codegen & CLI
│   │   ├── ir.py                # Typed tensor-operator DAG IR & FusionReport telemetry
│   │   ├── ctrl1_fusion.py      # Poincaré H³ / Ctrl1 AOT WebGL2+WASM fusion pipeline
│   │   ├── marsv4_fusion.py     # MarsV4 S² Spinor AOT WebGL2+WASM fusion pipeline
│   │   ├── wasm_codegen.py      # Zig wasm32-freestanding SIMD128 driver & section auditor
│   │   ├── cli.py               # Hermetic Bazel CLI (fuse, compile-wasm, pack, audit, gallery, rules-test)
│   │   └── runfiles_exec.py     # Cross-platform Bazel runfiles manifest runner
│   ├── runtime/                 # Freestanding zero-import C/WASM SIMD128 headers
│   │   ├── bp_sdk.h             # 7-hook public plugin C interface
│   │   ├── bp_sdk_main.h        # Standard WASM exports & optional native C RL bridge
│   │   ├── ctrl1_common.h       # Specialized SIMD128 evaluator & L1-hot GPU plane packer
│   │   └── ctrl1_mcts.h         # 3-wave Async PBO SIMD128 PUCT MCTS + cached vis_pol + TT + LCB + PV
│   ├── web/                     # Game-agnostic tabletop UI shell, tutorial modal & parity harness
│   ├── sdk/                     # Checkpoint parsers, quantization packers, PII auditor & calibration
│   └── tests/                   # Fusion compiler unit tests (//engine/tests:fusion_compiler_test)
├── games/                       # <<< 8 SELF-CONTAINED BOARD GAME INSTANCES >>>
│   ├── BUILD.bazel              # //games:suite (8 HTMLs + gallery) and //games:publish
│   ├── othello/                 # MarsV4 H4 · Othello 8×8 (+ exact α-β endgame solver)
│   ├── chess/                   # Poincaré H³ 130K · FIDE Chess 8×8 (+ Mate-in-2 solver)
│   ├── go9/                     # Poincaré H³ 32K + 2D Loxo-Rel · Go 9×9 (Chinese 7.5 Komi)
│   ├── hex9/                    # Poincaré H³ 32K · Hex 9×9 (+ Pie rule & 1-ply connection solver)
│   ├── hex11/                   # Poincaré H³ 32K + 2D Loxo-Rel · Hex 11×11
│   ├── connect4/                # Poincaré H³ 18K · Connect Four 6×7 (+ Win/Block solver)
│   ├── tak/                     # Poincaré H³ 18K · Tak 5×5 (stacks, walls, capstones & Tak check)
│   └── santorini/               # Poincaré H³ 18K · Santorini 5×5 (360° rotatable isometric 3D diorama)
└── web/                         # Published standalone offline HTML builds + gallery index.html
```

---

## WebGL2 + WASM Kernel Fusion Compiler (`BoardPack-Fusion-3.0`)

At Bazel build time (`boardpack_fuse`), the compiler ingests each game's exact checkpoint, builds a typed operator DAG, runs a sequence of lossless FP32 optimization passes, and emits **both** a specialized WebGL2 GLSL ES 3.00 runtime and a model-specialized `bp_fused_config.h` WASM SIMD128 header:

1. **Dual-Spinor 4-MRT Tensor Packing (`dual_spinor_4mrt_packing`)**: Splits spatial activations across paired even/odd half-height textures (`Hs/2`), halving fragment count and cutting activation texture bandwidth by `2×` across `Stem`, `DW5`, `SpatialMix`, `SpatialUpd`, and `W_dn + MlpUpd`.
2. **Transposed 4-Row Dense `RGBA32F` Weight Packing (`transposed_vec4_weights`, `BP_FUSED_TRANSPOSED_W`)**: Transposes `tWqkv` (`W=D, H=3·Da4`) and zero-padded `tWgu` (`W=D, H=2·dff16·4`) to eliminate wasted `.w` channels — cutting QKV/SwiGLU weight fetches & texture footprint by `25%`, replacing scalar `dot` + indexed `vec4[t]` writes with pure register `vec4` FMA, and making `SwiGLU` 100% branch-free across all `d_ff` dimensions.
3. **Vertical Operator Fusion (`fuse_pw_wo`, `fuse_pool_se1`, `fuse_se2_spatial_upd`)**:
   - Fuses Pointwise `1×1` directly into `W_o` (`SpatialMix`, with hoisted even/odd branch), eliminating `K` FBO passes and the `tPwOut` VRAM round-trip.
   - Fuses channel mean/std pooling directly into warp-uniform `SE1` (`FusedPoolSE1`, branchless unrolled when `se_r % 4 == 0`), eliminating `K` per-tick `PoolStats` FBO switches.
   - Fuses `SE2` gating directly into `SpatialUpd + NextMlpScale`, eliminating `K` tiny FBO switches and `tSeGb`.
4. **Shared-KV Multi-Query MRT Attention (`dual_query_shared_kv_attn` / `quad_query_shared_kv_micro_attn`)**: Tiles 2 adjacent query sites into 4-MRT outputs in `.ctrl1` (`2×` fewer `K/V` loads + `4×` fewer `j4` rel fetches) and tiles **4 query squares** into 4-MRT outputs (`W=16, H=B·24`) in MarsV4 `MicroAttn` (`4×` fewer `O(64²)` `Scur` loads & fragments across all 9 micro ticks).
5. **Algebraic Loxo2D Constant Folding (`const_fold_and_dce`)**: Precomputes `(tanh(φ), sech(φ), log(½(1+e⁻²φ)) - δ·d)` once into an `RGBA32F` LUT, making 2D Loxo-Rel attention completely branch-free with zero `exp(-φ)` evaluations in the `O(N²)` inner loop. Also folds `SA[K]`, `SM[K]`, `CH[Hs]`, and policy biases directly into GLSL constants.
6. **Dead-Op Elimination & Epilogue Fusion**: Strips bilinear `POL_RANK` loops when weights are zero (Tak, Santorini) and fuses `FinalPool + ValAux` directly into `pOut` (`175 → 67` draws, `-61.7%`); emits 4-row fused Chess policy readout (`dot_row4`).
7. **Static Texture-Unit Register Allocation & State Elision**: Pins all tick-loop static weight textures to dedicated WebGL2 units (`6..15`), binds sampler uniforms once at link time (eliminating `237` `gl.uniform1i` calls/batch on MarsV4), and caches dynamic binds/programs/viewports.
8. **WASM SIMD128 MCTS + Triple-Buffered 3-Wave Async PBO (`B = 256`)**: Tightens static buffers in `bp_fused_config.h`, vectorizes PUCT child selection (4 edges/iter) and `bp_expf4` softmax priors with WASM SIMD128 (`v128_t`), incrementally caches `vis_pol` in backprop, accelerates Go 9×9 move generation via `ctz` empty-bitboard scan, and overlaps CPU tree expansion with GPU inference across a 3-wave PBO ring (`maxB = 256`, automatically clamped to `gl.MAX_TEXTURE_SIZE` on smaller GPUs).

---

## Verified Benchmarks & Bit-Exact GPU ↔ WASM Parity

Measured live in Chrome WebGL2 (`NVIDIA GeForce RTX 5090`, 0 console errors across all 8 games + gallery, warm MCTS search with **BoardPack-Fusion-3.0** 3-wave Async PBO at `B = 256`):

| Game Instance | Model & Params | Standalone HTML | Draws (Unfused → Fused) | Frags Saved | GPU ↔ WASM FP32 Parity | Live Throughput |
|---|---|---:|---|---:|---|---:|
| **Connect Four (6×7)** | Poincaré H³ · 18,195 | 109.5 KiB | `175 → 69` (`-60.6%`) | `-73.8%` | `PASS · glErr=0 · ΔV=0.00e+0 · ΔLogit=5.96e-8` | **553,633 sims/s** |
| **Santorini 5×5 (3D)** | Poincaré H³ · 18,431 | 123.8 KiB | `175 → 67` (`-61.7%`) | `-73.9%` | `PASS · glErr=0 · ΔV=2.38e-7 · ΔLogit=1.31e-6` | **282,551 sims/s** |
| **Tak 5×5** | Poincaré H³ · 18,431 | 119.2 KiB | `175 → 67` (`-61.7%`) | `-73.9%` | `PASS · glErr=0 · ΔV=2.09e-7 · ΔLogit=1.13e-6` | **262,726 sims/s** |
| **Hex 9×9** | Poincaré H³ · 30,277 | 133.8 KiB | `175 → 69` (`-60.6%`) | `-74.0%` | `PASS · glErr=0 · ΔV=2.98e-8 · ΔLogit=7.63e-6` | **153,125 sims/s** |
| **Go 9×9 (Loxo2D)** | Poincaré H³ · 30,205 | 132.8 KiB | `175 → 69` (`-60.6%`) | `-74.0%` | `PASS · glErr=0 · ΔV=3.61e-7 · ΔLogit=1.10e-5` | **139,799 sims/s** |
| **Othello 8×8** | MarsV4 H4 · 32,666 | 250.4 KiB | `87 → 47` (`-46.0%`) | `-37.2%` | `PASS · glErr=0 · ΔV=5.96e-8 · ΔLogit=3.43e-5` | **115,274 sims/s** |
| **Chess 8×8 (130K)** | Poincaré H³ · 127,703 | 259.9 KiB | `175 → 69` (`-60.6%`) | `-73.8%` | `PASS · glErr=0 · ΔV=7.26e-8 · ΔPol=8.52e-6` | **79,891 sims/s** |
| **Hex 11×11 (Loxo2D)** | Poincaré H³ · 30,281 | 134.3 KiB | `175 → 69` (`-60.6%`) | `-74.0%` | `PASS · glErr=0 · ΔV=3.58e-7 · ΔLogit=1.57e-5` | **69,613 sims/s** |

Combined 8-game offline suite size: **1,263.7 KiB** (1.23 MiB total).

---

## Quick Start with Bazel

### Prerequisites
- **Bazel 9+** (Bzlmod enabled)
- **Python 3.10+ with NumPy** (auto-discovered from `.venv` or `PATH`; override via `BOARDPACK_PYTHON`)
- **Zig C Compiler** (`zig` on `PATH` or `uvx` with `ziglang`; override via `BOARDPACK_ZIG`)

### Build, Test & Publish

```bash
# Build all 8 fused standalone HTML tabletop games + gallery index.html
bazel build //games:suite

# Build a single game instance (fuses kernels -> compiles WASM -> bundles HTML)
bazel build //games/santorini:santorini
bazel build //games/chess:chess

# Run all 17 Bazel tests (fusion compiler unit tests + 8 native C rules tests + 8 zero-PII/WASM audits)
bazel test //engine/... //games/...

# Publish all 9 standalone offline HTML files into ./web/
bazel run //games:publish
```

Open `web/index.html` (or any individual `web/*.html` file directly from disk or a static HTTP server) in any WebGL2-capable browser — works completely offline.

### Board Replays & Transcript Import
Every game includes an integrated replay bar directly under the board and clickable move history:
- **1-turn stepping & playback**: Use `|<`, `‹`, `▶ / ❚❚`, `›`, `>|`, the scrubber slider, clickable moves in the **Moves** tab, or keyboard shortcuts (`←`, `→`, `Home`, `End`) to inspect or animate any turn with full piece motion and sound (plus `0.5× / 1× / 2×` speed).
- **One-turn branching**: Play a move directly on the board from any paused replay position (or click **Play Here**) to branch and continue immediately from that turn.
- **Transcript import/export**: Use **Copy Transcript** and **Load / Load Transcript** to share or replay complete games across all 8 board games.

### Deploying to GitHub Pages
This repository is preconfigured to publish `web/` via GitHub Actions ([`.github/workflows/pages.yml`](.github/workflows/pages.yml), [`web/.nojekyll`](web/.nojekyll), and [`web/robots.txt`](web/robots.txt)):
1. Push the repository to GitHub (default branch `main`).
2. In your repository **Settings → Pages**, set **Source** to **GitHub Actions**.
3. The **Deploy BoardPack to GitHub Pages** workflow will automatically publish `web/` on every push to `main` (or via manual **Run workflow** dispatch).

---

## Adding Your Own Board Game Instance

1. Create a folder `games/mygame/` containing:
   - `game.c` — implement the 7 hooks in `engine/runtime/bp_sdk.h` and `#include "bp_sdk_main.h"` at the bottom.
   - `board.js` (+ optional `board.css`) — implement `window.BoardAdapter` (`init`, `getState`, `render`, `playMove`, `reset`, `replayHistory`, `prepareMctsReset`, `trySolver`, `evalFromP1`, `formatMargin`, `formatMove`, `runParityTest`).
   - `plugin.json` & `tutorial.json` — declarative game metadata and illustrated 4-step *How to Play* guide.
   - `model.ctrl1` — trained checkpoint (see `games/connect4/train_export.py` or `games/santorini/train_export.py` for an export template).
   - `rules_test.c` — native C rules assertions.
2. Add a 9-line `games/mygame/BUILD.bazel`:
   ```starlark
   load("//bzl:boardpack.bzl", "boardpack_game")

   boardpack_game(
       name = "mygame",
       checkpoint = "model.ctrl1",
       extra_css = "board.css",
       max_batch = 256,
       model_name = "Poincaré H3",
       output_html = "mygame_poincare.html",
   )
   ```
3. Build and test immediately with Bazel:
   ```bash
   bazel build //games/mygame:mygame
   bazel test //games/mygame/...
   ```

---

## Security, Privacy & Verification Guarantees

Every game build is automatically gated by `boardpack_audit_test` in Bazel, which decompresses the final HTML bundle and asserts:
- **Zero PII / Local Paths**: No usernames, home directories, workspace paths, or email addresses anywhere in HTML, CSS, JS, JSON config, or WASM.
- **Zero External Network Calls**: No `http://` or `https://` URLs (outside standard inline SVG XMLNS).
- **Zero WASM Imports & Custom Sections**: Verified directly on the compiled binary (`wasm32-freestanding`, `-Wl,--strip-all`).
- **Native Rules Correctness**: Every game runs an independent native C test binary (including Chess FIDE `perft(1..3) = 20 / 400 / 8,902`, Othello SWAR flips, Go Tromp-Taylor pass termination, Hex union-find chains, Connect Four all 4 win axes, Tak opening swap, and Santorini Level-3 climb victory).

---

## License

Source-available under the **MIT + NO CLAUDE License (MITNC-1.0)** (`SPDX-License-Identifier: LicenseRef-MITNC-1.0`) — see [LICENSE](LICENSE).
