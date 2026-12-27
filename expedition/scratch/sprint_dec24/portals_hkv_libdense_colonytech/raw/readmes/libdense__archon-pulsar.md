# archon-pulsar

**`glean 0.10.1` (`b7a15c8`)-native `< 3.00B` Pure-Softspace Improved-Pulsar agentic architecture (`archon_2p85b_max`: `2.8547B` total, `768` Pulsar `N2` micro-skills = `512` pre-crystallized `SC-049` expanded grammar/AST + `256` dynamic language, `1.564 GiB` `H32-E8V` footprint) targeting `#1` dominance on `OpenEvals/local-llm-leaderboard` via `jolt`.**

All **34 closed worlds** (`8` native `law/*.lean` + `26` composed sibling worlds from `glean-jolt`, `glean-train`, `glean-deck`, `glean-codec`, `glean-hologlyph`, `psheaf`) are compiled and sealed locally via single-shot `glean --law-batch --opt --law-cuda --cuda-occ --seal --if-changed` (`closed: true, cuda_occ: true, foreign: []`, zero hand-written `_back()` inverses, zero Python `.inc` regex shims), composed via per-slice `GLEAN_SAID_*` guards.

## Wave E-C (Campaigns `E01–E05` Silicon-Saturated 3-Stage IMMA-SP, Persistent Work-Stealing, `K=8` Coalesced `Bwd-W`/Muon + `N2` Rank-192, `0.000`-Jump Homotopy Lift & Mithsteel DP/Offload) Verified Status

- **34/34 Closed `glean@b7a15c8` Worlds Recompiled, Re-Sealed & 10-Way Verified (`receipts/phase0_glean_8worlds_parity.json`):**
  - Newly integrated 3 Wave E-A worlds: `deck_e02_prefix_share_pack` (`glean-deck@1defd9a`), `train_e03_coalesced_bwdw_n2` (`glean-train@c1f1992`), `codec_e04_homotopy_lift` (`glean-codec@8d0827b`).
  - Live `sm_86` SASS (`archon_cuda_sm86`, `118` kernels): **`9,529` `LOP3.LUT`** instructions, **`vault.lean:jump_rotors` auto-collapsed to O(1) `rungs` CUDA kernel (`18` regs `<= 18`)**, `0` FMA, `0` `sm_75 LDGSTS`, `0 B` stack/spills, `sm_86 <= 40` regs, `sm_75 <= 64` regs.
  - 10-way bit-exact parity (`gcc -O3/-O0`, `clang-19 -O3/ASan+UBSan`, `-DGLEAN_TRUE` `284/284` checks `0` wrong, `0`-import `wasm32` `250,335 B`, live RTX 3070 `sm_86`, `sm_75` cubin): `native=2eac265a9916ecd7`, `stack=ec4acbf188137125`, `combined=6f9ac3bd6a4832f8`, `mdl_m02=48fa7f098275e7f3`.
- **Live RTX 3070 Composed `E01–E05` Bench (`receipts/archon_train_bench_sm86.json`, modular `native/bench_e01_e05_saturated.cuh` directly `#include`-ing `pure-softspace-ai-training@19fca56` with zero kernel duplication; `144.07 MiB` `E01–E05` slab / `153.68 MiB` peak concurrent `<= 160 MiB` VRAM, `0 B` hot disk, `0` `cudaMemset`, `HWM1` + live 1-bit tamper abort NC PASS; `88` kernels, `sm_86 max 40` regs, `sm_75 max 64` regs, `0 B` spills):**
  - **Pure `E01` 3-Stage Fused QKV/GateUp IMMA-SP:** **`205.95` raw silicon TOPS** (`31.67%` of `650.40 TOPS` physical ceiling), `144 -> 64` fused launches (`2.25×` launch cut), `1.16×` pure fused vs unfused 9-launch layer, `0` CPU ref mismatches, `0` bad `-8` nibs.
  - **`E02` + `E03` Silicon Invariants:** `0` `.share` mismatches (`37.5%` dedup), `0` persistent work-steal mismatches (`384` awake tiles, `0` dead tiles, `0` visit errs), `0` `K=8` linear drift errs (`6.30×` `Bwd-W`/Muon speedup: `2.236 ms -> 0.355 ms`), `5.59×` `N2` rank-192 bwd speedup (`5.33×` param cut), `0.000e+00` `SC-049` crosstalk, `0` `N5` rollback bit errs.
  - **5-Mode Composed Shootout (`R01–R05` & `D01–D07` preserved):**
    1. **`R01–R05` Live Baseline:** `19.678 ms` GPU (`208.2k tok/s`, `1.00×`).
    2. **`D01–D07` Full Density Baseline:** `8.767 ms` GPU (`467.2k tok/s`, `2.24×`).
    3. **`E01–E05` Lossless Exact (`E01` + `.share` + `K=8`):** **`9.715 ms`** GPU (`421.6k tok/s`, **`2.03×`** vs `R01–R05`, **`1.65×`** vs `D01` Lossless, `parity_err = 0.0`).
    4. **`E01–E05` Full Saturated (`+` work-steal + `N2` rank-192 + `E04` `512` expanded grammar/AST crystals):** **`5.143 ms`** GPU (`796.5k tok/s`, **`3.83×`** vs `R01–R05`, **`1.70×`** vs `D01–D07` Full, **`8.10×`** vs `M05`).
    5. **Honest `T5` Max-Entropy Control (`0%` `.share`, `0%` sleep):** `8.631 ms` trunk / `12.544 ms` step (**`1.75×`** lossless trunk vs `R03`, **`1.57×`** step vs `R01–R05`, `0` false skips).
- **Live Fail-Closed `134M` / `328M` / `942M` Held-Out Validation-Loss & `0.000`-Jump Homotopy A/B Gate (`receipts/archon_ab_e01_e05_gate.json`, modular `native/archon_ab_e01_e05.cuh`, `44.42 MiB` VRAM, `0 B` hot disk, `38` kernels, `sm_86 max 39` regs, `sm_75 max 38` regs, `0 B` spills; `M05` & `D01–D07` gates preserved with 0 regressions):**
  - **`134M`-proxy (`d=768, L=4`, unseen held-out val):** `Control (D01–D07)` `val_loss 2.105073` (`208.42 ms`, grammar `81.25%`) → **`E-Lossless`** `val_loss 2.076956` (**`1.242×`** wall-clock to target loss, `8` `K=8` fires, `PROMOTE`) → **`E-Full`** `val_loss 1.540594`, **`100.00%` grammar/AST pass@1**, **`11.213×`** wall-clock to target loss (incl. `+3.41 ms` `E04` crystal), **`lift_loss_jump = 0.000000`** (`1.578426 -> 1.578426`), `2` spikes rolled back (`0` bit errs), **`PROMOTE`**.
  - **`328M`-proxy (`d=1024, L=6`, unseen held-out val):** `Control (D01–D07)` `val_loss 2.105188` (`282.95 ms`, grammar `80.47%`) → **`E-Lossless`** `val_loss 2.081690` (**`1.332×`** wall-clock to target loss, `PROMOTE`) → **`E-Full`** `val_loss 1.546827`, **`100.00%` grammar/AST pass@1**, **`12.796×`** wall-clock to target loss (incl. `+3.41 ms` crystal), **`lift_loss_jump = 0.000000`** (`1.558444 -> 1.558444`), **`PROMOTE`**.
  - **`942M`-proxy (`d=1536, L=8`, unseen held-out val):** `Control (D01–D07)` `val_loss 2.098177` (`394.62 ms`, grammar `91.41%`) → **`E-Lossless`** `val_loss 2.087297` (**`1.328×`** wall-clock to target loss, `PROMOTE`) → **`E-Full`** `val_loss 1.440959`, **`100.00%` grammar/AST pass@1**, **`14.977×`** wall-clock to target loss (incl. `+3.41 ms` crystal), **`lift_loss_jump = 0.000000`** (`1.443118 -> 1.443118`), **`PROMOTE`**.
- **Pure-kernel Lean `4.37.1` proof spine (`proofs/ArchonPulsarProofs.lean`):** `28/28` theorems (`AP1–AP27`, `1.59 s < 5 s`, `-DwarningAsError=true`, `0 sorry`, `0` custom axioms, `0 native_decide`, `0 Mathlib`), adding `AP23–AP27` covering `E01–E05`.
- **`SoftspaceOracle v7 --strict-zero-lut --require-hwm1`:** `16/16` source files + `0`-import WASM PASS (`10000 bp`, `v=[]`, `bn=[]`).

## `INV-5`-Separated Roofline-Honest End-to-End Wall-Clock Ledger (`Archon-Pulsar-2.85B`, `E01–E05`)

*(Zero double-counting: conservative step-only rates NEVER multiply live A/B target-loss ratios (`receipts/archon_ab_e01_e05_gate.json` reported separately). Physical RTX 3070 ceiling: `650.40 TOPS` | Measured `E01` raw silicon: `205.95 TOPS` | Live algorithmic work-elimination ratio: `2.03×` Lossless / `3.83×` Full Saturated / `1.57×` step (`1.75×` trunk) T5 Max-Entropy | Orthogonal physical cuts: `E04` early-40% `942M -> 2.85B` homotopy (`0.000` jump, `1.295×` FLOP cut), `E05` `QbitMithsteelDpSync` (`0.800× -> 0.961×` = `1.201×` cloud DP boost) + `HomelabCpuFixedPhaseOffloader` (`3.66 h -> 0.70 h` 12-thread CPU / `0.61 h` 5-node homelab) | Virtual cavity scale: `512` expanded grammar/AST skills crystallized at `472.0 Gevals/s` in `3.41 ms` + `1,024`-branch cavity.)*

| Deployment (`E01–E05` Full Saturated + `E04` Homotopy + `E05` DP/Offload) | Fixed Local Phases (`E05` CPU / Homelab) | Phase 2 (`22B` high-density) | Phase 2 (`100B` tokens) | Phase 2 (`250B` tokens) | Cloud Cost (`22B / 100B / 250B`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| **100% Local `1× RTX 3070`** (`189.8k` step / `245.7k` w/ `E04`; Lossless `104.4k`) | `0.70 h` / `0.61 h` | `24.9 h` (`25.6 h` E2E; step-only `32.2 h`, Lossless `58.5 h`) | `113.0 h` (`113.7 h` E2E) | `282.6 h` (`283.3 h` E2E) | **`$0`** |
| **Hybrid `3070` + `8× H100 SXM` burst** (`8.05M` step / `10.42M` w/ `E04`, `0.961×` DP) | `0.70 h` / `0.61 h` | `0.59 h` (**`1.29 h`** E2E; step-only `0.76 h`) | `2.67 h` (**`3.37 h`** E2E) | `6.66 h` (**`7.37 h`** E2E) | `$12–$16 / $53–$75 / $133–$187` |
| **Hybrid `3070` + `8× B200` burst** (`36.60M` step / `47.39M` w/ `E04`, `0.961×` DP) | `0.70 h` / `0.61 h` | `0.13 h` (**`0.83 h`** E2E; step-only `0.17 h`) | `0.59 h` (**`1.29 h`** E2E) | `1.47 h` (**`2.17 h`** E2E) | `$5–$7 / $23–$33 / $59–$82` |

## Verify

```bash
make -j12 verify
```
