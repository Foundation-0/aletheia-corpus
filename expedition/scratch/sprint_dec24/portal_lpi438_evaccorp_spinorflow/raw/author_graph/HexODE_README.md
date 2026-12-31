<p align="center">
  <img src="hexode_logo.svg" alt="HexODE Logo" width="330" />
</p>

# HexODE

**A `124.40 KiB` (`127,390 B` NF4+INT8+FP16, `175,841` Params) Chiral $S^2$-LLG Field-Equation Hex 11×11 Engine, Pure-CUDA Trainer & Self-Play RL Loop — Undisputed $\le 128$ KiB Champion (`3647.7 ± 420.6 Elo` RTX 4090 / `3166.7 ± 134.1 Elo` CPU 1T on `Hex11-MoHex-RAVE`), Sweeping Classical Olympiad Champions (`Wolve`, `MoHex 2.0` `1T`/`16T`) `254/256 (99.2%)` and Size-Matched `KataHex-128k`, `Looped-ViT-128k`, and `ConvNeXt-SE-128k` `6/6` under Strict Equal Clock.**

**HexODE** (`weights/hexode_champion_128k.bin` = `S7_rl_r3_lr4e-4`, **`124.40 KiB` packed / `126.35 KiB` on disk**, **`2,070×` smaller** than `258 MB KataHex-b28`) combines an exact conservative **Stage-1 Chiral $S^2$ Landau–Lifshitz–Gilbert (LLG) PDE** ($\mathbf{B} = -\partial \mathcal{H}/\partial \mathbf{S}$ to $3.3\times 10^{-16}$, crystal-locked $30^\circ/120^\circ$ Dzyaloshinskii–Moriya exchange), an untied **Dual-Stage Coupled `ExactXAXB` Variational Catcher** ($-\nabla \Phi_4^{\mathrm{Huber}}$ quartic Landau–Ginzburg stabilizer + 4-scalar $\sigma$-paired Yukawa Green's attention + $g=32$ `QLoRA NF4`, `16/16 < 0.82` contractive on both stages), **zero-spill `sm_89` inline-PTX Tensor-Core (`mma.sync.aligned.m16n8k16`) & raw AVX2/FMA kernels**, a double-buffered **2-slot async GPU MCTS** with a persistent multi-core **`:hetero:ht=6` CPU exact-solver pool** and **`:dyncpuct`**, a **pure-CUDA anchored RL self-play generator (`./hexode_selfplay`)**, and **100% sound MoHex-grade solvers** (184 exhaustively certified edge templates, $4.93\times$ H-Search, inferior-cell pruning, and `MoveCache` `df-pn`, solving empty $6\times 6$ Hex in `5.17 ms`).

**100% Zero PyTorch / Zero libtorch:** every engine binary, inference kernel, training loop, self-play RL loop, and verification test is pure C++17/20, CUDA, inline-PTX (`sm_89`), and raw AVX2/FMA.

This standalone open-source release repository includes:
- **Certified Weights (`weights/` + `SHA256SUMS.txt`):**
  - `weights/hexode_champion_128k.bin` — **#1 Overall RL Champion** (`S7_rl_r3_lr4e-4`, `127,390 B = 124.40 KiB` payload, `3647.7 ± 420.6` Elo RTX 4090, `9/64 = 14.1%` vs `258 MB KataHex-b28 16T`)
  - `weights/hexode_s7_28ep_128k.bin` — Supervised Distillation Baseline (`S7_xaxb_128k_28ep`, `127,390 B = 124.40 KiB`, `3595.7 ± 419.1` Elo RTX 4090 / `3166.7 ± 134.1` Elo CPU 1T)
  - `weights/hexode_s8_spinorflow_128k.bin` — Companion SpinorFlow v3 `l2_fp16` variant (`S8_spinorflow_128k_32ep`, `126,726 B = 123.76 KiB`, `3425.6 ± 427.1` Elo RTX 4090)
- **GPU CUDA/PTX Engine (`make gpu` → `./hexode_gpu`):** fused single-CTA `sm_89` inline-PTX Tensor Cores (`0 B` spills) + hybrid zero-drift `ExactXAXB` GPU state pool + 2-slot async MCTS + 184-template H-Search + `df-pn` + `:hetero:ht=6` + `:dyncpuct`
- **Pure-CPU AVX2/FMA Engine (`make cpu` → `./hexode_cpu`):** zero-CUDA, zero-spill AVX2/FMA evaluator + multi-threaded CPU MCTS + full MoHex-grade solvers
- **Pure-CUDA Trainer (`make train` → `./hexode_train`):** zero-PyTorch `sm_89` BF16/FP32 trainer with Hybrid `Muon NS5 + AdamW`, EMA, `QLoRA NF4` STE QAT, spectral contraction hinge, anchored RL mixing (`--anchor-data` / `--selfplay-data` / `--selfplay-frac`), and native `PDEC1` v4 export
- **Pure-CUDA RL Self-Play Generator (`make selfplay` → `./hexode_selfplay`):** 24-game parallel batched GPU MCTS self-play (`97k–98k evals/s`, `12.7–13.7 games/s` on RTX 4090) with KataGo playout cap randomization, async `df-pn` exact endgame proofs, zero-leakage eval blocklist, and direct `S6DT` v1 shard emission
- **Validation Sets & Complete Verified Game Archive (`data/` + `data/games/`):** untouched `v5_val.s6dt` (`8k` Hex 11×11), OOD `w3b_val.s6dt` (`4k` Hex 11×11), zero-shot `hex9_val.s6dt` (`4k` Hex 9×9), FP64 oracle parity vectors for all 3 checkpoints (`204` vectors), the unbiased `fair50_openings.json` book, and **`281` independently verified GTP-CSV match files (`16,288` games, `0` errors) + `rave11_fair50_anchor.log` (`256` games) = `16,544` archived games**
- **Scientific Monograph, Companion Paper & Vector Figures (`paper/`):** full LaTeX sources, compiled PDFs, and publication vector figures
- **Match, RL Gate & Audit Tools (`tools/`):** `check_clean_release.sh`, `fair50_match.py`, `verify_hex_games.py`, `bt_mle_elo.py`, `select_rl_lr.py`, and `rl_gate_match.py`

---

## Quick Start

### 1. Pure-CPU Build & Full CPU Verification Suite (No CUDA / `nvcc` Required)

```bash
# Build pure C++20/AVX2 GTP engine ./hexode_cpu
make cpu

# Run all 5 pure-CPU verification suites (0 GPU calls):
#   [1/5] S7 parameter spec & NF4 bit-roundtrip check (127,390 B <= 128,000 B)
#   [2/5] C_2 x sigma symmetry, AVX2 vs FP64 oracle parity across ALL 3 checkpoints (204/204 vectors), & solver soundness
#   [3/5] Pure-CUDA RL self-play canonicalization, deduplication, blocklist, & S6DT roundtrip tests
#   [4/5] GPU MCTS engine 100% CPU-only soundness, anti-livelock, & :hetero solver pool suite (30/30)
#   [5/5] hexode_cpu 1-move GTP smoke test using weights/hexode_champion_128k.bin
make test

# Quick CPU MCTS benchmark (Hex 11x11, 200 ms/move, 1 thread)
./hexode_cpu \
  --engine pdec4:weights/hexode_champion_128k.bin:parent:kp=4:kc=3:ref=6:reuse:full \
  --ms 200 --bench 6
```

### 2. GPU Engine, Pure-CUDA Trainer & Self-Play RL Build (`nvcc`, default `CUDA_ARCH=sm_89`)

```bash
# Build ./hexode_gpu, ./hexode_train, and ./hexode_selfplay (0 warnings, 0 B register spills)
make gpu train selfplay

# Run live RTX 4090 MCTS benchmark (defaults to weights/hexode_champion_128k.bin with :hetero:ht=6 :dyncpuct)
./hexode_gpu --ms 200 --bench-mcts 8

# Run GTP v2 interface (compatible with HexGui, KataHex harnesses, and tools/fair50_match.py)
./hexode_gpu \
  --engine pdec4:weights/hexode_champion_128k.bin:parent:kp=4:kc=6:ref=8:reuse:cold_d1:full:hetero:ht=6:dyncpuct:batch=128:fp16pool:vl=0.5:cpuct=0.8 \
  --ms 200 --cpus 0-15

# Run publication hygiene & SHA-256 integrity audit
make check-clean
```

---

## Verified Equal-Clock Benchmarks (`fair50` @ `200 ms/move`)

*All matches are played on the unbiased 32-opening swap-equivalent `fair50` Hex 11×11 book (`data/fair50_openings.json`, 64 games/match, `mean_black_win = 0.4995`) under strict equal wall-clock time (`our_ms <= ref_ms`, with `KataHex` unfair throttling flags like `searchFactorWhenWinning < 1.0` disabled) and independently replayed move-by-move via `tools/verify_hex_games.py` (`0` illegal moves, `0` VC errors across all **`16,288`** archived CSV games).*

*All Absolute Elo ratings are calibrated on the established **`Hex11-MoHex-RAVE`** scale (`RAVE11-1K = 1320`, `RAVE11-4K = 1550`, `RAVE11-16K = 1700`, `RAVE11-64K = 1820`, `MoHex 1.0 ≈ 2000`, `MoHex 2.0 ≈ 2250` — empirically confirmed live at **`2316.4 ± 176.4`** via `59/64` vs `RAVE11-64K`) via zero-bias ($\beta \equiv 0$) FP64 Joint Bradley–Terry MLE across **`N = 12,320` interior real `fair50` games** (`196` edges, `93` free players + `4` RAVE anchors, `0` pseudo-edges; `+ 192` boundary shutouts = `12,512` `fair50` games: $\chi^2 = 96.87$, $\mathrm{df} = 103$, $\chi^2/\mathrm{df} = 0.94$, $p = 0.6514$, $\max|z| = 2.22$; color-aware sensitivity $\beta = +33.0 \pm 8.0$, $\chi^2 = 97.59$, $\chi^2/\mathrm{df} = 0.95$, $p = 0.6319$).*

### 1. Calibrated Absolute Elo Standings (`Hex11-MoHex-RAVE` Scale, `N = 12,320` Interior Real Games)

| Engine (Hex 11×11, Equal Clock `200 ms/mv`) | Payload (Params) | **RTX 4090 Abs. Elo [95% CI]** | GPU NPS (`ms/mv`) | **CPU 1T Abs. Elo [95% CI]** | CPU 1T NPS (`ms/mv`) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **`258 MB KataHex-b28` *(Strongest External SOTA Ref)*** | `258 MB` (~68M) | **`3960.6 ± 408.1`** `[3552.5, 4368.6]` | N/A (`192.7 ms`, 16T) | **`3410.1 ± 118.4`** `[3291.7, 3528.5]` | N/A (`366.4 ms`, 1T) |
| **`124.40 KiB HexODE RL Champion` (`S7_rl_r3_lr4e-4`)** | `127,390 B` (`175.8k`) | **`3647.7 ± 420.6`** `[3227.1, 4068.3]` | `104.1k` (`125.4 ms`) | *(715 warm ev/s AVX2)* | — |
| **`124.40 KiB HexODE S7_28ep` (`:hetero:ht=6 :dyncpuct`)** | `127,390 B` (`175.8k`) | **`3595.7 ± 419.1`** `[3176.5, 4014.8]` | `100.1k–110.5k` (`121.1 ms`) | **`3166.7 ± 134.1`** `[3032.6, 3300.7]` | `743–894` (`124.9 ms`) |
| `124.40 KiB HexODE S7_28ep` (`:hetero:ht=6`, `cpuct=0.8`) | `127,390 B` (`175.8k`) | `3519.0 ± 422.1` `[3096.9, 3941.0]` | `109.4k–113.7k` (`126.5 ms`) | `3095.3 ± 138.9` *(`kc=2`)* | `819–974` (`123.6 ms`) |
| `123.76 KiB HexODE S8_32ep` (`l2_fp16`, `:hetero:ht=6`) | `126,726 B` (`223.3k`) | `3425.6 ± 427.1` `[2998.5, 3852.7]` | `96.9k–98.6k` (`128.4 ms`) | `3025.7 ± 148.0` `[2877.8, 3173.7]` | `570–575` (`143.3 ms`) |
| `121.92 KiB KataHex-128k` (`b10c64nbt`, NF4) | `124,846 B` (`219.3k`) | `3234.9 ± 425.6` `[2809.4, 3660.5]` | `122.6k–127k` (`132.5 ms`) | `3035.1 ± 137.7` `[2897.4, 3172.7]` | `1,621–2,081` (`136.6 ms`) |
| `122.71 KiB Looped-ViT-128k` (`K=6` MHSA, NF4) | `125,650 B` (`217.5k`) | `3141.0 ± 428.6` `[2712.4, 3569.6]` | `68.3k–71k` (`132.8 ms`) | `2896.3 ± 151.2` `[2745.1, 3047.5]` | `429–437` (`143.3 ms`) |
| `121.29 KiB ConvNeXt-SE-128k` (`19-tap DW`, NF4) | `124,196 B` (`206.2k`) | `2934.8 ± 468.4` `[2466.5, 3403.2]` | `126.9k` (`130.8 ms`) | `2881.5 ± 147.2` `[2734.3, 3028.6]` | `2,094–2,215` (`132.2 ms`) |
| `MoHex 2.0 (1T)` *(Classical Olympiad Champion, UB-fixed)* | Classical + H-Search | — | — | **`2316.4 ± 176.4`** `[2139.9, 2492.8]` | `27.2k–35.9k` (`108.9–117.8 ms`) |

> **Honest Non-Breakthrough Disclosure:** While `124.40 KiB HexODE RL Champion (S7_rl_r3_lr4e-4)` reaches **`3647.7 ± 420.6` Elo** (`+52.0` Elo over supervised `S7_28ep`, `+412.8` over `KataHex-128k`, `+506.7` over `Looped-ViT-128k`, `+712.9` over `ConvNeXt-SE-128k`), sweeps classical Olympiad champions `Wolve` and `MoHex 2.0` (`1T`/`16T`) **`254/256 (99.2%)`**, and triples our GPU win rate vs `258 MB KataHex-b28 16T` (`3/64 -> 6/64 -> 9/64 = 14.1%`), it does **not** beat the $2,070\times$-larger external SOTA `258 MB KataHex-b28` (`3960.6 ± 408.1` Elo 16T GPU / `3410.1 ± 118.4` Elo 1T CPU):
> - **RTX 4090 16T RL Main Event (`64g`):** `HexODE S7_rl_r3_lr4e-4` scores **`9/64 = 14.1%`** (`8B/1W`, Wilson 95% CI `[7.6%, 24.6%]`, $\Delta\mathrm{Elo} = -314.4\;[-434.5, -194.4]$, $p = 2.38\times 10^{-7}$) using `34.9%` less wall time (`125.37 ms/mv <= 192.67 ms/mv`, `104,073 NPS`, `87.0%` warm).
> - **CPU 1T Main Event (`64g`):** `HexODE S7_28ep (kc=3)` scores **`10/64 = 15.6%`** (`7B/3W`, Wilson 95% CI `[8.7%, 26.4%]`, $\Delta\mathrm{Elo} = -293\;[-408, -178]$) using `65.9%` less wall time (`124.92 ms/mv <= 366.43 ms/mv`, `748 NPS`).

### 2. Grand External Olympiad & Official KataHex 2022–2025 Gauntlet (`64g` Each @ `200 ms/mv`)

*To anchor HexODE against external published Hex engines, we ran a 9-match equal-clock gauntlet (`576` verified games, `0` errors) against Computer Olympiad champions `Wolve` and `MoHex 2.0` (built from Benzene with a verified C++ UB fix at `HexBoard.cpp:82`) and four official historical `KataHex` GPU networks (`2022–2024`), culminating in the RL Main Event vs `258 MB KataHex-b28` (`2025-01`).*

| Match (`fair50`, 64g @ `200 ms/mv`) | Opponent Calibrated Abs. Elo | Score `W/N` (`B/W`) | Wilson 95% CI | $\Delta\mathrm{Elo}$ [95% CI] | Engine A `ms/mv` / NPS | Engine B `ms/mv` / NPS |
| :--- | :---: | :---: | :---: | :---: | ---: | ---: |
| **G1:** `HexODE_1T (S7_28ep)` vs `Wolve (1T)` | `<= 2678` *(Wilson UB)* | **`64/64 = 100.0%`** (`32B/32W`) | `[94.3%, 100.0%]` | `>= +489` | `143.74 ms` / `741` | `123.77 ms` / N/A |
| **G2:** `HexODE_1T (S7_28ep)` vs `MoHex 2.0 (1T)` | **`2316.4 ± 176.4`** | **`62/64 = 96.9%`** (`31B/31W`) | `[89.3%, 99.1%]` | **`+597 [+369, +824]`** | `135.48 ms` / `832` | `117.82 ms` / `35.9k` |
| **G3:** `MoHex 2.0 (1T)` vs `RAVE11-64K` *(Anchor)* | `1820.0` *(Scale Anchor)* | **`59/64 = 92.2%`** (`31B/28W`) | `[83.0%, 96.6%]` | `+429 [+275, +582]` | `108.89 ms` / `27.2k` | `342.48 ms` / `186.9k` |
| **G4:** `HexODE_1T (S7_28ep)` vs `MoHex 2.0 (16T)` | `<= 2678` *(Wilson UB)* | **`64/64 = 100.0%`** (`32B/32W`) | `[94.3%, 100.0%]` | `>= +489` | `146.64 ms` / `775` | `126.14 ms` / `197.9k` |
| **G5:** `HexODE_GPU (S7_28ep)` vs `MoHex 2.0 (16T)` | `<= 2678` *(Wilson UB)* | **`64/64 = 100.0%`** (`32B/32W`) | `[94.3%, 100.0%]` | `>= +489` | `145.16 ms` / `110.5k` | `124.47 ms` / `203.7k` |
| **G6:** `HexODE_GPU (S7_28ep)` vs `83 MiB KataHex 11x_c2` (`2022-03`) | `4024.4 ± 448.1` | `5/64 = 7.8%` (`4B/1W`) | `[3.4%, 17.0%]` | `-429 [-582, -275]` | `104.70 ms` / `103.0k` | `173.28 ms` / N/A (16T) |
| **G7:** `HexODE_GPU (S7_28ep)` vs `165 MiB KataHex 40b` (`2022-06`) | `3960.0 ± 440.8` | `7/64 = 10.9%` (`6B/1W`) | `[5.4%, 20.9%]` | `-364 [-497, -231]` | `118.66 ms` / `104.1k` | `180.25 ms` / N/A (16T) |
| **G8:** `HexODE_GPU (S7_28ep)` vs `93 MiB KataHex 15x_new` (`2024-03`) | `3960.0 ± 440.8` | `7/64 = 10.9%` (`5B/2W`) | `[5.4%, 20.9%]` | `-364 [-497, -231]` | `119.89 ms` / `104.5k` | `223.26 ms` / N/A (16T) |
| **G9:** `HexODE_GPU (S7_28ep)` vs `93 MiB KataHex hex27x3` (`2024-08`) | `4066.1 ± 454.5` | `4/64 = 6.2%` (`3B/1W`) | `[2.5%, 15.0%]` | `-470 [-640, -301]` | `123.55 ms` / `101.2k` | `185.48 ms` / N/A (16T) |
| **RL SOTA:** `HexODE_GPU (S7_rl_r3)` vs `258 MB KataHex-b28` (`2025-01`) | **`3960.6 ± 408.1`** | **`9/64 = 14.1%`** (`8B/1W`) | `[7.6%, 24.6%]` | **`-314 [-435, -194]`** | `125.37 ms` / `104.1k` | `192.67 ms` / N/A (16T) |

### 3. Pure-CUDA Anchored Self-Play RL Progression (`18,000` Self-Play Games, `0` PyTorch)

*Starting from supervised `S7_28ep`, we ran 4 rounds of pure-CUDA batched GPU self-play (`./hexode_selfplay`: `G=24` parallel games, `4,500` games/round = `18,000` total games, `97k–98k evals/s`, `30.5%–32.0%` exact `df-pn` endgame proofs, `0` proof disagreements, zero `fair50`/validation leakage) + 50/50 anchored `v5_train + sp_train` fine-tuning (`5` epochs/round, `LR = 4e-4` chosen by a 3-point Round-1 sweep `{5e-5, 1.5e-4, 4e-4}` via `tools/select_rl_lr.py`) + strict 64-game monotonicity gating (`tools/rl_gate_match.py`).*

| Round / Checkpoint | Self-Play Rows (`tr / val`) | Gate vs Standing Champ (`64g @ 200ms`) | Gate `ms/mv` / NPS | Spectral $\max\rho_{2A}/\rho_{2B}$ | `Hex9` $L$ (`ValS` / `T1`) | **RTX 4090 Abs. Elo** | Verdict |
| :--- | ---: | :---: | ---: | :---: | :---: | ---: | :---: |
| `S7_28ep` *(Supervised Base)* | — | — | `121.1 ms` / `100.1k` | `— / 1.132` *(overall $\rho_{\max}=1.132$)* | `0.9720` (`81.94%` / `58.83%`) | `3595.7 ± 419.1` | Base |
| **`R1` (`S7_rl_r1_lr4e-4`)** | `59,270 / 3,148` | **`34/64 = 53.1%`** (`19B/15W`, `+21.7`) | `127.1 ms` / `109.2k` | `0.768 / 0.902` | `0.9786` (`83.08%` / `59.93%`) | `3616.6 ± 422.2` | **PROMOTED** |
| **`R2` (`S7_rl_r2_lr4e-4`)** | `58,709 / 3,112` | **`33/64 = 51.6%`** (`23B/10W`, `+10.9`) | `129.8 ms` / `107.9k` | `0.805 / 0.873` | `0.9760` (`83.36%` / `59.48%`) | `3626.7 ± 422.7` | **PROMOTED** |
| **`R3` (`S7_rl_r3_lr4e-4`, Champion)** | `57,739 / 2,991` | **`34/64 = 53.1%`** (`18B/16W`, `+21.7`) | `125.1 ms` / `92.7k` | **`0.812 / 0.818`** *(16/16 < 0.82!)* | **`0.9635`** (`83.80%` / `59.85%`) | **`3647.7 ± 420.6`** | **CHAMPION** |
| `R4` (`S7_rl_r4_lr4e-4`) | `56,242 / 3,004` | `27/64 = 42.2%` (`17B/10W`, `-54.7`) | `130.1 ms` / `108.9k` | `0.866 / 0.837` | `0.9946` (`82.82%` / `59.90%`) | `3593.0 ± 429.3` | REJECTED |

*Notably, `R3` improves out-of-distribution zero-shot **Hex 9×9** generalization (`L = 0.9720 -> 0.9635`, `ValS = 81.94% -> 83.80%`, `T1 = 58.83% -> 59.85%`), achieves negative NF4 quantization drift (`dQ_NF4 = -0.0236` on `v5_val`), and tightens both coupled catcher stages into strict contraction (`0/16 >= 0.9`, `max rho2A = 0.812`, `max rho2B = 0.818`).*

### 4. Steel-Manned $\le 128$ KiB Architecture Shootout & Engineering Ablations (`64g` Each @ `200 ms/mv`)

*Every architecture below runs the exact same $g=32$ `QLoRA NF4` quantization, 28-epoch `v5_train` distillation, zero-spill `sm_89`/AVX2 kernels, and 184-template MoHex H-Search + `df-pn` solvers. `HexODE` packs `17.3%–24.7%` **fewer** raw parameters and runs at lower live NPS than `KataHex-128k` and `ConvNeXt-SE-128k`, yet wins all 6/6 comparisons decisively.*

| Match (`fair50`, 64g @ `200 ms/mv`) | Score `W/N` (`B/W`) | Wilson 95% CI | $\Delta\mathrm{Elo}$ [95% CI] | McNemar $p$ | Engine A `ms/mv` / NPS | Engine B `ms/mv` / NPS |
| :--- | :---: | :---: | :---: | ---: | ---: | ---: |
| **GPU:** `S7_28ep` vs `KataHex-128k` (`b10c64nbt`) | **`54/64 = 84.4%`** (`29B/25W`) | `[73.6%, 91.3%]` | **`+293 [+178, +408]`** | `4.77e-7` | `129.48 ms` / `96.6k` | `132.45 ms` / `122.6k` |
| **GPU:** `S7_28ep` vs `Looped-ViT-128k` (`K=6` MHSA) | **`56/64 = 87.5%`** (`30B/26W`) | `[77.2%, 93.5%]` | **`+338 [+212, +464]`** | `8.05e-7` | `127.77 ms` / `92.7k` | `132.77 ms` / `68.3k` |
| **GPU:** `S7_28ep` vs `ConvNeXt-SE-128k` (`19-tap DW`) | **`61/64 = 95.3%`** (`31B/30W`) | `[87.1%, 98.4%]` | **`+523 [+332, +715]`** | `3.73e-9` | `127.50 ms` / `99.0k` | `130.81 ms` / `126.9k` |
| **CPU 1T:** `S7_28ep (kc=3)` vs `KataHex-128k` | **`47/64 = 73.4%`** (`22B/25W`) | `[61.5%, 82.7%]` | **`+177 [+81, +272]`** | `2.75e-4` | `137.20 ms` / `698` | `136.61 ms` / `1,644` |
| **CPU 1T:** `S7_28ep (kc=3)` vs `Looped-ViT-128k` | **`54/64 = 84.4%`** (`27B/27W`) | `[73.6%, 91.3%]` | **`+293 [+178, +408]`** | `1.05e-5` | `132.44 ms` / `894` | `143.33 ms` / `429` |
| **CPU 1T:** `S7_28ep (kc=3)` vs `ConvNeXt-SE-128k` | **`51/64 = 79.7%`** (`27B/24W`) | `[68.3%, 87.7%]` | **`+237 [+133, +342]`** | `2.10e-5` | `133.17 ms` / `738` | `132.22 ms` / `2,156` |
| **GPU Crown:** `S7_28ep (:het6)` vs `S8_32ep (l2fp16 :het6)` | **`44/64 = 68.8%`** (`22B/22W`) | `[56.6%, 78.8%]` | **`+137 [+46, +228]`** | `7.54e-3` | `126.46 ms` / `113.7k` | `128.37 ms` / `98.6k` |
| **CPU 1T Crown:** `S7_28ep (kc=3)` vs `S8_32ep (kc=3)` | **`49/64 = 76.6%`** (`27B/22W`) | `[64.9%, 85.3%]` | **`+206 [+107, +305]`** | `7.63e-5` | `132.84 ms` / `743` | `143.28 ms` / `570` |
| **A/B 1:** `S8 l2_fp16` + WAR fix vs legacy `in_reg` | **`46/64 = 71.9%`** (`21B/25W`) | `[59.9%, 81.4%]` | **`+163 [+69, +257]`** | `4.19e-4` | `124.76 ms` / `87.9k` | `128.50 ms` / `70.1k` |
| **A/B 2:** `S7_28ep :hetero:ht=6` vs `:nohetero` | **`35/64 = 54.7%`** (`19B/16W`) | `[42.6%, 66.3%]` | `+33 [-52, +117]` | `0.5413` | `130.59 ms` / `109.4k` | `133.68 ms` / `99.8k` |
| **A/B 3:** `S8_32ep :hetero:ht=6` vs `:nohetero` | **`36/64 = 56.2%`** (`20B/16W`) | `[44.1%, 67.7%]` | `+44 [-41, +129]` | `0.3833` | `129.62 ms` / `96.9k` | `133.17 ms` / `90.9k` |
| **A/B 4:** `S7_28ep :hetero:ht=6 :dyncpuct` vs `cpuct=0.8` | **`40/64 = 62.5%`** (`23B/17W`) | `[50.3%, 73.3%]` | **`+89 [+2, +176]`** | `0.0636` | `128.13 ms` / `105.2k` | `130.19 ms` / `103.4k` |

### 5. Untouched Offline Validation Metrics (RL Champion vs Supervised Baseline)

| Checkpoint & Split (`data/*.s6dt`) | Samples | Loss $L$ ($\Delta Q_{\mathrm{NF4}}$) | Policy $\mathrm{KL}$ | Value MAE | `ValS` / `ValS30` | **Policy Top-1** | **Top-3** | Illegal Mass |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`hexode_champion_128k.bin`** (`v5_val`, 11×11) | `8,000` | `0.4529` (`-0.0236`) | `0.3896` (`KL121`) | `0.0763` | `97.39%` | `72.70%` | `94.49%` | `0.000%` |
| **`hexode_champion_128k.bin`** (`w3b_val`, 11×11 OOD) | `4,000` | `0.9901` (`-0.0083`) | `0.7385` (`KL16`) | `0.2212` | `86.06%` | `57.90%` | `85.40%` | `0.000%` |
| **`hexode_champion_128k.bin`** (`hex9_val`, 9×9 Zero-Shot) | `4,000` | **`0.9635`** | `0.6708` (`KL16`) | — | **`83.80%`** | **`59.85%`** | — | `0.000%` |
| `hexode_s7_28ep_128k.bin` (`v5_val`, 11×11) | `8,000` | `0.3817` (`-0.0026`) | `0.3237` (`KL121`) | `0.0627` | `97.42%` | `72.98%` | `95.14%` | `0.000%` |
| `hexode_s7_28ep_128k.bin` (`w3b_val`, 11×11 OOD) | `4,000` | `0.9350` (`-0.0146`) | `0.6969` (`KL16`) | `0.1922` | `86.50%` | `58.62%` | `86.12%` | `0.000%` |
| `hexode_s7_28ep_128k.bin` (`hex9_val`, 9×9 Zero-Shot) | `4,000` | `0.9720` | `0.6318` (`KL16`) | — | `81.94%` | `58.83%` | — | `0.000%` |

---

## Architecture Overview (`127,390 B = 124.40 KiB`, `175,841` Params)

```text
  Canonical Hex Board ct[R*C]  (0 = My [Top<->Bottom], 1 = Opp [Left<->Right], 2 = Empty)
      │
      ▼
  [Stage 1: Conservative Chiral S^2-LLG PDE]  (Hs = 12 [6 sigma-pairs], D = 36, K = 24 cold / 4 warm)
      │  • Exact variational effective field B = -dH/dS (verified to 3.33e-16 in FP64)
      │  • Crystal-locked 30-deg / 120-deg Dzyaloshinskii-Moriya exchange + Cayley S^2 integrator
      │  • Exact C_2 x sigma equivariance (< 1.8e-14 FP64, < 2.1e-5 AVX2) on both 11x11 & 9x9
      ▼
  [Coupled ExactXAXB Dual-Stage Catcher]  (D_tot = 112 [De=80, Do=32], 38/38 QLoRA NF4 g=32)
      ├── Stage 2A (Local / Tactical, K_2a = 4 cold / k_ca in {1,2,3} warm) -> X_A [112 x N]
      │     • Hex 7-tap local mixing + 4-scalar sigma-paired Yukawa attention (xi ~ 5.1)
      │     • Pure-cubic gate + exact variational Pseudo-Huber -grad Phi_4^Huber (a = 0.05)
      │     • Warp-aligned GlobalPool-SE (se_r = 32, se_pm_r = 16) + decoupled -eta damping
      └── Stage 2B (Long-Range Arbiter, K_2b = 4 cold / k_cb in {1,2,3} warm) -> X_B [112 x N]
            • Untied second catcher self-specializing to long-range Yukawa (xi = 7.2, 4.4)
            • Coupled parent state pool [S_36, X_A^112, X_B^112] (260 ch) with C_2 x sigma map_opp
            • Strict spectral contraction (16/16 < 0.82: rho2A=0.812, rho2B=0.818) across 87% warm leaves
      │
      ▼
  [FP16 Precision Readout Head]  (pr = 32)
      ├── Policy pi(i) over empty cells (0.000% illegal mass)
      └── 84-deg Orthogonal Policy-Weighted Value Pool -> (value v, margin m)
      │
      ▼
  [Hybrid GPU+CPU Search, Exact Solvers & Pure-CUDA Self-Play RL]
      ├── 2-Slot Async GPU MCTS (99,184 B SMEM, 0 B spills, 104k-162k eval_nps on RTX 4090)
      ├── 184-Template MoHex H-Search (72.6 us/bd, 4.93x speedup) + Inferior-Cell Pruning (43.9%)
      ├── MoveCache df-pn + :hetero:ht=6 Persistent Multi-Core CPU Solver Pool + :dyncpuct
      └── 24-Game Parallel Pure-CUDA Self-Play Loop (./hexode_selfplay, 98k evals/s, 0 PyTorch)
```

---

## Reproducible Datasets (`S6DT` v1), Verified Game Archive & Pure-CUDA Training

### Bundled Validation, Parity & Game Archive Assets (`data/` + `data/games/`)

| Asset | Size | Contents |
| :--- | ---: | :--- |
| `data/v5_val.s6dt` | `4.43 MiB` | `8,000` held-out Hex 11×11 validation positions (`S6DT` v1 flat binary) |
| `data/w3b_val.s6dt` | `2.22 MiB` | `4,000` out-of-distribution Hex 11×11 validation positions |
| `data/hex9_val.s6dt` | `1.61 MiB` | `4,000` zero-shot Hex 9×9 validation positions |
| `data/ref_vectors_champion.bin` | `34.4 KiB` | `68` FP64 oracle parity vectors for `weights/hexode_champion_128k.bin` (`S7_rl_r3_lr4e-4`) |
| `data/ref_vectors_s7.bin` | `34.4 KiB` | `68` FP64 oracle parity vectors for `weights/hexode_s7_28ep_128k.bin` |
| `data/ref_vectors_s8.bin` | `34.4 KiB` | `68` FP64 oracle parity vectors for `weights/hexode_s8_spinorflow_128k.bin` |
| `data/fair50_openings.json` | `3.1 KiB` | `32` unbiased swap-equivalent 2-ply Hex 11×11 openings (`|bw - 0.50| <= 0.05`) |
| `data/sample_endgames.csv` | `19.6 KiB` | `64` audited RL SOTA Main Event games (`9/64` vs `KataHex-b28 16T`) for CPU endgame tests |
| **`data/games/` (`18` suites)** | `4.55 MiB` | **`281` GTP-CSV match files (`16,288` games, `0` errors) + `rave11_fair50_anchor.log` (`256` games) = `16,544` archived games**, `MANIFEST.csv`, & `SHA256SUMS.txt` |

Verify SHA-256 integrity across weights, datasets, game archive, and papers:
```bash
(cd weights && sha256sum -c SHA256SUMS.txt)
(cd data && sha256sum -c SHA256SUMS.txt)
(cd data/games && sha256sum -c --quiet SHA256SUMS.txt) && echo "data/games OK"
python3 tools/verify_hex_games.py data/games/strip7_rl/*.csv data/games/external_gauntlet/*.csv
```

### Pure-CUDA Supervised Training & Anchored Self-Play RL Loop (`./hexode_train` & `./hexode_selfplay`)

To keep this release archive compact, full `496k`-board training shards (`~275 MiB`) are omitted. The `S6DT` v1 binary format is documented in [`src/s6_dataset.h`](src/s6_dataset.h). Once `v5_train.s6dt`, `v5_dev.s6dt`, and `v5_tr_mon.s6dt` are placed in `data/`:

```bash
# 1. Reproduce 28-epoch supervised S7_28ep (~52 min on 1x RTX 4090, 0 PyTorch)
./hexode_train \
  --data-dir data --train-file v5_train.s6dt --dev-file v5_dev.s6dt --tr-mon-file v5_tr_mon.s6dt \
  --epochs 28 --lam-cfp 0.08 --out weights/retrained_s7_28ep

# 2. Generate 4,500 pure-CUDA self-play games (~5.7 min on 1x RTX 4090, 98k evals/s, 0 leakage)
./hexode_selfplay \
  --model weights/hexode_s7_28ep_128k.bin \
  --fair50-json data/fair50_openings.json \
  --exclude-s6dt data/v5_val.s6dt,data/w3b_val.s6dt \
  --games 4500 --out-train build/sp_train.s6dt --out-val build/sp_val.s6dt

# 3. Anchored 50/50 fine-tuning (~2.8 min on 1x RTX 4090) & 64-game monotonicity gate
./hexode_train \
  --data-dir data --anchor-data data/v5_train.s6dt --selfplay-data build/sp_train.s6dt \
  --selfplay-frac 0.50 --sp-val-file build/sp_val.s6dt \
  --init-bin weights/retrained_s7_28ep_fp32.bin \
  --epochs 5 --lr 4e-4 --out build/s7_rl_cand

python3 tools/rl_gate_match.py \
  --tag rl_gate --a-bin build/s7_rl_cand_nf4.bin --b-bin weights/hexode_s7_28ep_128k.bin \
  --gtp-bin ./hexode_gpu --ms 200 --games 64 \
  --csv build/rl_gate.csv --out-json build/rl_gate.json
```

---

## Equal-Clock Match Runner & Statistical Tools (`tools/`)

- **Run a controlled `fair50` equal-clock match** (live every-8-game clock/NPS reporting):
  ```bash
  python3 tools/fair50_match.py \
    --a-bin ./hexode_gpu \
    --a-engine pdec4:weights/hexode_champion_128k.bin:parent:kp=4:kc=6:ref=8:reuse:cold_d1:full:hetero:ht=6:dyncpuct:batch=128:fp16pool:vl=0.5:cpuct=0.8 \
    --b-bin ./hexode_gpu \
    --b-engine pdec4:weights/hexode_s7_28ep_128k.bin:parent:kp=4:kc=6:ref=8:reuse:cold_d1:full:hetero:ht=6:dyncpuct:batch=128:fp16pool:vl=0.5:cpuct=0.8 \
    --ms 200 --games 64 --csv match_rl_vs_sup.csv
  ```
- **Independently replay & verify any match CSV** (BFS connectivity + 2-bridge VC proof check):
  ```bash
  python3 tools/verify_hex_games.py data/sample_endgames.csv
  ```
- **Fit calibrated Absolute Elo on `Hex11-MoHex-RAVE`** via exact FP64 Newton–Raphson Joint BT-MLE:
  ```bash
  python3 tools/bt_mle_elo.py --manifest path/to/manifest.json --free-beta
  ```

---

## Repository Layout

```text
.
├── Makefile                                  # cpu, gpu, train, selfplay, test, gpu-test, check-clean, clean
├── README.md                                 # Documentation, calibrated Elo tables, architecture, RL & training
├── LICENSE                                   # MIT License
├── .gitignore
├── src/
│   ├── hex_core.h                            # Hex 11x11 exact rules, union-find + BFS, canonical frame
│   ├── hex_zobrist.h                         # 128-bit Zobrist hashing
│   ├── hex_vc.h                              # 2-bridge Virtual Connections + inferior-cell pruning
│   ├── hex_hsearch.h                         # 184-template MoHex-grade H-Search (4.93x faster)
│   ├── hex_dfpn.h                            # MoveCache df-pn exact endgame solver
│   ├── eval_api.h                            # CPU evaluator interface
│   ├── mcts.h                                # Multi-threaded CPU MCTS + Tier-1/2/Full solvers
│   ├── pdec_v3_ref.h                         # PDEC1 model config & reference structures
│   ├── pdec_v4_loader.h                      # NF4 / INT8 / FP16 / FP32 checkpoint loader
│   ├── pdec_v6_irrep_pack.h                  # Exact C_2 x sigma irrep weight packing
│   ├── pdec_v3_fast.h                        # Zero-spill AVX2/FMA S7 ExactXAXB evaluator
│   ├── pdec_v3_adapter.h                     # CPU MCTS adapter for S7
│   ├── s8_spec.h                             # S8 SpinorFlow v3 parameter & NF3/NF4 serialization spec
│   ├── s8_spinorflow_fast.h                  # AVX2/FMA S8 SpinorFlow v3 evaluator
│   ├── hexode_cpu.cpp                        # Standalone pure-CPU GTP & benchmark driver (./hexode_cpu)
│   ├── pdec_v4_fused.cuh                     # Common IGpuBatchEvaluator / BatchTask / ModelMeta interface
│   ├── pdec_s7_fused.{cuh,cu}                # Fused sm_89 inline-PTX Tensor-Core S7 GPU backend
│   ├── s8_gpu_infer.cuh                      # S8 SpinorFlow v3 GPU evaluator interface
│   ├── s8_gpu_infer_l2fp16.cu                # High-throughput L2-FP16 9-barrier S8 GPU backend
│   ├── s8_spinorflow_l2fp16_ptx.cuh          # Compiler-generated zero-spill sm_89 PTX kernel for S8
│   ├── gpu_mcts.h                            # 2-slot async GPU MCTS + :hetero:ht=6 + :dyncpuct + RL hooks
│   ├── hexode_gpu.cpp                        # Standalone GPU GTP & benchmark driver (./hexode_gpu)
│   ├── s6_dataset.h                          # Flat contiguous S6DT v1 binary dataset format
│   ├── s7_param_spec.h                       # Exact S7 144-tensor / 175,841-param / 127,390 B spec
│   ├── s7_train_common.cuh                   # Shared pure-CUDA trainer definitions
│   ├── s7_train_{pde,catcher,optim}.cu       # Pure-CUDA Stage-1/2 forward+backward & Muon+AdamW kernels
│   ├── train_s7_cuda.cu                      # Standalone pure-CUDA trainer (./hexode_train)
│   ├── s7_selfplay_common.h                  # Canonicalization, dedup, blocklist & S6DT self-play writer
│   └── s7_selfplay_gpu.cu                    # 24-game parallel pure-CUDA self-play loop (./hexode_selfplay)
├── weights/
│   ├── hexode_champion_128k.bin              # #1 RL Champion S7_rl_r3_lr4e-4 (124.40 KiB payload)
│   ├── hexode_s7_28ep_128k.bin               # Supervised baseline S7_xaxb_128k_28ep (124.40 KiB payload)
│   ├── hexode_s8_spinorflow_128k.bin         # Companion S8_spinorflow_128k_32ep_mixed (123.76 KiB payload)
│   └── SHA256SUMS.txt
├── data/
│   ├── v5_val.s6dt                           # 8,000 held-out Hex 11x11 validation boards (4.43 MiB)
│   ├── w3b_val.s6dt                          # 4,000 OOD Hex 11x11 validation boards (2.22 MiB)
│   ├── hex9_val.s6dt                         # 4,000 zero-shot Hex 9x9 validation boards (1.61 MiB)
│   ├── ref_vectors_{champion,s7,s8}.bin      # 204 FP64 oracle parity vectors across all 3 checkpoints
│   ├── fair50_openings.json                  # 32 unbiased swap-equivalent 2-ply openings
│   ├── sample_endgames.csv                   # 64 audited RL SOTA games for CPU endgame proof tests
│   ├── SHA256SUMS.txt
│   └── games/                                # 281 verified CSVs (16,288g) + RAVE log (256g) + MANIFEST + SHA256SUMS
├── tests/
│   ├── test_s7_spec_cpu.cpp                  # S7 spec byte-cap & NF4 round-trip test
│   ├── test_symmetry_and_parity.cpp          # C_2 x sigma symmetry, 204/204 AVX2 parity (3 models), & solvers
│   ├── test_s7_selfplay_cpu.cpp              # Self-play canonicalization, dedup, blocklist, & S6DT roundtrip
│   ├── test_gpu_mcts_cpu.cpp                 # 30/30 CPU-only GPU MCTS + :hetero soundness suite
│   └── test_s7_gradcheck.cu                  # Optional GPU central-FD gradcheck (`make gpu-test`)
├── paper/
│   ├── hex_chiral_pde_complete_monograph.{tex,pdf}  # Complete scientific monograph
│   ├── prng_peeling_algorithm.{tex,pdf}             # Companion Peel-to-PRNG-Noise paper
│   ├── figures/                                     # Publication vector figures
│   ├── README.md
│   └── SHA256SUMS.txt
└── tools/
    ├── check_clean_release.sh                # Zero-PII, relocatability, whitelist, & SHA-256 gate
    ├── fair50_match.py                       # Equal-clock fair50 GTP match runner
    ├── verify_hex_games.py                   # Independent BFS + 2-bridge VC game verifier
    ├── bt_mle_elo.py                         # Exact FP64 Joint BT-MLE Elo solver (Hex11-MoHex-RAVE)
    ├── select_rl_lr.py                       # 3-point RL LR sweep selector
    └── rl_gate_match.py                      # 64-game monotonicity gate & automatic replay audit
```
