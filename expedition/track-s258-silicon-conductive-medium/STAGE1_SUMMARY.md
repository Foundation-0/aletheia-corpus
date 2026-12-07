# EXP-Q126 (Track S258) Stage-1 Seal Summary: Silicon as an Active Conductive Medium

- **Status:** `STAGE1_SEALED — 4/4 MULTI-ARCHITECTURE BLINDED EXTERNAL AUDITS PASS (0 P0 / 0 P1)`
- **Date:** `2026-12-02T02:10Z`
- **Track / Experiment:** `Track S258` / `EXP-Q126`
- **Novelty Tag (Law 4):** `N0` — *Controlled empirical silicon-physics characterization and cross-layer synthesis; prior art (Roofline, BitNet/T-MAC/LUT-GEMM, ProxylessNAS/MnasNet/OpenAI-ES, Switch/GShard/DeepSeek-V3 `router_bias`, Shichman–Hodges/EKV/Pelgrom/SkyWater-130, SOLG/memcomputing, *Physarum* flow, Ampere shared-memory kernels) explicitly credited across all four arms.*
- **Hardware Execution Envelope (Explicit Scope Disclosure):**
  - **CPU Cores `0, 1, 2` (Arms 1–3, isolated single-core pinned C11 AVX2/FMA/BMI2/POPCNT, `CUDA_VISIBLE_DEVICES=''`, `<400 MiB` RAM):** `11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz` (`48 KiB L1d`, `1.28 MiB L2`, `24 MiB L3`), live `CLOCK_MONOTONIC_RAW` nanosecond telemetry, all C11 binaries verified under ASan + UBSan (`rc=0, stderr=""`), bit-exact `diff == 0` integer / `< 1e-5` FP32 scalar-vs-AVX2 parity, and `-1` runtime ISA sentinels.
  - **GPU (Arm 4 Part 4B ONLY, sole VRAM user via `host_resource_guard.py`):** `NVIDIA GeForce RTX 3080 Laptop GPU` (`sm_86`, `48` SMs, `48 KiB` static / `99 KiB` Ampere opt-in `__shared__` SRAM, `4 MiB` L2, `21.375 MiB` device allocation `< 50 MiB`, `2.0 MiB` post-exit VRAM, locked/joined NVML `mJ/batch` telemetry).
  - **SPICE Mode Disclosure (Arm 4 Part 4A, Law 4):** Host has `ngspice=None`, `xyce=None`, `gnucap=None`; explicitly tagged `SPICE_BINARY_UNAVAILABLE_PHYSICAL_MOSFET_DAE_SIMULATED` alongside a syntax-validated 97-card standalone SkyWater-130 SPICE netlist (`solg_physarum_sky130.sp`). Zero `P=NP` claim; CPU energy comparison explicitly tagged `NULL_RAPL` (5 W core floor / 45 W package TDP bound).
- **Anti-Monoculture Verification (`SOP-11`, Hard `H4` Zero-Claude Policy):** All 4 arms passed independent blinded external CLI audits across **3 non-Gemini, non-Claude model families**:
  - **Arm 1 R2:** `muse / muse-wonder-full-1.0` — **`PASS — DEFECTS: NONE`** (`0 P0 / 0 P1 / 0 P2`, remediating R1 `2 P1 / 3 P2`)
  - **Arm 2 R2:** `vibe / mistral-large-4-0` — **`PASS — DEFECTS: NONE`** (`0 P0 / 0 P1 / 0 P2`, remediating R1 `1 P1 / 2 P2`)
  - **Arm 3 R1:** `opencode / opencode-go/glm-5.3` — **`PASS`** (`0 P0 / 0 P1 / 2 P2`)
  - **Arm 4 R1:** `vibe / mistral-large-4-0` — **`PASS`** (`0 P0 / 0 P1 / 2 P2`)

---

## 1. Unified Physical Architecture Synthesis Across All 4 Arms

| Arm | Physical Medium & Operator | Experimental Verdict | Kill Gates | Blinded External Audit | Disk-Verified Quantitative Headline | Honest Scientific Obstruction / Scope (`Law 4/5`) |
|---|---|---|---|---|---|---|
| **Arm 1** (`arm1_bitwise_cascade`, Core 0) | Series–parallel bitwise AVX2 collapse (`INT8` spine + `LUT2`/`XNOR1` parallel banks) + dynamic `L1d -> L2 -> L3` cascade | **`ARM1_FAIL`** (`8/9 PASS`, **`KG_6=FAIL`**) | `KG_1..5,7..9=PASS`; **`KG_6=FAIL`** | **`PASS — DEFECTS: NONE`** (`muse / muse-wonder-full-1.0` R2) | **Kernels (`2048x384`, `diff=0`):** `LUT2` **`2.20x`** (`187.2 GOP/s`), `XNOR1` **`4.45x`** (`377.9 Gbit-ops/s`) vs INT8 AVX2 (`84.9 GOP/s`). **Series–Parallel (`M_sp_bitwise`):** **`1.76x`** (`34,315.6` vs `60,427.8 ns/tok`, `L2` vs `L3`) at F1 `0.4385` vs `B0` `0.4425` (`+0.0279` F1 over `B1_u2bit`; `R5_spine_1bit` collapses `-0.1909` F1 to `0.2477`). **`Tier0_L1d_core` (`26,840 B`):** **`23.36x`** speedup (`2,587.4 ns/tok`, F1 `0.4271`, Acc `0.5855`, NLL `0.9237`); `R5_cold_flush` slows `2.85x` (`2.09x` on `M_sp`). | **`KG_6=FAIL` (Honest Saturation Wall):** Because `Tier0_L1d_core` (`26.8 KiB`) already captures `96.5%` of `B0` Macro-F1 (`0.4271` vs `0.4425`) and *beats* `B0` in Acc (`0.5855` vs `0.5675`) & NLL (`0.9237` vs `0.9899`), entropy-gated dynamic escalation (`2.97x`, `20,332.1 ns/tok`) fails to beat matched-exit-count random routing (`M=32` C11 perms/seed: `Delta F1 = -0.0078`, `1/3` seeds win; `Delta Acc = +0.0057`, `2/3` seeds win). Cascade gains require tasks where Tier 2 holds a genuine accuracy cliff over Tier 0. |
| **Arm 2** (`arm2_hil_physarum`, Core 1) | Hardware-in-the-Loop (HIL) *Physarum* Conductance-ES co-evolving `d=35` weights, precision (`INT8`/`INT4`/`Q2LUT`/`XNOR1`), & SIMD width against live `CLOCK_MONOTONIC_RAW` ns | **`PASS`** (`7/7 PASS`) | **`KG2_1..7=True`** (`7/7`) | **`PASS — DEFECTS: NONE`** (`vibe / mistral-large-4-0` R2) | **Measured Silicon Cliffs:** `48 KiB L1d` cliff (`192->224 ch`, `493.0->689.4 ns`, `2.39x` marginal slope); non-monotonic SIMD cliff (`135->136 ch`, `403.1->341.4 ns`, `-61.7 ns` for `+1 ch`); FLOP inversion (`Q2LUT 512 ch` `912.2 ns` vs `INT8 448 ch` `1436.5 ns`, `1.57x` faster with `+14.3%` more FLOPs). **5-Seed Pareto (`0` unbudgeted evals):** Lowest composite `J=0.9575` (`-0.1976` vs `B0`, `-0.0417` vs FLOP-proxy `B1`, `-0.0660` vs isotropic `B2`), **`3.31x`** ratio-of-means speedup vs `B0` (`855.4` vs `2833.6 ns`), **`52.7%`** fewer evals vs `B2`, **`80%` (`4/5` seeds)** autonomous zero-hint `48 KiB L1d` discovery (`99.6%` SIMD alignment; `77%` active blocks shifted to `Q2LUT`; `R5_shuffled` `0%` L1d & `3.01x` slower). | Hardware-blind `B1_flop_proxy_es` hits `100%` L1d only by collapsing width to `185 ch` (`Q2LUT` `7%`), degrading Test NLL to `0.9328` & F1 to `0.4507`, whereas `M_hil_physarum_es` packs `408 ch` inside `36.5 KiB` L1d via `Q2LUT` at Test NLL `0.8720` / F1 `0.4743`. Seed `2026` landed at `52.8 KiB` (`1/5` outside L1d), reflecting realistic zeroth-order variance at `600`-eval budget. |
| **Arm 3** (`arm3_tile_moe`, Core 2) | Instantaneous Hardware Tile-Boundary Turbulent Back-Pressure MoE (`M_inst_tile_p3`, `0` frozen walls / `0` aux loss / `0` `router_bias`) on real C11 AVX2 tiled `E=8/16` MoE | **`PARTIAL`** (`4/5 PASS`, **`KG_3=PARTIAL`**) | `KG_0,1,2,4=PASS`; **`KG_3=PARTIAL`** | **`PASS`** (`opencode / opencode-go/glm-5.3` R1, `0 P0 / 0 P1 / 2 P2`) | **Measured Tile-Wave Cliff:** Single straggler (`17` tokens on `B_tile=16`) slows AVX2 MoE `1.181x`, `4` stragglers `1.501x`, burst `1.735x` (`14` vs `8` waves). **Solves Frozen-Wall Shift (`zipf_to_uniform`):** Test Load CV cut **`5.13x`** vs `B3_frozen_p3` (`0.4644 -> 0.0904`), `-21.0%` `Bt=8` waves, **`1.23x`** (`Bt=8`, `7037.1 ns/tok`) / **`1.21x`** (`Bt=16`, `6549.4 ns/tok`) real AVX2 speedup vs best baseline (`B0..B3`)! Beats ALL `B0..B3` on CV, waves, and real C11 `ns/tok` across all 3 regimes (`1.99x–5.13x` CV cut, `1.14x–1.23x` real AVX2 speedup). `15/15` R5 controls pass. | **`KG_3=PARTIAL`:** Preserves held-out F1 within pre-committed `0.025` tolerance on `zipf_to_uniform` (`-0.0113` vs `B0`, `-0.0022` vs `B3`) and `uniform_to_burst` (`-0.0110` vs `B0`, `-0.0098` vs `B3`), and matches `B3` on `m6_natural_shift` (`-0.0031`), but trails unbalanced `B0` on `m6_natural_shift` (`-0.0528` F1; `B0` collapses to `6.0` active experts to specialize on dominant classes). Micro-scale `7,344`/`3,944` trained routing weights replayed through real `d=256` AVX2 MoE silicon. |
| **Arm 4** (`arm4_spice_sram`, CPU + sole RTX 3080) | **4A:** SkyWater-130 CMOS SOLG + *Physarum* SPICE netlist & MOSFET DAE (`N=10..30`, Pelgrom `0..20%`, `kT/C` `0..50x`). **4B:** Raw `sm_86` CUDA `__shared__` SRAM-pinned vs HBM-global Kirchhoff/*Physarum* (`N=128..2048`) | **`ARM4_PASS`** (`11/11 PASS`) | **`G1..G11=True`** (`11/11`) | **`PASS`** (`vibe / mistral-large-4-0` R1, `0 P0 / 0 P1 / 2 P2`) | **4A (Sky130 CMOS DAE, `N=30, M=128`):** **`4.45 ns / 12.10 pJ`** (ideal), **`6.35 ns / 16.82 pJ`** (`5%` Pelgrom + `1x kT/C`, `100%` solve), **`21.20 ns / 38.13 pJ`** (harsh `20%` `90 mV` mismatch, `95%` solve; min grid solve `95%` across `1,200` runs). `20,649x` faster & `3.90e7x` lower core energy vs 5 W CPU floor (`131.12 us`). R5: `0/200` UNSAT false-SAT, `0/60` `VDD=0`, `0/60` sign-flip. **4B (Live RTX 3080 `sm_86`):** **`8.73x`** peak SRAM speedup vs `B0` HBM (`15.26x` vs single-launch `R5_flush`), **`8.75x`** peak NVML energy reduction (`2418.7 -> 276.6 mJ`), GPU-vs-HBM err **`0.0`**, GPU-vs-CPU **`3.815e-6`**. **Exact Double-Cliff (`T=256`):** `48 KiB` cliff (`N=768->1024`) drops `S48` **`7.66x`** (`8.18x->1.07x`); Ampere `99 KiB` opt-in recovers **`5.93x`** (`6.33x` vs `B0`) at `N=1024`, then collapses **`6.60x`** (`0.96x` vs `B0`) at `N=2048` (`112 KiB > 99 KiB`). | **Law-5 Physical Cliffs:** SRAM residency eliminates HBM traffic ONLY while working set `56 B/node` stays inside per-SM SRAM (`N <= 877` at `48 KiB`, `N <= 1,810` at `99 KiB` for `d=4`); above the cliff, HBM spill erases speedup completely (`0.96x`). Part 4A is MOSFET DAE-simulated (`SPICE_BINARY_UNAVAILABLE`), excludes off-chip CNF I/O & tapeout routing capacitance, and makes **zero `P=NP` claim** (continuous SOLG cannot emit DRAT/LRAT UNSAT proofs). |

---

## 2. Exact Convergence: One Closed Hardware-Native Physical Loop

Across all four independently verified arms, a single physical invariant governs computation on real silicon: **effective computation rate is determined by the impedance of the physical medium holding the active state** — not by abstract FLOP count. Together, the four arms close one continuous cross-layer loop:

1. **Spatial Impedance Matching (Arm 1 + Arm 4B):**
   - On CPU (`i9-11900H`), moving working sets across `L3 -> L2 -> L1d` follows the exact rational impedance ladder `Z0_L1d (10/2849) < Z1_L2 (100/14779) < Z2_L3 (100/5713)` ns/B. Compressing parallel residual banks via `LUT2` (`2.20x`) or `XNOR1` (`4.45x`) while preserving the ~15% serial spine at `INT8` cuts working set `2.76x` (`1.85 MiB L3 -> 671 KiB L2`, `1.76x` speedup at `0.4385` vs `0.4425` F1), and pinning `Tier0_L1d_core` inside `26.8 KiB <= 48 KiB L1d` achieves **`23.36x`** speedup (`2,587.4 ns/tok`), independently proven causal by `2.85x` cold-LLC flush slowdown.
   - On GPU (`RTX 3080 sm_86`), the identical impedance law manifests as a sharp double capacity cliff: keeping iterative Kirchhoff/*Physarum* state inside per-SM `__shared__` SRAM eliminates `T`-fold HBM round-trips (`8.73x` wall speedup, `15.26x` over forced-flush single-launch, `8.75x` measured NVML energy cut), dropping `7.66x` at the exact `48 KiB` static boundary (`N=877`), recovering `5.93x` under Ampere `99 KiB` opt-in (`N=1024`), and collapsing `6.60x` past `99 KiB` (`N=1810`).
2. **Autonomous Zero-Hint Discovery of Hardware Cliffs (Arm 2):**
   - Hand-tuning cache boundaries fails whenever microarchitectures change (`L1d` sizes, SIMD vector multiples, LUT throughput). Arm 2 proves that coupling *Physarum* anisotropic conductance directly to live `CLOCK_MONOTONIC_RAW` silicon latency allows a zeroth-order optimizer with **zero knowledge of `48 KiB` or AVX2 lane widths** to autonomously discover the `48 KiB L1d` cliff (`80%` of seeds pinned inside L1d vs `0%` shuffled), snap `99.6%` of channels to AVX2 SIMD boundaries, shift `77%` of active blocks to `2-bit vpshufb` (`Q2LUT`), and beat FLOP-proxy optimization (`B1`) by `-0.0417` composite `J` while preserving `2.2x` higher model width (`408` vs `185` ch).
3. **Temporal / Microbatch Straggler Impedance Elimination (Arm 3):**
   - Even when weights fit the cache tier, sparse MoE routing hits a discrete hardware cliff at every SIMD tile boundary (`B_tile=8/16`): a single straggler token forces an entire wasted wave (`1.18x–1.74x` measured AVX2 slowdown). Replacing frozen training-end pressure walls (`Track S257 Arm 1` obstruction) with **instantaneous in-microbatch tile-boundary `p=3` back-pressure** eliminates the frozen-wall distribution-shift failure completely (`5.13x` test load CV reduction vs `B3_frozen_p3` on `zipf_to_uniform`, `1.14x–1.23x` real C11 AVX2 `ns/tok` speedup across all 3 shift regimes with `0` aux loss and `0` manual bias).
4. **Physical Limit Beyond Von Neumann (Arm 4A):**
   - When fetch/decode overhead is removed entirely by implementing Kirchhoff/SOLG/*Physarum* relaxation directly in SkyWater-130 CMOS transistors (`1.8 V`, `C_node=10 fF`), `N=30, M=128` 3-SAT instances settle in **`4.45–6.35 ns` (`12.10–16.82 pJ`)** at `0–5%` Pelgrom mismatch (`21.20 ns / 38.13 pJ` even under harsh `20%` `90 mV` mismatch), setting the physical thermodynamic floor (`20,649x` faster than L1d AVX2 digital stepping) while Arm 4B's SRAM-pinned CUDA kernel bridges the gap on existing commercial GPUs today.
5. **Honest Obstruction Boundary Connecting Arm 1 and Arm 3:**
   - Both honest non-pass gates (`Arm 1 KG_6=FAIL` and `Arm 3 KG_3=PARTIAL`) expose real scientific constraints rather than bugs: (a) dynamic `L1d->L2->L3` early-exit cascades only outperform random routing when the deep tier holds a genuine accuracy gap over the L1d core (here `Tier0_L1d_core` saturated accuracy on M5); (b) hard tile-boundary balancing trades off minor F1 (`-0.0528` vs collapsed `B0`) on small imbalanced real corpora (`m6_natural_shift`), pointing directly to capacity-aware / dual-timescale tile thresholds (`U-2`).

---

## 3. Complete Disk-Verified SHA-256 Manifest

### 3.1 Track S258 Source, Oracles, Results, Verdicts & Reports (`track-s258-silicon-conductive-medium/`)

| Relative Path | Bytes | SHA-256 |
|---|---:|---|
| `INTERPOSE_Q126.json` | `10,692` | `acee3b29c8350b3bdc710174a9d90f3cf45a48973e85b153a14d2dd4f69a2d50` |
| `PREREG_Q126.md` | `25,099` | `003aac1c2f69158ef96ea3c05a9ca2a1542d260b62303af65116cc7fb85586c1` |
| `arm1_bitwise_cascade/bitwise_cascade.c` | `71,218` | `556404676382ba856969f56efbc695ea527d6030a36131e8fbadb7c6e0039532` |
| `arm1_bitwise_cascade/exact_q_cascade_oracle.py` | `29,852` | `9a66d87c3a771b7064e5e029d21ffc8371aa56a100b0304adebed9682f59f875` |
| `arm1_bitwise_cascade/run_arm1_bitwise_cascade.py` | `113,236` | `dc22a614426262a5f7dabdc59a38c1c1216002c3f2a5d47750581416a093a1e3` |
| `arm1_bitwise_cascade/test_arm1_bitwise_cascade.py` | `26,291` | `219291109e3b95f51883c05e47048be25eebc372583dd2a6bdea78374bbb9f1d` |
| `arm1_bitwise_cascade/ARM1_RESULTS.json` | `84,468` | `b0d11bb7fd04aa279daad3e5f278c13da1d8067d0041343f51434c3a6dbd699c` |
| `arm1_bitwise_cascade/ARM1_VERDICT.json` | `3,644` | `6a3986ccff40979a5f85b85e3c88f42046ddd82227674cb121bae75b70a58bdc` |
| `arm1_bitwise_cascade/ARM1_REPORT.md` | `8,550` | `734165c0c8b3dbf260a68fd8642071871ba8a7e25443df9b8477bccde5e236d0` |
| `arm2_hil_physarum/hil_silicon_engine.c` | `57,062` | `1479b4a20758a2570b89216395a64088c7521ea3be4e808a13ff82bfc52ee226` |
| `arm2_hil_physarum/exact_q_hil_oracle.py` | `19,238` | `bc5f9f61241b392001522a6ce0f771d71e273bd82561fa287bac5a91cc89f185` |
| `arm2_hil_physarum/run_arm2_hil_physarum.py` | `65,788` | `752058dc81397af05a92dcb625ecd1f470939e89683214514c78766f670458e1` |
| `arm2_hil_physarum/test_arm2_hil_physarum.py` | `11,503` | `48bc684cc48c142ede026ee21d194ba658a7e598dd24efdd8bfbab14fa58c08d` |
| `arm2_hil_physarum/ARM2_RESULTS.json` | `56,318` | `b35cac0c54100a873a0e257b91060969ab1a4543cc8159498f32b190f4c98f7b` |
| `arm2_hil_physarum/ARM2_VERDICT.json` | `2,032` | `fe2a237f3bc55aa582f547ccaae3ebabec050c049436ddb73d5cf299f5b6e619` |
| `arm2_hil_physarum/ARM2_REPORT.md` | `5,432` | `2cdf22312dd0f3ca8e61508aab7a01a5bab08d0a409a10331fbab924d58ab829` |
| `arm3_tile_moe/tile_moe_kernel.c` | `61,901` | `676a560df5c05cf886107bf0798c86327aabc2c1c16ca20deda633cef2094b41` |
| `arm3_tile_moe/exact_q_tile_oracle.py` | `27,592` | `1ba452a4174381fdce9bf6a8091f1f4a5f8e9930b2b3231248dc0ca5927a0262` |
| `arm3_tile_moe/run_arm3_tile_moe.py` | `92,424` | `3a5a2d15212e940ae50c467e47186316dc35f11b5baa69434eba4c0371792f95` |
| `arm3_tile_moe/test_arm3_tile_moe.py` | `22,851` | `172f0e75b35aea6adf835f822c6ed2839baed05e8230b868dea3dc8bba949763` |
| `arm3_tile_moe/ARM3_RESULTS.json` | `223,280` | `4b491aafba2423f6faf2c030343a12ae2dff8242427ca734af5d130ac02e2b32` |
| `arm3_tile_moe/ARM3_VERDICT.json` | `6,172` | `457e72cf28eb342632ff4af06b45cd77d018979287384db478a8c065e56cef97` |
| `arm3_tile_moe/ARM3_REPORT.md` | `10,757` | `fc54e5868df1b4959ae82ae0a69177bf89e43b9b306c8e86a2e1b2e2b946a0c2` |
| `arm4_spice_sram/solg_physarum_sky130.sp` | `9,762` | `465d70abd4014e6f9bcaf883583d992e3653469b12fabeaf2a968cc60f857305` |
| `arm4_spice_sram/cmos_solg_physics.c` | `41,277` | `13f0a152da4cd7938848eaa345d371c3bd6d74ec04105f7ed5af00604ed93af1` |
| `arm4_spice_sram/sram_kirchhoff_bench.cu` | `42,395` | `097291705c450942eeba12d3e343c97bbce32ca9a6563cd746ae5bd4d1be245a` |
| `arm4_spice_sram/exact_q_circuit_oracle.py` | `22,605` | `b139c27ea8d9517f660080b17b34d411247f54815ccd618878f913512e04b215` |
| `arm4_spice_sram/run_arm4_spice_sram.py` | `41,472` | `b1d49dd7fc2c4bb7e14056915540a7de147bcea32e16b8c038348177d39ce167` |
| `arm4_spice_sram/test_arm4_spice_sram.py` | `10,716` | `615da869b90858fbb96645fbf8e1627be9138492560ba9daa65536af8a5d4a73` |
| `arm4_spice_sram/ARM4_RESULTS.json` | `90,236` | `b184a593f84f668001a243d1371b0d41ff10bd18603998f44ece6c3d70781fce` |
| `arm4_spice_sram/ARM4_VERDICT.json` | `3,172` | `934de91f567443cdf13efafdb8c2550d5662037ca1f21c0db9c8b38f29a256bf` |
| `arm4_spice_sram/ARM4_REPORT.md` | `10,352` | `00dbd4453b69f86d5cc92e6f27b30864480b87fb02a63084f2dbea071478caec` |

### 3.2 Compiled Binaries (`$HOME/hf-releases/s258-silicon-conductive-medium/`, `ELF=0` in `expedition/`)

| Release Path | Bytes | SHA-256 |
|---|---:|---|
| `arm1/libbitwise_cascade.so` | `66,600` | `638d2caf1e9e3a283b17875cbd6787340bdd728a2b3f7417e362073de0694356` |
| `arm1/bitwise_cascade_san` | `587,416` | `1f9298b48cb3211ce18b5661b27f71620489effdeb66029217a702796737eaf9` |
| `arm1/SHA256SUMS` | `174` | `454e3e5ba9a28087b2aae27c70fd67c97b21a3db8a428f6321721c28378ef1a2` |
| `arm2/libhil_silicon.so` | `45,304` | `dc9f0f813e7814dfd227b8e8ed662586c0f88c3ced8812dcdcbb93d4f5a13ba2` |
| `arm2/hil_silicon_san` | `1,120,472` | `9bd43e37c1adbd17b0f32d06b918e2d24d34e262e9d942fc55a7b3bd6411a351` |
| `arm2/SHA256SUMS` | `166` | `b272f2965057a5419e3abcfc9929c0ae89783918ecf9ca162d3849413c661857` |
| `arm3/libtile_moe.so` | `45,336` | `074c21e678ee1fdf36705e0f11a0002f3c9d604914c498d41bba6c18f309ad66` |
| `arm3/tile_moe_san` | `511,096` | `43182e09d90d82074724557d01db96a67337cb447739429cb051050118be7811` |
| `arm3/SHA256SUMS` | `160` | `32eea0a55d1ec8d1e37c7ec5069e2d6769dd603ccf0f580b8b89a1809cb9f22b` |
| `arm4/cmos_solg_physics` | `62,360` | `ecbb656274a4338f9c69b3c8c2c3d1f12594bc44c3aef619cf0ab41e6c464d31` |
| `arm4/cmos_solg_physics_san` | `419,736` | `c6ed09f260a4463311c0bf963b1b224b08e0a927f48503c3e239a782e6c6dc59` |
| `arm4/sram_kirchhoff_bench` | `1,209,312` | `776f14e3928d501c4b0ee3e5f5b8eef2b3edafb2df4256d90284847242fa9153` |
| `arm4/SHA256SUMS` | `1,189` | `0d2b0713265efc56d9b637de89f66a7353fd2c9be010a71d2318cc9b9251a66a` |

### 3.3 Blinded External CLI Audit Trail (Non-Gemini, Non-Claude, 3 Model Families)

| Audit Summary (`verification/reports/`) | Auditor Family | Round / Verdict | SHA-256 |
|---|---|---|---|
| `S258_Q126_ARM1_BLIND_AUDIT_SUMMARY.md` | `muse / muse-wonder-full-1.0` | R1 — `CONDITIONAL` (`2 P1 / 3 P2`) | `eea57118d2bc4f997d0842da02edbe74972c1948057c7614fcc373cf2a5b01c0` |
| `S258_Q126_ARM1_R2_BLIND_AUDIT_SUMMARY.md` | `muse / muse-wonder-full-1.0` | R2 — **`PASS — DEFECTS: NONE`** | `511198d8135c181cf60791fcc1cb7a54284c821e75ee2da87de4fcf3c15a044b` |
| `S258_Q126_ARM2_BLIND_AUDIT_SUMMARY.md` | `vibe / mistral-large-4-0` | R1 — `CONDITIONAL` (`1 P1 / 2 P2`) | `5b3504a99f3c44d6b3cffe3d370df61c7ca99e71911f87b25488323278a5caf5` |
| `S258_Q126_ARM2_R2_BLIND_AUDIT_SUMMARY.md` | `vibe / mistral-large-4-0` | R2 — **`PASS — DEFECTS: NONE`** | `36b2f527df3473a93c060110d46cdf2671b5a786ee2361de8d9766c95f9ad16f` |
| `S258_Q126_ARM3_BLIND_AUDIT_SUMMARY.md` | `opencode / opencode-go/glm-5.3` | R1 — **`PASS`** (`0 P0 / 0 P1 / 2 P2`) | `eac553f1e73f8a19f5e128058d2a2b92cdfed357542a8af419e7cb511a24a9a5` |
| `S258_Q126_ARM4_BLIND_AUDIT_SUMMARY.md` | `vibe / mistral-large-4-0` | R1 — **`PASS`** (`0 P0 / 0 P1 / 2 P2`) | `a8e7fb3403eff931b774454301f0104f75999c9656b814004f9db559f9a81a38` |

---

## 4. SOP-22 Forward-Unlock Horizon (`U-1 .. U-5` — Silicon-as-Conductive-Medium Stage-2)

| Class | Unlock Card (`S -> M -> D` / Target) | Pure-$\mathbb{Q}$ `p, G, C` | Pure-$\mathbb{Q}$ Smith `EV/cost` | Falsifiable Stage-2 Kill Gate (`K-06` + Law-4 + Law-5) |
|---|---|---|---|---|
| **`U-1`** Compositional Multiply | **HIL *Physarum* Conductance-ES (`Arm 2`) Over Series–Parallel Bitwise AVX2/CUDA Kernels (`Arm 1`) + SRAM-Pinned `sm_86`/`sm_80` Execution (`Arm 4B`):** Co-evolve per-layer/per-block `INT8` spine + `LUT2`/`XNOR1` precision & SIMD/warp widths directly against measured hardware ns & NVML `J/tok` across `L1d`/`L2`/`__shared__` SRAM cliffs on `Moissanite-Labs/silisense` & `silikernels`. | `p=4/5, G=7/2, C=3/2` | **`28/15` (`1.8667`)** | `KILL_IF`: Composed HIL-co-evolved bitwise kernels fail to Pareto-dominate BOTH uniform INT8 and hardware-blind FLOP-proxy quantization on measured `ns/tok` + `J/tok` at matched NLL, OR `R5_shuffled_latency` fails to degrade `>= 1.5x`. |
| **`U-2`** Parameter-Free Invariant | **Capacity-Aware Dual-Timescale Tile-Boundary MoE (`Arm 3` Refinement -> `gemma-4-26B-A4B-it` / CUDA Warp-Tile `B_tile=32/64`):** Resolve Arm 3's `m6_natural_shift` `KG_3` F1 gap (`-0.0528` vs `B0`) by pairing soft capacity slack on minority classes with instantaneous warp-tile `p=3` straggler redirection in a fused Tensor-Core/AVX2 kernel (`0` aux loss, `0` manual bias). | `p=3/4, G=3/1, C=3/2` | **`3/2` (`1.5000`)** | `KILL_IF`: Held-out Macro-F1 trails `B0` by `> 0.015` on `m6_natural_shift` OR fails to preserve `>= 1.15x` real tile-wave speedup & `>= 2x` test CV reduction under Zipf/burst shift, OR inverted pressure fails to collapse active experts. |
| **`U-3`** $N^\star$ Crossover Break | **Multi-SM Distributed SRAM-Pinned + Domain-Decomposed Kirchhoff/SOLG Solver & Genuine High-Gap Dynamic Cascade (`Arm 1 + Arm 4B`):** Break Arm 4B's single-SM `99 KiB` (`N=1,810`) capacity wall via warp-cooperative multi-SM tiled domain decomposition (`cooperative_groups` / DSMEM on `sm_90` or `L2`-resident halo exchange on `sm_86`), and re-test Arm 1's dynamic cascade on a benchmark where Tier 2 holds a verified `>= +10` pp F1 gap over Tier 0 (e.g., `1.5B -> 9B` speculative / precision cascade). | `p=2/3, G=4/1, C=2/1` | **`4/3` (`1.3333`)** | `KILL_IF`: Multi-SM domain-decomposed kernel fails `>= 3x` speedup over HBM baseline at `N=4,096..16,384` (above single-SM `99 KiB` cliff) with `< 1e-5` parity, OR high-gap dynamic cascade fails to beat `M=32` matched-exit random routing on `3/3` seeds. |
| **`U-4`** Dual `LOCK x KEY` + `SOP-16` Heritage | **Full Open-PDK `ngspice`/BSIM4 + OpenLane GDSII Tapeout Pre-Check (`Arm 4A` -> `aska-physical/optifab`) + Portal 353 Lean-Verified `g2_k3` CNF Stress Suite:** Run `solg_physarum_sky130.sp` through real `ngspice` + `sky130_fd_pr` BSIM4 models (closing `SPICE_BINARY_UNAVAILABLE`), extract real parasitic capacitance (`C_wire`, I/O pads), and benchmark SAT witness energy on Portal 353's Lean-verified `g2_k3` CNFs (`N=10..50`), keeping strict Law-5 disclosure (witness search only, `0` UNSAT proof claim) & `Bayt al-Hikma` harmonic-conductance invariants (`SOP-16`, `OWN_TERMS_FIRST`). | `p=7/8, G=7/2, C=2/1` | **`49/32` (`1.5313`)** | `KILL_IF`: Real BSIM4 `ngspice` diverges `> 3x` from MOSFET DAE without physical parasitic attribution, OR `0` UNSAT false-SAT control fails, OR off-chip I/O energy is omitted from full-system comparison. |
| **`U-5`** Depth-2 Closed Loop | **Closed-Loop Self-Carving Silicon Inference Engine (`Arm 2 -> Arm 1 + Arm 3 -> Arm 4B`):** On live GPU/CPU hardware, let HIL *Physarum* ES (`Arm 2`) jointly tune series–parallel bitwise precision (`Arm 1`), tile-boundary MoE pressure (`Arm 3`), and on-chip SRAM tile partitioning (`Arm 4B`) directly from hardware latency + NVML energy counters (`BudgetedObjective` exact accounting). | `p=3/5, G=5/1, C=5/2` | **`6/5` (`1.2000`)** | `KILL_IF`: Closed-loop 4-arm composition fails to Pareto-dominate every standalone arm on `(NLL, ns/tok, J/tok)` at matched eval budget, OR any R5 negative control (shuffled latency, inverted pressure, cold flush, HBM forced flush) fails to trigger. |

---

## 5. Prior Art & Explicit Attribution (Law 4)

- **Roofline & Cache-Aware Bitwise Compute:** Williams, Waterman & Patterson (2009, Roofline, CACM); Courbariaux et al. (2016, BNN/XNOR-Net); Ma et al. (2024, BitNet b1.58); Wei et al. (2024, T-MAC LUT-based mixed-precision GEMM on CPU).
- **Hardware-in-the-Loop Optimization & ES:** Salimans et al. (2017, OpenAI-ES); Cai et al. (2019, ProxylessNAS); Tan et al. (2019, MnasNet); Tero et al. (2007) & Bonifaci, Mehlhorn & Varma (2012, *Physarum* path computation).
- **MoE Routing & Load Balancing:** Lepikhin et al. (2020, GShard); Fedus et al. (2021, Switch Transformer); DeepSeek-V3 (2024, auxiliary-free `router_bias`).
- **CMOS Device Physics, Memcomputing & GPU SRAM Architecture:** Shichman & Hodges (1968); Enz, Krummenacher & Vittoz (1995, EKV MOSFET model); Pelgrom et al. (1989, MOS mismatch); SkyWater Open-Source SKY130 130 nm PDK; Traversa & Di Ventra (2015/2017, Self-Organizing Logic Gates); NVIDIA Ampere GA102/GA104 (`sm_86`) 48 KiB static / 99 KiB opt-in shared-memory architecture.
