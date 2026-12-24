# Ankhdjet Live Portal + Passive Ternary Bulk / Active Hardware-MCP (`LPI-325`)

## Plain-English Intuition
1. A ternary weight is one of three physical choices on one transistor drain: connect to BL+, connect to BL-, or leave floating.
2. Ankhdjet compiles that choice into via and metal jog geometry, so the weights become the mask set and cost zero SRAM at inference.
3. Frozen metal is fast and dense but cannot adapt within a session.
4. Our Hardware-MCP context controller reads a small SRAM state before each token, energizes only 14 of 64 weight tiles, and adds a rank-8 Woodbury-Schur residual.
5. Block gating cuts bitline discharges by 76.78% here, because inactive tiles never pull a bitline down.
6. Linear context modulation alone cannot compute XOR: an additive key always gives Delta = S00+S11-S01-S10 = 0, while XOR needs -2.
7. A U(1)-invariant Hermitian bilinear gate on Paired-RoPE phasors supplies the missing binding: dot = Re(conj(u)v) = (2^nbits-1) - (i^j), invariant under any common SO(2) RoPE phase; the old raw ui[1]*vj[1] product (F09) collapses under rotation.
8. The controller is local SRAM logic, not a per-token network call, so selection stays inside the on-die latency budget.
9. All numbers below come from the live portal files or from deterministic stdlib execution, not from estimates of unmeasured silicon.

## Portal Excavation of `mpai17/ankhdjet`
- Clone: `scratch/portals/ankhdjet_portal`, read-only, HEAD `b9e364327afff441051560daf61434af6e3d95b2` ("Drop the compare test that measured the analog readout against the digital one"); Apache 2.0; created 2026-07-05, pushed 2026-11-06, 54 stars.
- Branches: `master` only; open PRs: 0; tags: 0. Author graph (9 public repos): `ankhdjet`, `tt_um_azara_cirom`, `tt_um_darga_cirom`, `ZyboGPT`, `ShowdownEmuLink`, `Anomaly-Detection-ML`, `Single-Cycle-Processor`, plus forks `EmulatorJS`, `freqtrade-Fourier`.
- Pipeline: HF checkpoint -> packed u8 / ternary float / opt-in absmean decode -> ternary IR (`Layer`, `WeightTensor`) -> `.wmat` mask program + SystemVerilog structure-only emission + LEF/Liberty abstracts -> Magic/KLayout/netgen/ngspice/Yosys/OpenROAD/LibreLane signoff; strict refusal of non-ternary storage (bf16 coercion reproduces only 98.47% of packed values).
- Exact SKY130 mechanism (`cell/sky130/bitcell_v4/gen_mask_programming.tcl`, `docs/bitcell_spec.md`): `bitcell_v4` 1T NOR, `sky130_fd_pr__nfet_01v8` W=0.42/L=0.17 um, pitch 1.70 x 1.30 um = 2.21 um2/weight, 64 rows per bitline, tap cell every 8 rows. Per cell: drain M1 fill plate + via1 (0.26 um); +1 adds M2 jog 1.465 um + via2 (0.28) + M3 pad + via3 (0.32) + M4 BL+ strip; -1 adds M2 jog 0.800 um + via2 to BL- M3 strip; 0 has no via and a floating drain stub. Adjacent jog abutment shorts were caught only by flat-extraction LVS.
- Real numbers: 64x32 macro LEF 54.600 x 97.900 um, Liberty 5347.8 um2 (2.6112 um2/weight); `test0.wmat` = 500/513/1035 of +1/-1/0, bit-exact against `.wpos.memh`, `.wneg.memh`, and all 2048 `.lvs.spice` drain nets; chip 0.85 x 0.30 mm at 25 ns, DRC 0 / LVS 0 / clean STA; extracted BL wire cap 27-37 fF, BLP-BLN coupling 7.27 fF; ngspice Table VII 3.66 pJ macro read at tt/27C/1.80V and 0.98-1.73 pJ per sensed weight; digital sampler readout at one eighth analog sense area; full 2B-4T emission 210 layers, 128,400 macros, 2.084B weights, 210/210 bit-exact, `ttsky26c` silicon expected 2027.
- Anchored ASAP7 (7 nm) data (`docs/results.md:60-91`): digital controller 107.85 um2 vs 22,207.5 um2 SKY130 (205.9x); 256-row/A8 full model 178.1 mm2 = cells 56.3 mm2 (2.08B x 0.027 um2/wt) + periphery 51.7 + KV SRAM 50.3 + attention 0.7 + overhead 19.1; compacted bare-pitch cells about 17 mm2 (total about 127 mm2). Model estimates, not silicon.

## 5-Technology Decision Matrix
| Tech | Physical mechanism | Density / energy strength | Exact kill wall | Verdict |
|---|---|---|---|---|
| Ankhdjet | SKY130 1T NOR drain via/metal jog to BL+, BL-, or float; full-swing digital sampler | 2.21 um2/weight cell, 2.6112 um2/weight macro; 0.98-1.73 pJ/weight (simulated, analog tier) | Immutable mask; 130 nm periphery dominates (157.7 of 255.1 mm2 at 22M); BiROMA 2-wt/1T NO-GO at SKY130; ASAP7 cell+periphery misses 32 mm2 budget | GO (open substrate) |
| HNLPU | 3D metal-wire topology (Metal-Embedding) instead of 2D device grid | 15x density; 60/70 masks shared incl all EUV; 112x mask NRE cut; 249,960 tok/s, 36 tok/J | 13,232 mm2 die, $59.46M-$123.5M NRE at 5 nm; annual weight-update assumption; closed masks | WATCH (economics) |
| BEOL MOM-Cap / MINIMALIST | Passively charged metal capacitors above active CMOS/SRAM; charge-domain switched-cap IMC, transmission gates, clocked comparator | Zero static leakage, no sneak paths, selector-less crossbar, 3D BEOL stacking above active SRAM | kT/C and mismatch cap analog resolution near 4-8 bits; O-E converter/refresh tax; MINIMALIST is GRU-scale, no LLM density proof | WATCH (hybrid context) |
| Taalas HC1 | TSMC N6 815 mm2, 53B transistors, 1T via mask-ROM + 192 MB SRAM for KV and rank-16 LoRA | ~17,000 tok/s/user on Llama-3.1-8B, 200-250 W, ~13 mJ/token; two-mask model swap | Closed node/compiler/tooling; one frozen base model; mask respin economics; AMD acquisition | SKIP as open stack, benchmark only |
| Taichi (Science 2024) | Diffractive-interference hybrid photonic chiplet, 160 TOPS/W, million-neuron scale | 91.89% on 1623-class Omniglot; high TOPS/W for shallow fixed tasks | Electro-optic/electrical nonlinearity conversion energy and latency; ~100x128 um diffractive tile to mm2 photonic footprint; fan-out and thermal crosstalk cap LLM weight density | SKIP for LLM density |

## Prototype Verification Table
- Probe compiled a 128x128 frozen bulk via `ankhdjet.backend.wmat.emit_wmat` + `emit_layer_grid` (64x32 chunks) with the real `weights/test0.wmat` tile embedded verbatim in chunk (1,1); verifier is pure stdlib and consumes pinned artifacts (`frozen_bulk.wmat` sha256 `2077db2a55887d0b...`).
- Compiled bulk: +1=4573 (27.91%), -1=4627 (28.24%), 0=7184 (43.85%); via1=9200, via2=9200, via3=4573 (22,973 vias), M2 jog 10,401.0 um; 8 macros, 0 padding, 16,896 `.wmat` bytes; 2.21 um2/wt cell pitch (36,208.6 um2) and 2.4690 um2/wt with 15 tap rows (40,451.8 um2).
- Real tile `test0`: +1/-1/0 = 500/513/1035, 2526 vias, 1142.9 um M2 jog, 5345.3 um2 LEF area; 64x32 `.wmat` <-> `.wpos/.wneg.memh` <-> 2048-transistor `.lvs.spice` all bit-exact.
- Controller: K=64 tiles of 16x16, L=14 active (21.875% <= 21.9%), fill 7/32 / (1/8) = 4/7 >= 4/7, rank r=8 <= 15; production 32-layer d=4096 fit gives 32,071,936 bits for r=15 <= 4 MiB and 34,177,024 bits for r=16 > 4 MiB.

| Baseline | Linear shift mean rel L2 | 4x4 XOR acc | 8x8 XOR acc | Additive-key Delta | BL toggles / 128 rows | Energy |
|---|---:|---:|---:|---:|---:|---:|
| `frozen_only` | 153.5515% | 56.25% | 42.19% | 0.0000 | 9200.0 | 1052.250 pJ |
| `linear_mcp` | 42.8630% | 56.25% | 42.19% | 0.0000 | 2136.5 | 244.362 pJ |
| `bilinear_mcp` | 42.8630% | 100.00% | 100.00% | -2.0000 | 2136.5 | 244.362 pJ |
| `random_mask_null` | 111.5639% | 56.25% | 42.19% | 0.0000 | 2136.5 | 244.362 pJ |
| `fp64_reference` | 0.0000% | 100.00% | 100.00% | -2.0000 | 9200.0 | 1052.250 pJ |

- Energy proxy: C_line = 3.66 pJ / (32 x 1.80^2) = 35.301 fF, 0.114375 pJ per BL+/BL- discharge; MCP block gating gives 76.78% fewer toggles and 807.888 pJ saved per 128-row sweep. Ternary quantization floor on active tiles is 43.1749% relative L2 for this synthetic fp64 target.
- Woodbury identity `max|LHS-RHS| = 1.665e-16`; `max|C*C^-1-I| = 3.331e-16`.
- **U(1) Paired-RoPE fix (P0):** both u and v receive the SAME nontrivial SO(2) phase `(3/5,4/5)` and multi-position phases `t=4095, 1_000_000` (tied frequency); `dot = sum 2^b Re(conj(u)v)` and `cross = sum 2^b Im(conj(u)v)` give max drift `0.000e+00` and `8.882e-16` (<= 1e-14), `(2^nbits-1)-dot = i^j` with exact `Delta = -2.0000`, `100.00%` on 4x4 and 8x8 XOR, while linear baselines stay at `Delta = 0` (`56.25%` / `42.19%`).
- **ASAP7 (7 nm) periphery area kill-gate (LPI-322 convergence):** against 3-5 nm SRAM `35.433 mm^2` (`z <= 0.016124 um^2/bit` tie wall) and `32 mm^2` (`z <= 0.012926 um^2/bit` budget wall), exact `areas(replace(Case(), cell=z))` gives bare cell `0.01350 um^2/bit -> 32.616 mm^2` (beats SRAM, misses 32 mm^2), cell+periphery `0.02596 um^2/bit -> 45.995 mm^2` (Kaizen `45.997 mm^2`, **FAILS** SRAM by `+10.56 mm^2`), compacted `0.004087 um^2/bit -> 22.509 mm^2` (**PASSES** both).
- **Law-5 separation (metaphor kill):** the passive-bulk Woodbury *inverse* crossover `r*_pas = 0.3955 N` for `(A + U C^{-1} V^T)^{-1}` is mathematically distinct from the block-masked *forward* pass `y = (M * A) x + U C^{-1} V^T x`; row/tile masking alters `A` (invalidating any precomputed `A^{-1}`) and forward inference needs no `A^{-1}`. Do not conflate the two operators.
- Planted faults caught 9/9: F01 BLN->BLP polarity flip (556 cells, via3 4573->5129), F02 fill 0.4375 < 4/7, F03 bilinear gate ablated (8x8 42.19%, Delta 0), F04 corrupted `C^-1` (error 0.2486), F05 r=16 SRAM spill, F06 shuffled null 111.56% > 42.86%, F07 20/64 cap breach, F08 `.wpos.memh` drift, F09 RoPE-rotation invariance fault (old raw `ui[1]*vj[1]` under `(3/5,4/5)`: `Delta=-0.0800`, 4x4 `12.50%` / 8x8 `9.38%` collapse vs fixed Hermitian `100.00%`, `Delta=-2.0000`).
- 3-mode R4: `CUDA_VISIBLE_DEVICES="" python3 -I -B`, `-I -O -B`, `-I -B -W error` all exit 0, 0 stderr, 0 bare asserts, 9/9 planted faults caught, byte-identical stdout SHA-256 `8e0f57fd8bf6eaafea600f501cbddd01e5864375f94675d8be3163ca6a373967`.
- Honest limits and next steps: switching activity is a capacitance-only proxy, not ngspice; the XOR task uses a compiled additive-key dictionary slice, not a trained LLM layer; the linear target is context-gated fp64, so the 153.55% frozen_only error reflects dropped inactive blocks rather than a quantized full-model loss. Next: replay this `.wmat` through `gen_mask_programming.tcl` + extracted 64x32 macro in ngspice across tt/ss/ff corners, measure real BL+/BL- toggle energy with SRAM gating, and check row-decode/precharge overhead against the 76.78% proxy.
