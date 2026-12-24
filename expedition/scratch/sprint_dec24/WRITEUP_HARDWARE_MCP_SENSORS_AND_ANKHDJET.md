# Passive Metal Weights and Active Context Control: Live Laptop Telemetry and the Ankhdjet Substrate

Digital chips burn most of their energy hauling weights back and forth between memory and arithmetic units. A human brain avoids that tax by storing structure in physical wiring and activating only the small subset of circuits that match the current context.

We tested both halves of a silicon counterpart. First, we wired live machine sensors to a Woodbury-Schur selection rule on this laptop. Second, we paired passive metal-wired ternary weights from the open-source `ankhdjet` compiler with a small active SRAM context layer.

## Part 1: Live Sensor Steering on This Machine

We connected the Woodbury-Schur determinant rule and a four-axis minimax safety guard to 75 live sensors on this Intel i9-11900H and RTX 3080 Laptop machine over 160 randomised windows (22.55 seconds, read-only access). The Woodbury-Schur rule picks whichever sensor shrinks total uncertainty the most per microsecond of read time.

The minimax safety guard runs first so no single risk axis (package temperature, package power, GPU power, or VRAM) gets starved while determinant selection chases easier signals. Together, they identified 63 of 64 working-set cache tiers (20 KiB L1, 640 KiB L2, 10 MiB LLC, and 40 MiB DRAM), compared to 16 of 64 without timing probes.

Held-out runtime forecast error dropped from 2,397 microseconds (static blind) and 1,914 microseconds (random polling) down to 1,047 microseconds. That slightly beat polling all 75 sensors (1,093 microseconds at 1,360.9% read tax). Direct `ctypes` NVML calls read all seven GPU counters in 130.89 microseconds, 188 times faster than calling `nvidia-smi` (24.54 milliseconds).

Pure determinant selection skipped package power 11 times on held-out windows (catching 18 of 29 relative thermal and power spikes) and missed a planted heat trap completely. Adding the minimax guard covered all four safety axes on every window and lifted spike recall to 20 of 29.

| Policy (64 held-out windows) | Forecast RMSE (us) | Spike recall | Read tax | Kernel time (ms) | Kernel + reads (ms) | EDP (mJ ms) |
|---|---:|---:|---:|---:|---:|---:|
| Woodbury + safety guard | 1,047 | 20/29 | 32.0% | 3.247 | 4.288 | 736.4 |
| Static blind | 2,397 | 0/29 | 0.0% | 3.295 | 3.295 | 771.1 |
| Random poll (same budget) | 1,914 | 4/29 | 31.1% | 3.319 | 4.351 | 775.5 |
| Poll all sensors | 1,093 | 23/29 | 1,360.9% | 3.254 | 47.541 | 737.1 |
| Shuffled sensor null | 2,448 | 13/29 | 30.4% | 3.386 | 4.415 | 804.8 |

The overall verdict is partial because synchronous Linux polling cost more time than the kernel saved. A single 3.3 millisecond CPU job saved 48 microseconds on average (95% confidence interval spanning zero), while reading `/sys` thermal, RAPL power, and timing counters took 1,040 microseconds plus 316 microseconds in controller logic.

In a live sparse test, total wall time rose from 3.983 to 5.662 milliseconds. For pure runtime forecasting alone, a single operand-touch timing probe (98.9 microseconds) reached 997 microseconds RMSE, beating the full sensor bundle at less than a tenth of the read cost.

That failure pins down the operating boundary. Per-kernel synchronous OS polling loses on millisecond jobs because Linux syscalls cost tens to hundreds of microseconds. Host telemetry belongs in an asynchronous background loop (around 10 Hz, zero critical-path wait) steering longer GPU thermal and VRAM regimes, while token-rate context control has to live on die in SRAM at nanosecond latency.

## Part 2: Passive Ternary Silicon (`mpai17/ankhdjet`) and the Active Context Layer

To test passive weight embedding on open tooling, we audited `mpai17/ankhdjet` (Apache 2.0, SKY130 130 nm PDK, full 2.084 billion weight emission bit-exact across 210 layers, `ttsky26c` test silicon expected in 2027). Each ternary weight in `{-1, 0, +1}` becomes metal and via geometry on a single 1T NOR transistor drain (`1.70 x 1.30 um`, `2.21 um^2` per cell, `2.6112 um^2` inside a 64x32 macro).

A `+1` weight routes through a 1.465 micrometre metal-2 jog to `BL+`. A `-1` weight routes through a 0.800 micrometre jog to `BL-`. A `0` weight leaves the drain floating with no via and zero switching energy.

Frozen metal cannot adapt within a session, so we paired a compiled `128 x 128` `ankhdjet` bulk array (22,973 vias, 10,401 micrometres of metal-2 jog, with the repo's real `test0.wmat` tile embedded verbatim) with a small active SRAM context controller. Before each token, the controller energises 14 of 64 tiles (`21.875%`) and adds a rank-8 Woodbury residual (`U C^-1 V^T x`).

In a capacitance-only proxy calibrated to the paper's Table VII `3.66 pJ` macro read (`35.301 fF` per bitline), gating off inactive tiles cut bitline discharges from 9,200 to 2,136.5 per 128-row sweep. Estimated bitline energy fell from 1,052.250 pJ to 244.362 pJ (a 76.78% cut).

Context steering also hits an algebraic wall on compositional tasks such as XOR. Any purely additive context bias leaves the four-corner contrast `Delta = S00 + S11 - S01 - S10` at zero, capping accuracy near chance (`56.25%` on 4x4, `42.19%` on 8x8). A bilinear coincidence gate supplies the missing product term (`Delta = -2`), reaching `100%` on both 4x4 and 8x8 XOR.

### Limits and One Bug Under Repair

- **Rotation invariance bug:** Our first `ankhdjet` prototype script computed rotation-invariant Hermitian inner and cross products from Paired-RoPE vectors, then discarded them and multiplied raw coordinates (`ui[1]*vj[1]`). Rotating keys by a `(3/5, 4/5)` phase broke that script (`100%` down to `12.5%` / `9.4%`). A fix is running to wire in our verified `U(1)`-invariant Paired-RoPE Hermitian lift (`100%` live 8x8 XOR with RoPE on at `t = 4,095` and `t = 1,000,000`, drift `2.22e-16`) plus an automated rotation fault check.
- **Periphery area kill-wall at 7 nm (`ASAP7`):** Comparing `ankhdjet`'s 7 nm `ASAP7` scaling table (`docs/results.md`) against our 3 to 5 nm SRAM area wall (`35.43 mm^2`) shows that bare passive cells (`32.62 mm^2`) beat SRAM, adding full periphery (`46.00 mm^2`) loses to SRAM by `10.56 mm^2`, and compacted layout (`22.51 mm^2`) wins. Periphery overhead, rather than the weight cell, decides the area contest.
- **Separate operators and proxy energy:** The passive-bulk Woodbury matrix-inverse crossover (`39.5%` rank fraction) does not apply to a block-masked forward pass, because masking changes the active bulk matrix and forward inference needs no inverse. The `76.78%` energy cut is also a capacitance proxy; measuring true row-decode and precharge cost requires replaying the compiled `.wmat` through `ngspice` across `tt/ss/ff` corners.

## Five-Technology Decision Matrix

| Technology | Physical mechanism | Main strength | Main kill wall | Current call |
|---|---|---|---|---|
| Ankhdjet | SKY130 1T NOR drain via/metal jog + digital sampler | Open Apache 2.0 stack; skips analog ADC wall; 2.21 um^2/wt cell | Frozen mask; periphery dominates area if uncompacted | Go (open testbed) |
| BEOL MOM-Cap / MINIMALIST | Metal capacitors stacked above active CMOS/SRAM | Zero static leakage; stacks directly above SRAM context plane | Thermal `kT/C` noise and mismatch cap resolution near 4 to 8 bits | Watch (hybrid context) |
| HNLPU | 3D metal-wire topology instead of 2D device grid | 15x density; 60/70 masks shared; 112x mask NRE cut | 13,232 mm^2 die and $59M to $123M NRE at 5 nm; closed masks | Watch (economics) |
| Taalas HC1 | TSMC N6 1T via mask-ROM + 192 MB SRAM for KV and LoRA | ~17,000 tok/s/user on Llama-3.1-8B at ~13 mJ/token | Closed toolchain; single frozen base; AMD acquisition | Skip as open stack |
| Taichi (Science 2024) | Hybrid diffractive photonic chiplet | 160 TOPS/W on shallow fixed vision benchmarks | Electro-optic conversion tax and mm-scale footprint kill LLM density | Skip for LLM weights |

Together, both tests narrow the next build to two concrete prototypes: an asynchronous zero-wait host telemetry daemon steering real GPU precision and tile regimes on this RTX 3080, and a compact-periphery `ankhdjet` ternary bulk paired with an on-die SRAM context controller using true `U(1)`-invariant Hermitian gating.
