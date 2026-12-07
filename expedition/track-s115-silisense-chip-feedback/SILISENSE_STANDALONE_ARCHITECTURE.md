# `Project SiliSense` (`Moissanite-Labs/silisense`) — Standalone Architecture & `HoloSphere` Telemetry Bridge

- **Target Repository:** `Moissanite-Labs/silisense` (local staging target: `Projects/silisense/`, sibling to `Projects/holosphere/`)
- **Protocol Anchor:** `Track S115` (`PREREG-S115-SILICON-PHYSICS-FEEDBACK-OPTIMIZER-V1`) & `Track S113` (`W10-OBS-29` 7 Non-Textbook Silicon & Firmware Invariants)
- **License:** Apache-2.0 (matching `Moissanite-Labs/holosphere` and `Moissanite-Labs/silikernels`)

---

## 1. Mission & Strict One-Way Dependency Boundary

`Project SiliSense` turns verified microscopic chip-physics observables (`A3` third-order shockwave time-reversal asymmetry, `A5` sub-millisecond/fast-rail innovation precursors, `A7` multi-lag Schur-residualized nonlinear `uncore_w` copula mutual information, plus opt-in authorized `A1` ultrasonic VRM bicoherence and `A2` chiral CPU-vs-GPU VRM lateral TDOA) into:
1. **Workload & Kernel Signature Profiler (`H15a`):** Quantifying launch-burst shockwaves and PCIe/ring-bus contention across eager PyTorch vs. zero-spill fused `sm_86` kernels (`HoloSphere`, `silikernels`) at matched wattage (`CS-08`).
2. **Predictive Precursor Rail Governor (`H15b`):** Sub-50 µs `O(1)` causal ring-buffer innovation trigger damping micro-batch pacing *before* `SwPowerCap` / thermal hysteresis clamps SM clocks.
3. **Silicon-Observable Multi-Objective Kernel Autotuner (`H15c`):** Selecting `(block_t, num_warps, micro_batch, grad_ckpt)` under frozen composite weights `(0.15, 0.15, 0.10)` and `2.0σ` IAAFT significance hinges to optimize sustained `EDP = (mJ/tok) × (ms/tok)`.

**One-Way Zero-Bloat Invariant (`silisense -> holosphere`):**
- `Moissanite-Labs/holosphere` **never** imports `silisense`, **never** touches `intel-rapl`, NVML, `/proc/stat`, `/dev/snd/*`, or `/dev/video*`, and incurs **zero** per-token or per-layer hot-path overhead.
- Communication happens exclusively at step/epoch boundaries via two pure-stdlib frozen dataclasses (`HoloSphereStepTelemetry` -> `SiliSenseHoloSphereBridge.on_step_boundary(...)` -> `HoloSphereTuningProfile`), adjusting only semantics-preserving execution knobs (`backend`, `block_t`, `microbatch_size`, `inter_step_cooldown_ms`) and **never** mutating model weights or `WeftAuditShell` security thresholds.

---

## 2. Hard Two-Mode Privacy & Sensor Airlock

| Mode | Flag / Requirement | Allowed Endpoints | Forbidden Endpoints (Fail-Closed) |
| :--- | :--- | :--- | :--- |
| **Mode 1 (`telemetry-only`, Default)** | Default (`0` flags) | `intel-rapl` (`pkg_w`, `core_w`, `uncore_w`, `psys_w`), `nvidia-smi`/NVML (`gpu_power_w`, `sm_clock_mhz`, throttle flags), `/proc/stat` IRQ/ctxt, `cpufreq` | `/dev/video*`, `/dev/media*`, V4L2, IR LEDs (`ERR_CAMERA_FORBIDDEN`); `/dev/snd/*`, ALSA/PipeWire audio (`ERR_DMIC_DISABLED_DEFAULT`) |
| **Mode 2 (`dmic-authorized`, Opt-In)** | `--enable-dmic-authorized` + `--authorize-audio-window-sec (0, 300]` + `--pi-authorization-token` (monotonic expiry) | Mode 1 + `48 kHz` DMIC summary lenses (`A1`, `A2`, `A3-62us`, `A5-80ms`) with `AV=0` (zero raw waveform persistence) | `/dev/video*`, `/dev/media*`, V4L2, IR LEDs (`ERR_CAMERA_FORBIDDEN`); expired windows (`ERR_AUDIO_WINDOW_EXPIRED`) |

---

## 3. Standalone Repository Layout (`Moissanite-Labs/silisense`)

```text
silisense/
├── LICENSE                          # Apache-2.0
├── pyproject.toml                   # Minimal deps: numpy, scipy (zero torch/CUDA hard dependency)
├── Makefile                         # test-3mode (-I -B, -I -O -B, -I -B -W error), bench-synthetic, audit
├── README.md                        # Two-Mode Airlock, Lenses A1/A2/A3/A5/A7, Quickstart
├── docs/
│   ├── PREREG_S115_PROTOCOL.md      # Locked H15a/H15b/H15c falsifiable kill gates & controls
│   └── CROSS_ORG_OPERATORS.md       # Stage-B operator slots (aska-physical impedance demod, loom L1)
├── silisense/
│   ├── __init__.py
│   ├── errors.py                    # SiliSenseError, SiliSensePermissionError, SiliSenseValueError
│   ├── airlock.py                   # AudioAuthorizationGate, validate_endpoint_path, camera/IR hard ban
│   ├── surrogates.py                # Vectorized IAAFT, median-PSD complex surrogates, circular shift, Holm
│   ├── lenses/
│   │   ├── a3_asymmetry.py          # Third-order increment skewness + Westfall-Young max-|z| IAAFT
│   │   ├── a5_precursor.py          # Causal EMA innovation z-score + circular-shift lead-lag
│   │   ├── a7_uncore_copula.py      # Multi-lag Schur OLS residualization + Miller-Madow rank-copula MI
│   │   ├── a1_bicoherence.py        # Opt-in Mode-2 Kim-Powers [6, 23] kHz bicoherence
│   │   └── a2_chiral_tdoa.py        # Opt-in Mode-2 [18.5, 22.2] kHz chirality + sub-sample GCC-PHAT TDOA
│   ├── collectors/
│   │   ├── rapl_sysfs.py            # Wraparound-safe intel-rapl energy_uj finite-difference reader
│   │   ├── nvml_smi.py              # List-argv nvidia-smi / NVML power, SM clock, & SwPowerCap reader
│   │   └── proc_irq_clock.py        # Mode-1 /proc/stat IRQ/ctxt & cpufreq scaling_cur_freq reader
│   ├── optimization/
│   │   ├── ababab_evaluator.py      # H15a paired ABABAB + <=5% equal-wattage pacing evaluator
│   │   ├── precursor_governor.py    # H15b O(1) causal PrecursorThrottleGovernor + 1Hz/Shuffled controls
│   │   └── kernel_autotuner.py      # H15c locked-weight composite EDP autotuner
│   └── bridges/
│       └── holosphere_hook.py       # HoloSphereStepTelemetry -> HoloSphereTuningProfile step-boundary bridge
└── tests/
    ├── run_all.py                   # Deterministic 3-mode -I runner (0 bare asserts, 0 sensor opens)
    ├── test_airlock_r5.py
    ├── test_lenses_and_nulls_r5.py
    └── test_governor_autotuner_r5.py
```

---

## 4. Phase-2 Cross-Org Exact-Operator Roadmap (`EXP-Q22a..d`, Law-5 Stage-B Distilled)

All cross-org transfers enforce **Law 5** (coordinate-/noun-free typed mathematical operators with explicit obstructions, keeping locked `PREREG-S115` immutable):

1. **Zero-Float Monotone-Invariant Telemetry Lenses (`Foundation-0/cave-expedition#26`, `Track S20c`):**
   - `OP1_SEAM1`: Sliding $W = 32$ Sherman–Morrison causal leverage shock as a zero-float companion to `A5` fast-rail innovation precursors.
   - `OP2_SEAM3`: $O(N)$ Horizontal Visibility Graph $\beta_1$ + $m = 3$ ordinal $7 \times 7$ Hodge-curl $\Phi_{\mathrm{asym}} \in \mathbb{Q} \cap [0, 1]$ as a monotone-reparameterization-invariant companion to `A3` third-order skewness.
   - `OP3_F3`: Lag-3 Jury stability + $\operatorname{In}(I_3 - T^\top T)$ + non-normal commutator $\kappa_{F3}$ to flag non-normal transient thermal amplification ahead of `320×`-lagged EC `psys`.
   - *Obstruction:* `WHT_PHASE` surrogates are paired alongside (never replacing) Fourier IAAFT surrogates.
2. **Runaway-Free Lyapunov & Smooth $L^{5/3}$ Shared-Heatpipe Damping (`Foundation-0/cave-expedition#27` & `aska-physical`):**
   - Exact downward-rounded `binary32` (`floor_to_exact_f32`, `0`-ULP overshoot) Lyapunov update $g_{t+1} = \max(g_{\min},\, g_t / (1 + \alpha u_{5/3,t}^2))$ over the $C^1$ shared-heatpipe excess norm $u_{5/3} = (\sum_i \max(0, P_i - P^{\text{cap}}_i)^{5/3})^{3/5}$ (`UX582HS` `65/95/115 W` CPU+GPU thermal envelope, `0 MiB` compositor VRAM invariant), paired with `gateAsymmetric` `.okRecovery` to prevent trust-region deadlock when initial headroom $R(u_0) < 0$.
   - **Delay-Bandwidth Stability Lock ($f \cdot \tau < 1/6$):** $|1 - e^{-i2\pi f\tau}| < 1 \iff f\tau < 1/6$ (`check_delay_bandwidth_lock`), proving `80 ms` firmware `psys_w` destabilizes feedback loops above `2.083 Hz` whereas `5 ms` `RAPL+NVML` supports stable closed-loop damping up to `33.33 Hz`.
3. **Pre-Adaptation Residual Latch, Quotient-Fork Resolution, & Anti-Goodhart Ratchet (`siliconcordat/loom#9`, `Proven-Commons/mcproof#19`):**
   - **Gate Contract 4 Pre-Adaptation Projection Latch (`PreAdaptationResidualLatch`):** Freezes raw pre-tuning `(A3, A5, A7)` residuals prior to rail/kernel updates so post-tuning $\sin^2\angle(w, \operatorname{col}\Phi)$ alarm attenuation never masks open thermal/EDP pathology.
   - **2-Step `mean_watt` Quotient Fork & 5-Gate Exact-$\mathbb{Q}$ Ratchet:** Resolves the 2-step bursty quotient fork of scalar `mean_watt` (`Scalar-MeanWatt-EDP-Tuner`), bounds DVFS switching cost via `cyclicSwitchDist` (`TransitionBounds.lean`), and enforces structured hardware exit codes (`75 THERMAL_STOP`, `76 OOM`, `77 PREFLIGHT_FAIL`, `78 MEM_PRESSURE`, `79 SIGNAL_GATE_FAIL`, `80 CALIBRATE_FAIL`, `81 INFRA_ERROR`) plus pure-`Fraction` outside-anchor anti-Goodhart gates on `H15c`.
4. **Bare-Metal `100 Hz` C11 `RDTSC`+RAPL Substrate & Time-Locked Impedance Tomography (`Moissanite-Labs/silikernels#1`, `Moissanite-Labs/weft#132`, `Foundation-0/spectral-inertia`, `aska-physical/impedence-analyzers`):**
   - Low-overhead C11 `RDTSC` + `5× intel-rapl` `100–200 Hz` microprobe emitting `64 B` cache-line-aligned frames (`uint64` monotonic `ns`).
   - Knee-concentrated `7`-tone multi-frequency PDN/thermal fractional Cole–Cole impedance probing (`7.14×` Fisher conditioning speedup) strictly **time-locked first via `A5` step/innovation edges** ($\hat{\tau}_d$) so free delay never absorbs parallel-shunt phase, plus quartic SOS rank certification $\Phi_{x_0,\tau}$ on Mode-2 `4×4` cross-spectral matrices $S_{ij}(f)$.

