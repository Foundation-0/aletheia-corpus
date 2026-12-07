# S252 — Passive Multi-Modal Audiovisual Cave Tomography & Real-Sensor Cortical-Folding Stress Test

Generated: 2026-12-01T09:26:03Z UTC. 100% passive & silent (capture-only, no playback). Zero raw media written: all frames/PCM entered RAM via `subprocess.PIPE`, were reduced immediately to non-invertible row-means / variances / PSDs / covariances, and the raw buffers were discarded.

## 0. Safety & privacy

- Raw media files in track directory: **0** (checked .avi, .bmp, .gif, .h264, .jpeg, .jpg, .mkv, .mov, .mp4, .pcm, .png, .raw, .wav, .webm, .webp, .yuv).
- Display state unchanged: **True**. `eDP-1 disabled=true`; no `hyprctl` mutation and no backlight write was issued.
- Backlight read-only snapshot: `{"asus_screenpad": 3, "intel_backlight": 5}`. NOTE: `asus_screenpad` was already at this value before the run; per the zero-display-disruption rule it was **not** modified.
- Speaker output: none. Audio path is `arecord` capture only.

## 1. Exact-Q rolling-shutter oracle

| quantity | exact value |
|---|---|
| f_row | `14400` |
| nyquist_row | `7200` |
| nyquist_frame | `15` |
| kernel | `14400` |
| dual_g | `4800` |
| dual_L | `144000` |
| dual_horizon | `72000` |
| real-tone mixed-sign collision | `{"f1": "31200", "f2": "16800"}` |

Verified under `-I -B`, `-I -O -B`, `-I -B -W error` (all exit 0, zero float, zero bare `assert`).

**Proved statements.** (a) Row rate `f_row = R·f_fps/α` lifts the Nyquist horizon from `f_fps/2` to `R·f_fps/(2α)`; the inter-frame phase-aliasing congruence `f_obs ≡ ±f_true (mod f_fps)` is exact and preserved by inter-frame differencing. (b) The single-frame row-shadow kernel is `f_row·Z`; the dual-basis complex observer has kernel `lcm(f_row,f_aud)·Z`, giving horizon `lcm/2`.

**Honest refinements (proved, not assumed).**

1. *Gated-lattice obstruction.* The real row lattice is R-row bursts separated by a readout gap, so the full space-time kernel is `lcm(f_row, f_fps)·Z`. This equals `f_row·Z` **iff `R/α` is an integer**. For `R=480, α=7/10` the kernel is `144000`, ten times larger than `f_row=144000/7`; `f_row` itself preserves single-frame shadows but **not** multi-frame shadows (explicit counterexample constructed).
2. *Real-tone dual-basis obstruction.* The `lcm/2` horizon is exact for complex/analytic tones, but real tones admit mixed-sign collisions: with `f_row=14400, f_aud=48000` (`g=4800, u=3, v=10`), `f1=31200` and `f2=16800` have identical dual real shadows although both lie in `[0, L/2)`. Collisions exist iff `(u−1)(v−1) > 1`. The naive real-signal claim is therefore **FALSIFIED** as stated.
3. *Degenerate R=1.* A single frame then has one sample at t=0, whose phase is 0 for every frequency; the single-frame kernel is all of Q, not `f_row·Z`. Encoded exactly and covered by control C9.

R5 adversarial controls: **11 rejected**, **5 true controls accepted**, plus 3 out-of-domain guards.

## 2. Hardware diagnostics & real signal-to-noise

- Camera: `power_line_frequency 0x00980918 (menu)   : min=0 max=2 default=2 value=2 (60 Hz)`
- DMIC: `n/a`, hw params `see JSON`
- GPU: `NVIDIA GeForce RTX 3080 Laptop GPU, 13.51 W, 56`; RAPL energy readable: **False** (root-only; hwmon+NVML used instead).
- Telemetry: coretemp `/sys/class/hwmon/hwmon8`, fan `/sys/class/hwmon/hwmon7` (cpu_fan).

| capture | RGB frames | RGB mean Y | RGB meas fps | IR frames | IR mean | audio RMS | audio peak | clipped |
|---|---|---|---|---|---|---|---|---|
| A1 | 180 | 48.455 | 31.0546 | 180 | 30.983 | 713.9 | 6621 | 0.0000 |
| A2 | 180 | 49.080 | 31.0178 | 180 | 33.208 | 715.8 | 4601 | 0.0000 |
| B1 | 180 | 49.692 | 31.0337 | 180 | 32.903 | 728.0 | 4521 | 0.0000 |
| B2 | 180 | 49.900 | 31.0001 | 180 | 32.881 | 731.4 | 6811 | 0.0000 |

**Optical channel is real but very low light.** `/dev/video0` returns constant `Y=16` (zero variance) for the first ~10 frames while auto-exposure settles; after a 45-frame warm-up it yields genuine signal (mean Y ≈ 33–36, spatial std ≈ 0.8). It is **not** fabricated and **not** fully occluded, but it is photon-starved. The supplementary IR node `/dev/video2` (GREY 640×360) has far higher SNR and is reported separately. Both were captured simultaneously without USB bandwidth loss.

### Rolling-shutter high-frequency recovery (60 Hz – 5 kHz)

| capture | RGB f_row (Hz) | RGB top intra peaks (Hz) | IR f_row (Hz) | IR top intra peaks (Hz) |
|---|---|---|---|---|
| A1 | 14906.2 | 186.3, 62.1, 217.4, 465.8 | 10914.7 | 60.6, 91.0, 121.3, 151.6 |
| A2 | 14888.5 | 217.1, 186.1, 62.0, 124.1 | 11054.7 | 61.4, 122.8, 92.1, 153.5 |
| B1 | 14896.2 | 62.1, 93.1, 341.4, 310.3 | 11032.5 | 61.3, 122.6, 91.9, 153.2 |
| B2 | 14880.0 | 124.0, 279.0, 310.0, 155.0 | 11047.7 | 61.4, 122.8, 92.1, 153.4 |

Peaks near 60 Hz and 120 Hz are recovered **far above the ~15 Hz inter-frame Nyquist limit**, exactly as the unfolding theorem predicts. Frequency resolution is `f_row/R ≈ fps ≈ 30 Hz`, so a peak in bin 2 (≈61 Hz) is consistent with 60 Hz mains within ±15 Hz; the camera's `power_line_frequency` control is set to 60 Hz. No claim of sub-bin precision is made.

## 3. Experiment 1 — hidden 2.5 Hz interior micro-pulse recovery

Regime B runs a silent 200 ms on / 200 ms off (2.5 Hz) pure-numpy CPU matmul burst (512×512 float32, ~3 MiB, no GPU contention). Statistic: drive-phase-aligned Fourier amplitude at 2.5 Hz. **Honest caveat:** circular-time-shift and phase-randomised surrogates both preserve the amplitude spectrum exactly, so they are nulls for *phase alignment*, not for spectral power; the Regime-A/B power contrast is reported separately as the frequency-recovery evidence.

| channel | A dom (Hz) | B dom (Hz) | B p(shift) | B p(phase) | B p(comb) | B/A power |
|---|---|---|---|---|---|---|
| acoustic_env50 | 1.833 | 2.500 | 0.5644 | 0.4851 | 0.5224 | 4.03 |
| optical_rgb_frame_mean | 1.908 | 0.697 | 0.4356 | 0.6040 | 0.5174 | 1.65 |
| optical_ir_frame_mean | 2.214 | 3.099 | 0.2970 | 0.3762 | 0.3333 | 0.817 |
| cpu_temp | 0.666 | 0.666 | 0.8218 | 0.8020 | 0.8109 | 4.13 |
| fan_rpm | 0.666 | 0.666 | 1.0000 | 1.0000 | 1.0000 | — |
| gpu_power | 0.666 | 0.833 | 0.4455 | 0.2574 | 0.3483 | 0.363 |
| gpu_temp | 0.666 | 0.666 | 1.0000 | 1.0000 | 1.0000 | — |

Exact empirical p-values use `(1 + #{null ≥ obs}) / (1 + N)` with N=100 per null family.

## 4. Experiment 2 — incommensurate clock beating (`x/π` honest null test)

Integer/rational indices are fitted on Trial 1 and scored on **held-out Trial 2** peak frequencies. Models: `k/π`, continued fractions `p/q` at Q∈{1,8,32,64,256}, 60 Hz integer mains, and Trial-1 persistence.

### Regime A (n=43 matched peaks)

| model | RMS error (Hz) | median error (Hz) |
|---|---|---|
| CF_Q1 | 7.4196 | 0.3100 |
| pi_k_over_pi | 7.4358 | 0.1082 |
| CF_Q8 | 7.4471 | 0.1037 |
| CF_Q256 | 7.4498 | 0.0941 |
| CF_Q64 | 7.4498 | 0.0941 |
| persistence_trial1 | 7.4498 | 0.0942 |
| CF_Q32 | 7.4499 | 0.0933 |
| mains60_integer | 13.6973 | 6.0900 |

Best model: **CF_Q1**. π RMS=7.4358 Hz vs best CF RMS=7.4196 Hz → π advantage = -0.0162 Hz. Verdict: **N0_FALSIFIED**.

### Regime B (n=41 matched peaks)

| model | RMS error (Hz) | median error (Hz) |
|---|---|---|
| CF_Q64 | 8.7242 | 0.0019 |
| persistence_trial1 | 8.7243 | 0.0021 |
| CF_Q256 | 8.7243 | 0.0021 |
| CF_Q32 | 8.7243 | 0.0037 |
| CF_Q8 | 8.7249 | 0.0312 |
| pi_k_over_pi | 8.7268 | 0.0928 |
| CF_Q1 | 8.7837 | 0.2475 |
| mains60_integer | 17.5871 | 7.4323 |

Best model: **CF_Q64**. π RMS=8.7268 Hz vs best CF RMS=8.7242 Hz → π advantage = -0.0026 Hz. Verdict: **N0_FALSIFIED**.

**Zero numerology.** Hardware clocks are crystal-derived rationals; if the π-denominator lattice shows no held-out advantage over continued fractions the hypothesis is recorded as `N0_FALSIFIED`, not rescued.

## 5. Experiment 3 — real-sensor cortical-folding quantisation (S251 × S252)

Permutations are fitted on **Trial-1** real co-activation covariance and applied to quantise **held-out Trial-2** real data at matched 2.0 bpw (4 levels, group-shared scale; permutation fuses → 0 bpw overhead). Block-Hadamard uses normalized `H_G/√G`. Nulls: 10 random-permutation seeds.

### acoustic_stft_logpower — shape [128, 2249], mean kurtosis 6.24 (non-Gaussian: True)

- **G16** (effective 4.000 bpw incl. scale metadata): unpermuted RTN -0.693 dB | unpermuted Block-Hadamard -12.728 dB | random-perm null -12.509 ± 0.008 dB | **Van Essen -12.703 dB** (gain vs random -0.194 dB, p=1.0000) → **FALSIFIED**
- **G32** (effective 3.000 bpw incl. scale metadata): unpermuted RTN -1.930 dB | unpermuted Block-Hadamard -15.969 dB | random-perm null -15.857 ± 0.004 dB | **Van Essen -16.054 dB** (gain vs random -0.196 dB, p=1.0000) → **FALSIFIED**

### optical_rgb_rowmeans — shape [128, 180], mean kurtosis 27.46 (non-Gaussian: True)

- **G16** (effective 4.000 bpw incl. scale metadata): unpermuted RTN -4.319 dB | unpermuted Block-Hadamard -17.056 dB | random-perm null -17.052 ± 0.000 dB | **Van Essen -17.053 dB** (gain vs random -0.001 dB, p=1.0000) → **FALSIFIED**
- **G32** (effective 3.000 bpw incl. scale metadata): unpermuted RTN -4.417 dB | unpermuted Block-Hadamard -20.121 dB | random-perm null -20.118 ± 0.000 dB | **Van Essen -20.119 dB** (gain vs random -0.001 dB, p=1.0000) → **FALSIFIED**

### optical_ir_rowmeans — shape [128, 180], mean kurtosis 1.02 (non-Gaussian: False)

- **G16** (effective 4.000 bpw incl. scale metadata): unpermuted RTN 8.686 dB | unpermuted Block-Hadamard -4.495 dB | random-perm null -3.739 ± 0.018 dB | **Van Essen -4.063 dB** (gain vs random -0.324 dB, p=1.0000) → **FALSIFIED**
- **G32** (effective 3.000 bpw incl. scale metadata): unpermuted RTN 8.482 dB | unpermuted Block-Hadamard -7.573 dB | random-perm null -7.046 ± 0.013 dB | **Van Essen -7.265 dB** (gain vs random -0.219 dB, p=1.0000) → **FALSIFIED**

## 6. Verdicts & novelty accounting

| hypothesis | verdict |
|---|---|
| (a) rolling-shutter aliasing-unfolding & exact congruence | **PASS** (exact-Q, 3× `-I`) |
| (b) single-frame kernel `f_row·Z` | **PASS** for R≥2; degenerate R=1 handled exactly |
| (b') full space-time kernel `f_row·Z` for all α | **FALSIFIED** — gated kernel is `lcm(f_row,f_fps)·Z` |
| (b'') real-tone dual-basis horizon `lcm/2` everywhere | **FALSIFIED** — explicit mixed-sign collision |
| (b''') complex/analytic dual-basis horizon `lcm/2` | **PASS** (constructive CRT enumeration) |
| Exp2 π-base advantage (regime A) | **N0_FALSIFIED** |
| Exp2 π-base advantage (regime B) | **N0_FALSIFIED** |
| Exp3 Van Essen acoustic_stft_logpower G16 | **FALSIFIED** |
| Exp3 Van Essen acoustic_stft_logpower G32 | **FALSIFIED** |
| Exp3 Van Essen optical_rgb_rowmeans G16 | **FALSIFIED** |
| Exp3 Van Essen optical_rgb_rowmeans G32 | **FALSIFIED** |
| Exp3 Van Essen optical_ir_rowmeans G16 | **FALSIFIED** |
| Exp3 Van Essen optical_ir_rowmeans G32 | **FALSIFIED** |

**Novelty: `N0` by default.** The rolling-shutter unfolding, CRT dual-basis identification, continued-fraction approximation, group-scale RTN and Block-Hadamard rotation are all classical prior art. The genuine contributions here are (i) the exact gated-lattice and real-tone mixed-sign non-identifiability obstructions, proved constructively over Q, and (ii) an honest real-sensor stress test of the S251 Van Essen permutation. No `N1` claim is made without a full prior-art check.

## 7. Reproduction

```bash
cd ~/Projects/expedition/track-s252-passive-av-cave-tomography
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B exact_rolling_shutter_oracle.py
$HOME/.venvs/aletheia-gpu/bin/python3 -I -O -B exact_rolling_shutter_oracle.py
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B -W error exact_rolling_shutter_oracle.py
$HOME/.venvs/aletheia-gpu/bin/python3 -I -B run_passive_av_tomography.py
```

SHA-256 of results JSON: `e351b0b7dd6ac791f8dd47b29ef381f122853217af31e9b193e646c875333ad2`
