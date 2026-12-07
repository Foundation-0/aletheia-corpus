# Track S252 (EXP-Q120): Passive Multi-Modal Audiovisual Cave Tomography & Real-Sensor Cortical-Folding Stress Test

**Strict Safety, Privacy & Scientific Rules:**
- Work strictly as ONE agent. Do NOT invoke subagents or Claude.
- **100% PASSIVE & SILENT:** ZERO speaker audio output! Do NOT play any sound.
- **ZERO RAW MEDIA ON DISK (HARD PRIVACY INVARIANT):** NEVER write any image (`.png`/`.jpg`/raw frame), video, or raw audio (`.wav`/`.pcm`/`.raw`) file to disk! Pipe `arecord` directly via `subprocess.PIPE` into Python RAM and read `/dev/video0` directly in Python RAM (using `cv2` or `v4l2` / `ffmpeg -f v4l2 ... pipe:1`), reduce IMMEDIATELY in RAM to **non-invertible 1D spatial row-means, row-variances, and Welch/FFT Power Spectral Densities (PSDs)**, and discard all raw buffers before returning! Verify at the end that 0 `.wav`, `.pcm`, `.png`, `.jpg`, `.mp4`, `.mkv` files exist inside the track directory.
- **ZERO DISPLAY DISRUPTION:** Do NOT touch `eDP-1` (must stay `disabled=true`) or `DP-3` brightness (`asus_screenpad` must stay lit at `>= 3`).
- **3x -I & Zero Bare `assert`s:** Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (and test `-I -O -B`, `-I -B -W error` on the exact-$\mathbb{Q}$ verifier & R5 test suite!). Honest `N0` default novelty accounting; report `FALSIFIED` honestly wherever a hypothesis fails!

## Track Directory
`$HOME/Projects/expedition/track-s252-passive-av-cave-tomography/`

## Deliverables

1. **`exact_rolling_shutter_oracle.py`** — Pure-stdlib exact-$\mathbb{Q}$ (`fractions.Fraction`, `int`, `math.isqrt`, ZERO `float`!) verifier proving:
   - (a) **Exact Rolling-Shutter Aliasing-Unfolding Theorem:** A frame-rate $f_{\text{fps}}$ sensor with $R$ scanlines scanned over active readout fraction $\alpha \in (0,1]$ samples at effective row rate $f_{\text{row}} = R f_{\text{fps}} / \alpha$, lifting the Nyquist horizon from $f_{\text{fps}}/2$ to $R f_{\text{fps}} / (2\alpha)$ while preserving exact phase-aliasing congruence $f_{\text{obs}} \equiv \pm f_{\text{true}} \pmod{f_{\text{fps}}}$ across inter-frame differences.
   - (b) **Exact Matched-Null Conservation & Non-Identifiability Obstruction:** Proves constructively over $\mathbb{Q}$ that two distinct high-frequency signals differing by an integer multiple of $f_{\text{row}}$ produce identical rolling-shutter row shadows (exact Cave $\mathcal{G}_{\mathrm{obs}}$ kernel / non-identifiability boundary!), whereas a dual-basis observer combining optical $f_{\text{row}}$ + acoustic $f_{\text{aud}}$ with $\gcd(f_{\text{row}}, f_{\text{aud}}) = g$ lifts the unambiguous horizon to $\mathrm{lcm}(f_{\text{row}}, f_{\text{aud}})/2$!
   - (c) **R5 Adversarial Falsification Controls** (domain-valid negative controls rejected by the real verifier, 0 bare `assert`s).

2. **`run_passive_av_tomography.py`** — Clean, reproducible, zero-raw-storage local hardware experiment:
   - **Simultaneous Multi-Modal Capture (2 regimes × 2 independent trials = 4 × 6-second captures, 100% passive silent!):**
     - **Channel 1 (Optical CMOS Rolling Shutter, `/dev/video0`):** Capture `~150` frames in-RAM (`640×480` YUYV/MJPEG via `cv2` or `ffmpeg` pipe to stdout), reduce each frame immediately in-RAM to 1D row-mean luminance vector $r_t \in \mathbb{R}^{480}$ and scalar frame-mean/variance, discard frame immediately. Extract both **inter-frame low-frequency PSD** (`0..15 Hz`) and **intra-frame rolling-shutter high-frequency PSD** (`60 Hz..5 kHz` — checking 120 Hz lighting flicker / PWM harmonics / shot-vs-read noise ratio!).
     - **Channel 2 (Passive DMIC Acoustic Array, `hw:1,6` or default ALSA/Pulse/PipeWire source, `48 kHz`):** Pipe `6 s` of 16-bit PCM directly into Python stdin (NEVER write WAV!), compute Welch PSD (`20 Hz..20 kHz`), harmonic comb peaks (60 Hz mains, fan blade-pass frequencies, coil whine), and STFT covariance matrix $C_{\text{aud}} \in \mathbb{R}^{128 \times 128}$ (immediately discarding raw audio!).
     - **Channel 3 (Interior Bulk Telemetry):** Simultaneously sample `hwmon` CPU temp + fan RPM + `NVML` GPU power/temp (`10 Hz`) as ground-truth hidden interior physical state.
     - **Two Controlled Regimes (strictly silent!):**
       - `Regime A (Quiet Baseline)`: system idle.
       - `Regime B (Deterministic Silent Thermal/Power Micro-Pulse)`: run a short lightweight `200 ms on / 200 ms off` (`2.5 Hz` square-wave) pure-numpy matrix-multiply burst on CPU (<=400 MiB RAM, NO GPU contention!) during the `6 s` capture to test whether the passive boundary shadows (DMIC acoustic fan/coil + optical ambient/screen flicker + `hwmon` telemetry) recover the exact hidden `2.5 Hz` interior modulation frequency vs **circular-time-shift & phase-randomized matched nulls (`100` surrogates, exact empirical p-value)**!
   - **Experiment 2 — Incommensurate Hardware Clock Beating (`Portal x/π` Honest Null Test):**
     - Measure exact observed peak frequencies in optical rolling-shutter vs acoustic DMIC vs `60/120 Hz` mains harmonics; compare standard quadratic/FFT + continued-fraction rational approximants vs $\pi$-denominator (`k/\pi`) projection on held-out Trial 2 from Trial 1. Report honestly (`N0` / `FALSIFIED` if $\pi$-base shows zero advantage over standard continued fractions — ZERO numerology!).
   - **Experiment 3 — Real-Sensor Cortical-Folding Quantization Stress Test (`S251 × S252`):**
     - Take the real physical non-Gaussian `128 × 128` acoustic STFT & rolling-shutter correlation matrices captured in-RAM and test **Van Essen Co-Activation Tension Permutation** (`G=16/32` group quantization + Block-Hadamard) vs unpermuted & random-permutation matched nulls (10 seeds) at matched `2.0 bpw`!
   - Handle gracefully if `/dev/video0` is dark/covered or DMIC is muted/unavailable (diagnose cleanly via `pactl`/`v4l2`, never fabricate data — log exact real hardware signal-to-noise!).
   - Save ONLY anonymized numeric JSON (`STAGE1_SENSOR_RESULTS.json`) and report (`STAGE1_TOMOGRAPHY_REPORT.md`).

3. **Verification & Hygiene:**
   - Run `exact_rolling_shutter_oracle.py` under `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Run `run_passive_av_tomography.py` under `-I -B` and verify `0` raw image/video/audio files exist anywhere in the track directory.
   - Write concise `<=14`-line receipt to `$HOME/Projects/expedition/scratch/EXT_S252_AV_TOMOGRAPHY_RECEIPT.md` with exact numbers, p-values, privacy-zero-media check, and honest `N0/N1` verdict.
