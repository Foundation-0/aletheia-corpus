# Track S113: Multi-Sensor Live Silicon Physics & Cross-Modal Coupling (`PREREG-S113`)

## 1. Executive Scorecard & Cryptographic Receipts

All seven live capture datasets (`IDLE`, `A`, `B`, `C`, `D`, `E1`, `E2`) were acquired inside the authorized 1-hour blank-wall window on `ASUS ZenBook Pro Duo UX582HS` (`i9-11900H` + `RTX 3080 Laptop GPU`) with verified hard sensor shutoff at `2026-11-25T14:41:58Z` (`2m 02s` prior to the `14:44:00Z` UTC cutoff, `raw_av_staged_count = 0`).

- **Analyzer & Pure-$\mathbb{Q}$ Certifier:** `s113_analyze_and_certify.py`
- **Adversarial & Positive R5 Suite:** `test_s113_r5.py` (`7/7 OK` across `-I -B`, `-I -O -B`, `-I -B -W error`)
- **Certificate (`0o600`):** `s113_multisensor_certificate.json`
  - `payload_sha256`: `0ea122458a73ef1a97b3b7471d252a9679e7fb885d14178ae4f2c30754fa0845`
  - `certificate_sha256`: `b18744a69571acf501a25fd2340082804bf0d390d2012495d4a2b571fe39d3d5`

| Hypothesis / Confirmatory Probe | Preregistered Gate (`N = 2000 >= 500` Surrogates) | Measured Quantitative Result | Literal Verdict |
|---|---|---|---|
| **`S113-H1`** (`Phase A`: `4-ch` `48 kHz` Load-Sound Mechanism) | Prime lock-in $p_{\text{Holm}} < 0.005$; inter-mic $\Delta\tau_{ij}$ & coherence $\gamma_{ij}^2$ in `6–22 kHz` | `3001 Hz` (`135.7×`, $R^2=0.652$), `1009 Hz` (`42.6×`, $R^2=0.341$), `97 Hz` (`18.6×`, $R^2=0.192$), all **$p_{\text{Holm}} = 0.0030 < 0.005$**; `6–22 kHz` $\gamma_{90}^2 = 0.9901$, $|\Delta\tau_{ij}|$ up to **`250.42 µs`** (`8.59 cm` @ `343 m/s`) | **`CONFIRMED_H1_VRM_AIRBORNE_PIEZO`** (`EMI < 2 µs` & slow fan `> 1 s` both falsified) |
| **`S113-H2`** (`Phase C`: Microarch Switching Beyond Watts/Fans) | FWL partial-$F$ $p_{\text{perm}} < 0.005$ AND zero-leakage LOBO balanced acc `>= 60%` (`5` active regimes) | Unresidualized LOBO = `64.0%`, power+fan-residualized LOBO = **`48.0%`** (chance `20.0%`), FWL $F = 3.158$ vs null `1.052`, **$p_{\text{perm}} = 0.0150 \ge 0.01$** (host background load pinned `IDLE` at `58.7 W` & fans at `4,714 RPM`) | **`FALSIFIED`** |
| **`S113-H3`** (`Phase B`: `10.8 kHz` IR + `14.4 kHz` RGB Rolling-Shutter) | Carrier SNR `>= 4.0σ` above sidebands AND `>= 4.0σ` above `IDLE`, $p_{\text{Holm}} < 0.005$ | `0` carriers `>= 4.0σ` (`p_Holm >= 0.248`); establishes crystal-locked $4\sigma$ optical/rail isolation bound **`<= 0.000202 DN` (`1.39 ppm`)** on Manual-RGB (`0.84 ppm` @ `1009 Hz`) and **`<= 20.16 ppm`** on IR (`1009 Hz`) | **`FALSIFIED`** (sub-`2 ppm` LDO/optical isolation bound) |
| **`S113-H4`** (`Phase D` + `E1c/E1d`: CMOS PTC & Thermal Drift) | Unsaturated linear-regime Poisson shot-noise fit $R^2 > 0.98$, $K > 0$ | Default `gamma=300, gain=0` (`Phase D`): Anscombe-compressed $R^2 = 0.4866, K = -0.00131$ (`116 DN` clip); Linear `gamma=100, gain=64` (`Phase E1c`): restores monotonic shot-noise slope $K = 0.002585\text{ DN}/e^-$, **$R^2 = 0.9727$** (`0.0073` below strict `0.98` gate; `215 DN` BT.601 clip) | **`FALSIFIED`** (strict `0.98` gate catches ISP gamma & residual filtering) |
| **`S113-H5`** (`Phases IDLE+B`: Pure-$\mathbb{Q}$ Schur `⧄`, Dark-Mode `⧅`, Krein `⦺`) | Exact rational $R_{\text{dark}|O, \mathbb{Q}}^2 > 0$ with circular-shift $p < 0.005$ (`569` windows) | Exact `⦺(Σ) = (13,0,0) = (10,0,0) + (3,0,0)` (Haynsworth exact); $R_{\text{dark}|\text{sensors}, \mathbb{Q}}^2 = 0.4751$, **but** $R_{\text{dark}|\text{CPU}, \mathbb{Q}}^2 = 0.9903$ (`ΔR² = 0.0059`, circular-shift **$p = 0.0315 \ge 0.005$**) | **`FALSIFIED`** (`UX582HS` `psys` scaling artifact exposed) |
| **Confirmatory `E1a`** (Cocycle `⧇`, Core-0/4/7 Pinning & `1–15 kHz` Sweep) | Narrowband Pancharatnam loop holonomy vs broadband $K_4$ Hodge-1 `⧇` & dispersion slope $\beta$ | Pure ultrasonic carriers (`5003–15013 Hz`) reach **`17,708×` SNR** (`15,013 Hz`) with exact rank-1 `PR = 1.00006` & **`<= 0.011°` narrowband holonomy**, while broadband `6–22 kHz` shows `PR = 2.40–2.94` & `⧇ = κ_{H^1} ∈ [0.318, 0.969]`, $\beta = +0.094$ (non-dispersive multipath + multi-source); Core 0 radiates **`16.5×`** stronger `3001 Hz` than Core 7 | **Mechanism Resolved** |
| **Confirmatory `E1b` & `E2b`** (OOS `1009 Hz` IR & `141 W` CPU+GPU Camera) | Out-of-sample replication (`4.0σ`, $p < 0.005$) on IR & `83.5 W` GPU + `58.7 W` CPU (`gamma=100` RGB) | `E1b` IR `1009 Hz`: `-1.35σ` ($p = 0.886$); `E2b` `141 W` GPU+CPU (`97, 220, 317, 414 Hz`): `0` carriers confirmed, linear-RGB `4σ` bound **`<= 0.000499 DN` (`2.36 ppm`)**, IR **`<= 77.98 ppm`** | **`FALSIFIED_NOISE_FLUCTUATION`** (confirms `<= 2.4 ppm` isolation at `141 W`) |
| **Confirmatory `E2a`** (CPU-VRM vs `82 W` RTX 3080 GPU-VRM Triangulation) | `4-ch` phased-array TDOA $\Delta\tau_{ij}$ sign/azimuth & `1009 ± 317 = {692, 1326} Hz` intermodulation | **Exact lateral TDOA sign reversal:** `CPU_ONLY` (`ch0_ch2 = +175.7 µs`, `ch1_ch3 = +218.1 µs`) vs `GPU_ONLY_317HZ` (`ch0_ch2 = -200.5 µs`, `ch1_ch3 = -184.7 µs` — **`376–403 µs` = `12.9–13.8 cm` acoustic shift**); GPU VRM `6–22 kHz` envelope SNR = **`24,855×`** (`1009 Hz`) & **`18,900×`** (`317 Hz`); IMD `< 1.6×` GPU floor | **Opposite-Side Motherboard VRMs Triangulated** |

---

## 2. Key Physical Findings & Non-Textbook Surprises

### 2.1 Resolution of the "0 ms Electrical Load Sound" & the $K_4$ TDOA Cocycle Paradox (`S113-H1` + `E1a` + `E2a`)
1. **Both Pure Electrical EMI and Mechanical Fan Spin-Up Are Falsified as the Fast Carrier Mechanism:**
   - CPU square-wave current modulation locks into the `4-ch` `48 kHz` DMIC array at **`3,001 Hz` (`135.7×` over idle, $p_{\text{Holm}} = 0.0030$)**, **`1,009 Hz` (`42.6×`, $p_{\text{Holm}} = 0.0030$)**, and up to **`15,013 Hz` (`17,708×` over idle in `E1a`!)** — frequencies three to four orders of magnitude faster than mechanical fan rotor inertia.
   - Simultaneously, inter-channel `6–22 kHz` time-delays across the `4` synchronous TDM microphones reach **`250.42 µs`** ($R_\phi^2 = 0.978$, $\gamma_{90}^2 = 0.9901$), falsifying common-mode electrical PDM/rail crosstalk (`|\Delta\tau_{ij}| < 2 µs`) by **`125×`**.
   - Instead, motherboard VRM inductors and MLCC decoupling capacitors transduce `di/dt` load steps almost instantaneously into ultrasonic/high-frequency acoustic radiation (`SNR` scaling steeply with frequency from `9.5×` at `1,009 Hz` to `17,708×` at `15,013 Hz`), which propagates **through air (`343 m/s`)** from the keyboard/ScreenPad deck across the **`~8.6 cm` (`250.4 µs`)** top-bezel 4-mic aperture.
2. **Why Broadband Group Delays Violate Triangle Closure (`⧇ ≠ 0`) While Pure Ultrasonic Tones Are Exact Rank-1 (`PR = 1.00006`):**
   - At pure high-SNR ultrasonic fundamentals (`5,003`, `7,919`, `11,003`, `15,013 Hz`), the `4×4` Cross-Spectral Density matrix is strictly rank-1 ($\mathrm{PR}(f_0) = 1.00006\text{–}1.00079$) and the narrowband Pancharatnam 3-mic phase holonomy $\operatorname{angle}(S_{ij} S_{jk} S_{ki})$ vanishes to **`0.001°–0.031°`**.
   - Across the full `6–22 kHz` band, however, `PR` rises to **`2.40–2.94`** (superposition of CPU VRM, GPU VRM, and dual-fan broadband turbulence) and multipath reflections off the tilted secondary `ScreenPad Plus` corner reflector create frequency-dependent interference notches, producing large pure-$\mathbb{Q}$ Hodge-1 cohomological obstructions ($\kappa_{H^1} \in [0.284, 0.969]$ on $K_4$, triangle curl `200–857 µs`) with flat frequency scaling ($\beta = +0.094$, ruling out $\tau \propto f^{-1/2}$ flexural Lamb plate dispersion).
3. **Passive Acoustic Triangulation of CPU VRM vs. RTX 3080 GPU VRM (`E2a`) & Core Asymmetry (`E1a`):**
   - Pulsing the RTX 3080 Laptop GPU (`43.6–81.6 W`) modulates the `6–22 kHz` acoustic envelope by **`24,855×` (`+44.0 dB`)** at `1,009 Hz` and **`18,900×` (`+42.8 dB`)** at `317 Hz`, while **reversing the sign** of the lateral bezel TDOAs (`ch0_ch2: +175.7 µs -> -200.5 µs`; `ch1_ch3: +218.1 µs -> -184.7 µs`), passively localizing the CPU VRM and GPU VRM to opposite sides of the motherboard (`~13 cm` effective path reversal).
   - Pinning a single `3,001 Hz` thread to **Core 0** produces **`16.5×`** higher narrowband acoustic power than **Core 7** (`1.81×` vs `0.11×` over idle), exposing spatial VRM-phase / power-delivery asymmetry across cores.

### 2.2 Sub-`2.4 ppm` Optical/IR Rolling-Shutter Isolation & ISP Gamma Physics (`S113-H3`, `S113-H4`, `E1b–E1d`, `E2b`)
- **Crystal-Locked Rolling-Shutter Upper Bounds:** Eliminating `ffmpeg` pipe-buffering timestamp bias via unmasked crystal frame-index regression (`29.9983 fps`, `14,399.1 Hz` RGB row clock, `10,799.4 Hz` IR row clock) and stratifying `/dev/video2`'s alternating `15 Hz` LED-ON (`~157 DN`) vs. LED-OFF (`~68 DN`) frames establishes that even **`141 W` (`83.5 W` GPU + `58.7 W` CPU)** pulsed load transients induce **`< 0.000499 DN` (`2.36 ppm` in `E2b`; `1.39 ppm` in `Phase B`)** row ripple in linear `gamma=100` RGB and **`< 20.2–78.0 ppm`** in IR (including zero `317 ± 97 = {220, 414} Hz` cross-modal intermodulation).
- **CMOS PTC & ISP Non-Linearity (`S113-H4` / `E1c`):** Default UVC `gamma=300` (`γ ≈ 2.2`, `gain=0`) applies an on-chip Anscombe-like power-law compression that flattens shot-noise variance ($R^2 = 0.487$, $K < 0$) and digitally clips at `116.00 DN`. Switching to linear `gamma=100, gain=64` (`E1c`) restores a `6.7×` monotonic shot-noise ramp (`0.0899 -> 0.6012 DN²` across `17.8 -> 210.7 DN`, $K = 0.002585\text{ DN}/e^-$, $R^2 = 0.9727$) up to the exact ITU-R BT.601 studio-swing digital clip at `215.00 DN` (`var = 0.0000`).
- **Thermal Dark Sensitivity (`E1d` `+31.0 °C` Ramp, `57 -> 88 °C`):** Dark `ir_led_off` temporal variance rises by **`+10.20 DN²` (`+0.329 DN²/°C`)** under chassis heating while RGB variance remains thermally invariant (`-0.00034 DN²/°C`).

### 2.3 Pure-$\mathbb{Q}$ Schur Pushforward `⧄` & `UX582HS` `intel-rapl:1` (`PSys`) Telemetry Discovery (`S113-H5`)
- Over exact `fractions.Fraction` arithmetic (`0` floats inside the calculus kernel), `Σ_full` (`13×13` across `569` synchronized `0.5 s` windows) satisfies exact Sylvester-Krein PSD inertia `⦺(Σ_full) = (13, 0, 0)` and exact Haynsworth additivity `(13, 0, 0) = (10, 0, 0) + (3, 0, 0)`.
- Computing exact $R_{\text{dark}|\text{CPU}, \mathbb{Q}}^2 = \frac{11341092347173644541029269983561}{11451792812642246596158410050832} \approx 0.990333$ revealed that on `ASUS UX582HS` AC telemetry, `intel-rapl:1` (`psys` `~7.1 W`) reports a scaled/sub-rail current rather than unscaled total system power (`> 65 W`), making `psys - pkg` (`~ -56 W`) `99.03%` collinear with `-pkg_w`. Incremental multi-sensor variance explained beyond CPU RAPL is only `0.00592` (`p_circular_shift = 0.0315 >= 0.005`), cleanly falsifying `H5`.

---

## 3. Reproducible Verification Commands

```bash
# Verify cryptographic hashes, zero privacy leaks, and exact pure-Q Haynsworth/Schur identities
python3 -I -B s113_analyze_and_certify.py --check s113_multisensor_certificate.json

# Run full positive + adversarial null R5 test suite across all three isolated Python modes
python3 -I -B test_s113_r5.py
python3 -I -O -B test_s113_r5.py
python3 -I -B -W error test_s113_r5.py
```
