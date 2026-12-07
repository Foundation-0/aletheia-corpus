# PREREG-W20 — 90-Minute Authorized Open-Room Multi-Modal Sensor Window × Global Historical Exact-Operator Interposition (`Track S151` / `EXP-Q38a..c`)

**Date Locked:** `2026-11-26T10:32Z` (`04:32 CST`)
**Authorization & Hard Cutoff Window:** Explicit PI authorization (`2026-11-26T04:30:07-06:00`) for **90 minutes (`04:30:07` $\to$ `06:00:07 CST` / `10:30:07` $\to$ `12:00:07 UTC`)**, covering all host sensors including audiovisual (camera pointed at open space in the room).
- **Mandatory Hard Shutoff (`HARD_STOP_EPOCH`):** Collector script hard-stops at **`<= 75` minutes (`<= 05:47:00 CST` / `11:47:00 UTC`)**, backed by an independent coordinator watchdog timer (`DurationSeconds: 4500`) verifying **ZERO open `/dev/video*` or `/dev/snd/*` descriptors** well before `06:00:07 CST`. After `06:00:07 CST`, zero audiovisual sensor access resumes.
- **Strict Privacy-by-Design & Zero Raw Media Storage:**
  - **100% passive capture** (zero speaker output / zero sound emitted).
  - **ZERO raw video frames, ZERO images, ZERO raw audio waveforms, ZERO SSIDs, ZERO MAC/BSSIDs** are written to disk or any repository! All audiovisual streams are reduced **in memory on the fly** to anonymized mathematical invariants (`16×12` / `32×24` spatial mean/variance/gradient blocks, `4×4` Hermitian cross-spectral density matrices, spectral peak frequencies, autocorrelation envelopes) written ONLY to chmod-`0700` local `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-sensor-window-20261126/`.
  - **Owner Laptop Energy Policy (`2026-11-26`):** Zero uncontrolled laptop `mJ/tok` or `W` claims anywhere in receipts, reports, or public artifacts (thermal `°C` and fan RPM tachometers used solely as physical dynamical/acoustic ground-truth state variables).

---

## 1. Verified Live Physical Sensor Suite (`ahraz`, `UX582HS`)

| Modality | Verified Hardware Endpoint | Anonymized On-The-Fly Mathematical Representation |
|---|---|---|
| **M1 — Visible RGB Optical Field** | `/dev/video0` (`640×480 @ 30 fps`, low-light / pre-dawn room) | In-memory downsampled `16×12` RGB block means + temporal variance + `30 fps` temporal flicker spectrum (`0–15 Hz`, aliasing `120 Hz` mains) — zero raw frames saved |
| **M2 — Near-IR Optical Field** | `/dev/video2` (`640×360 GREY @ 15–30 fps`, active dark-room structure `mean~18.7, std~14.2`) | In-memory downsampled `16×12` IR luminance field + spatial gradients + boundary-vs-interior block covariance — zero raw frames saved |
| **M3 — 4-Channel 48 kHz Acoustic Array** | `alsa_input...HiFi__Mic1__source` (`4ch 48 kHz` via `pw-record` / `parecord` / `arecord -D hw:1,6`) | In-memory `4×4` Hermitian cross-spectral density $S(f)$ across canonical bands, top-32 high-res PSD peak frequencies ($\Delta f \le 0.5\text{ Hz}$), band-envelope autocorrelation decay — zero raw `.wav` saved |
| **M4 — Mechanical Tachometers & Thermal State** | `/sys/class/hwmon/hwmon8/fan{1,2}_input` (`~3400 / ~3300 RPM`), `coretemp`, `acpitz`, `nvme`, `iwlwifi_1` | Exact integer RPMs ($f_1, f_2$ shaft frequencies + exact difference beat $|f_1-f_2|$) & millidegree `°C` time series |
| **M5 — Mechanical Hinge / RF / Clock Micro-State** | `iio:device0` (`hinge` `in_angl{0,1,2}_raw`), anonymized `wlo1` RF signal dBm (`iw dev wlo1 link`, stripping SSID/MAC), `CLOCK_MONOTONIC` vs `CLOCK_REALTIME` drift | Anonymized scalar physical streams for cross-modal observer tomography ($\mathcal{G}_{\mathrm{obs}}$) |

---

## 2. Preregistered Falsifiable Historical-Operator Interposition Hypotheses (`EXP-Q38a..c`)

Every empirical claim below is tested against **matched adversarial nulls** (phase-randomized IAAFT, circular time-shift, spatially-shuffled block permutation, and twin-channel decoys) with **Holm–Bonferroni correction** (`p_Holm < 0.01`). Negative or null results are reported verbatim per **Law 4** (`CS-03` zero language smuggling!).

### `EXP-Q38a` — Optical Dual-Band Field (Visible M1 + Near-IR M2) $\times$ Al-Bīrūnī *Istīʿāb* Stereographic/Cayley & Petra/Amazonian Schur Pushforward (`⧄`)
- **`H20-A1` (Al-Bīrūnī *Istīʿāb* / `Track S140` Engine A & `Track S138` $\kappa_{\mathrm{sub}}$ Cancellation):** On live dual-band low-light open-room optical streams across temporal brightness/exposure drift (`04:34 -> 05:45 AM`), compare raw Euclidean pixel-block differencing (susceptible to $\kappa_{\mathrm{sub}} = x/(1-x)$ cancellation) against **Al-Bīrūnī stereographic / rational Cayley $S^2 \to S^3$ normalized spatial orientation invariants**.
  - *Kill Gate:* Cayley/stereographic spatial invariance across temporal exposure drift must beat raw Euclidean differencing on held-out temporal stability ratio by `>= 2.0×` (`p_Holm < 0.01` vs. spatially-shuffled block null) while remaining sensitive to genuine spatial structure (separating real room IR vs. Visible dark-noise at `AUROC >= 0.90`).
- **`H20-A2` (Petra/Amazonian Schur-Complement `⧄` Spatial-Field Reduction — `AUDIT-004/019`):** Partition the `16×12` Near-IR spatial lattice into exterior boundary $B$ vs. interior $I$ super-blocks and compute the exact rational Schur pushforward $L \mathbin{⧄} B$ of the empirical spatial precision/Laplacian matrix.
  - *Kill Gate:* Boundary-conditioned Schur prediction of interior temporal fluctuations must beat spatially-shuffled and circular-time-shift nulls (`p_Holm < 0.01`); if the static room shows zero interior temporal signal above sensor shot noise, honestly grade `H20-A2 = NULL_STATIC_ROOM`!

### `EXP-Q38b` — 4-Channel Acoustic Array (M3) + Dual Fans (M4) $\times$ Al-Fārābī `53-TET`, Zu Chongzhi CF, Qin/Maya Multi-Clock CRT, & *Dougong* Damping
- **`H20-B1` (Physical Ground-Truth Anchor — Qin Jiushao / Maya Multi-Clock Beat Synchronization):** Using live `fan1_input` ($f_1$) and `fan2_input` ($f_2$) RPM tachometers as an external physical clock ground truth, test whether the 4-channel passive microphone spectrum exhibits statistically significant harmonic locking at blade-pass multiples $k f_1, k f_2$ AND/OR inter-fan beat modulation $|f_1 - f_2|$ (exact rational modular synchronization!) compared to time-shifted tachometer-shuffled nulls (`B = 1,000`, `p_Holm < 0.01`).
- **`H20-B2` (Al-Fārābī `53-TET` vs. `12-TET` & Zu Chongzhi Small-Height Continued-Fraction Harmonicity — `Track S138` & `S144`):** Extract the top-$K$ persistent stationary room spectral peaks ($f_i > 20\text{ Hz}$, excluding trivial exact integer mains multiples `60, 120, 180 Hz` as a separate controlled stratum!) and test via **zero-log integer power inequalities (`cmpPower`)** whether pairwise ratios $f_i / f_j$ exhibit lower Al-Fārābī `53-TET` / low-height CF residual than `12-TET` AND strictly beat matched jittered/phase-randomized spectral nulls (`p_Holm < 0.01`, honest `FALSIFIED` if ambient floor is inharmonic broadband noise!).
- **`H20-B3` (Hermitian $4\times 4$ Cross-Spectral Matrix $\times$ `cave-expedition` `AUDIT-002` / `AUDIT-014` Projected Inertia & *Dougong* Envelope Damping):** Compute exact rationalized $4\times 4$ Hermitian cross-spectral coherence matrices $S(f)$ across the 4-element microphone array, verifying positive-semidefinite projected-inertia rank bounds ($R_{\mathrm{opt}}$, $R_{H4}$) distinguishing directional room modes (low effective rank $\approx 1$–$2$) from isotropic diffuse ambient noise (rank $\approx 4$), and fit passive transient autocorrelation decay envelopes against *Dougong* Coulomb friction vs. exponential viscous damping!

### `EXP-Q38c` — Cross-Modal Gauge Geometry ($\mathcal{G}_{\mathrm{obs}}$) + Live `aletheion` Historical Encodings (M1–M5 $\times$ `continuum` & `aletheion`)
- **`H20-C1` (`continuum.md` §I.4 Cross-Modal Gluing Obstruction $\check{H}^1$ & Ibn al-Nafīs Schur `⧄` Coupling):** Compute synchronized cross-modal correlation & partial-correlation Schur complements (`⧄`) across all 5 modalities (`Visible`, `Near-IR`, `4ch Acoustic`, `Fan/Thermal`, `RF/Hinge/Clock`), testing which physical cross-modal couplings (e.g., `Thermal -> Fan RPM -> 4ch Acoustic` or `Mains/Dawn -> Optical+Acoustic`) survive observer-quotient lag scanning vs. `B = 1,000` circular-time-shift nulls (`p_Holm < 0.01`) while measuring exact non-gluing residual $\check{H}^1$ on uncoupled pairs!
- **`H20-C2` (Live `Track S148` Historical Exoskeleton Validation — Inca Khipu Tree-Checksums + Pāṇini `C1P` + Al-Jazarī/*Dougong* Hysteresis Governor on Real 70-Minute Stream):** Replay the live collected 70-minute thermal/fan/optical/acoustic stream through our pure-stdlib `Track S148` exact modules (`hysteresis_thermal_governor.py`, `khipu_tree_checksum`, `panini_c1p_registry`), verifying: (i) `0` single-sample tampering escapes Khipu tree-checksums, (ii) exact chatter-switch reduction (`>= 5×` vs. bang-bang on real `UX582HS` thermal fluctuations!), and (iii) exact Pāṇini `C1P` compression vs. naive bitset tagging on real multi-modal regime states!

---

## 3. Execution Schedule (Strictly Inside `04:30` $\to$ `06:00 CST`)

1. **`04:33 – 04:38 CST` (Phase A — 3-Minute Live Pilot & Schema Lock):** Verify all 5 modalities stream cleanly with zero raw media written, confirm `pw-record`/`arecord` 4ch mic RMS > 0, confirm `0` leaks, write pilot diagnostic.
2. **`04:38 – 05:43 CST` (Phase B — 65-Minute Continuous Synchronized Acquisition):** Stream synchronized 1 Hz multi-modal invariant frames (`~3,900` frames across all 5 modalities, plus periodic 4-second high-resolution `48 kHz` 4ch acoustic spectral snapshots every 30s and `30 fps` 2-second optical flicker bursts every 60s) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-sensor-window-20261126/`. Hard-coded wall-clock cutoff at **`05:45:00 CST` (`11:45:00 UTC`)**!
3. **`05:45 CST` (Hard Sensor Shutoff & Watchdog Audit):** Verify `0` open `/dev/video*` / `/dev/snd/*` file descriptors (`lsof`/`fuser` clean).
4. **`05:45 – 06:05 CST` (Phase C — Offline Pure-$\mathbb{Q}$ / Null-Controlled Analysis & Verification):** Run full `H20-A1..C2` statistical & exact-operator tomography (`100%` `aletheia mutate`, `3`-mode `-I`, `0` raw media / `0` SSID / `0` `/home/` leaks) and feed verified anonymized invariants into `EPISTEMIC_WEB_INDEX` + **7-Seat Trans-Historical Operator Socratic Seminar**!
