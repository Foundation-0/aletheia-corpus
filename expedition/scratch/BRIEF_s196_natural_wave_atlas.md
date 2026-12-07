# Worker Brief: `s196-natural-wave-atlas` — Track S196 (`EXP-Q92`, PI `SOP-12` Insight: Universal Natural Waveform Operator Atlas Across Ocean/Trenches/Whales/Implosions, Land/Air/Insects, & Earth/Deep-Borehole Seismics)

## Mission & Strict Resource Constraints (`K-06` Safe!)
- **CPU-ONLY MULTI-DOMAIN SCIENTIFIC WAVEFORM TOMOGRAPHY & OPERATOR-ROUTING PROBE.**
- **NEVER touch GPU, CUDA, PyTorch, Hugging Face LLM checkpoints, `epistemic_rag.sqlite`, or `track-s191*`/`s192*`/`s193*`/`s194*`/`s195*`** (`s194-siliqwen-v2-gpu` holds the GPU lock; `s195-biosonar-probe` owns `track-s195-biosonar-geometry/`!). Keep peak RAM `< 1.5 GiB` (`CUDA_VISIBLE_DEVICES=""`).
- **HARD `NO-CLAUDE` RULE:** NEVER invoke Claude anywhere.
- **Zero CAPTCHA bypass / Public-only:** Use ONLY public, unauthenticated, non-CAPTCHA-gated official archives & HF parquet datasets. If any single external URL is unavailable or gated (e.g., DVIDS Titan video requiring interactive download), log that honestly as `UNAVAILABLE_OR_GATED` — NEVER bypass a gate and NEVER fabricate/synthesize a replacement recording!
- **Zero `unix_home_path` leaks & `WEIGHTS=0`:** Store cached raw audio/seismogram downloads strictly under `$HOME/.cache/s196-natural-waves/` (NEVER put raw WAV/parquet/mseed binaries inside `expedition/`!).
- **Law 4 & Law 5 (`OWN_TERMS_FIRST` — Zero Language Smuggling, Zero Hoaxes):**
  - Strip ALL surface labels down to **coordinate-, unit-, and frequency-scale-invariant mathematical operators** across `10+` decades of frequency (`mHz` Earth seismic/borehole -> `Hz` ocean/whales -> `kHz` birds/insects/bats/implosion!).
  - Explicitly note and **EXCLUDE** the viral `"Kola Superdeep Borehole Sounds from Hell"` internet clip as a documented hoax (spliced from the 1972 film *Baron Blood*) — use **REAL** deep-borehole & crustal seismic recordings from the **EarthScope / IRIS FDSN open REST API** (`https://service.earthscope.org/fdsnws/dataselect/1/query` or `https://service.iris.edu/fdsnws/dataselect/1/query`, e.g. **`IU.ANMO.00.BHZ`** `100 m` deep granite borehole, **`PB`/`BP` deep borehole strain/seismic / SAFOD** station if available, **Kilauea / Yellowstone volcanic tremor**, and a major M7+ earthquake)!

## Real Multi-Domain Public Wave Portals to Ingest (`>= 6` Distinct Physical/Biological Kingdoms!)
Inspect & ingest real recordings (verify public/non-gated, log exact source URLs, SHA-256s, sample rates, and licenses!):
1. **Deep-Ocean Trenches & Unexplained Abyssal Sounds (Official NOAA PMEL Vents `.wav`s):**
   - Fetch real `.wav` files directly linked from NOAA PMEL (`https://www.pmel.noaa.gov/acoustics/sounds/pnsbu.html` **Bloop**, `upsweep.html` **Upsweep** [still unexplained since 1991!], `julia.html` **Julia**, `slowdown.html` **Slow Down**, plus `train.html`/`whistle.html` & `multimedia` **Mariana Trench / Challenger Deep** if direct `.wav` links are present! Also check official NOAA/USCG **Titan implosion** audio `DVIDS 951839` / USCG public media URL honestly without bypassing any gate). Note NOAA PMEL speed-up factors (`16x` / `20x`) explicitly so true physical frequencies are preserved!
2. **Whales (Mysticetes & Odontocetes):**
   - Real recordings from `DBD-research-group/beans_watkins` (or `ivangtorre/watkins-marine-mammal-full-cuts`): blue/fin/humpback/bowhead/sperm/orca whales vs dolphins.
3. **Ocean Waves, Wind, Thunder, Land Animals, Birds, Frogs, & Insects:**
   - Real public parquet clips from `ashraq/esc50` (`sea_waves`, `wind`, `rain`, `thunderstorm`, `crickets`, `insects`, `chirping_birds`, `frog`, `crow`, `dog`, `cat`, `cow`, `sheep`) AND check `DBD-research-group`'s public HF BEANS bioacoustics datasets (`beans_bats`, `beans_humbugdb` mosquitoes/insects, `beans_rfcx` frogs/birds) for **ultrasonic bats + insect wingbeat/stridulation + rainforest amphibians/birds**!
4. **Sounds of the Earth & Real Deep Boreholes (EarthScope / IRIS FDSN Open HTTP API):**
   - Fetch real raw time-series (`format=geocsv` or `format=ascii` or `miniseed` parsed cleanly in pure Python/scipy!) from `https://service.earthscope.org/fdsnws/dataselect/1/query` (or `service.iris.edu`):
     - **Deep Granite Borehole Ambient + Microseisms (`IU.ANMO.00.BHZ` / `HHZ`, `100 m` borehole)**
     - **Deep Crustal Fault Borehole (`BP` Parkfield HRSN / SAFOD borehole network, e.g. `BP.VCAB..BP1` or `BP.SMNB..DP1` — verify available stations via `fdsnws/station/1/query`!)**
     - **Volcanic Harmonic Tremor (`HV` Kilauea / `WY` Yellowstone / `AV` Alaska volcano broadband station)**
     - **Teleseismic Earthquake Surface-Wave Dispersion (`IU.ANMO` during a known M7+ quake, e.g., 2011 Tohoku or 2023 Turkey-Syria — classic real dispersive waveguide chirp!)**

## Preregistered Kill Gates (`$HOME/Projects/expedition/track-s196-natural-wave-atlas/PREREG_W22_S196_NATURAL_WAVES.json`)
Lock `PREREG_W22_S196_NATURAL_WAVES.json` BEFORE running experiments (strictly disjoint `cal` vs `held_out_eval` splits, logged deterministic RNG seeds):
1. **`KG-WAVE-1` (Universal 4-Regime Scale-Invariant Phase-Space Atlas vs Matched `IAAFT` Nulls):**
   - Compute 6 strictly dimensionless, frequency-scale-invariant features on EVERY real waveform across all `>= 6` physical/biological domains (`N >= 150` real clips total) AND `M = 10` matched **`IAAFT`** phase-randomized surrogates per clip:
     1. **Spectral Slope $\beta$** ($S(f) \propto f^{-\beta}$ turbulent cascade exponent)
     2. **Slepian `2WT` Concentration Ratio** (localized time-frequency compactness)
     3. **Harmonicity / Exact-Rational Comb Ratio** (energy concentrated in integer/rational overtone ladders — `SOP-16` **al-Fārābī** invariant!)
     4. **Dispersive Chirp Curvature** (max instantaneous frequency drift $|d\ln f/dt|$ / fractional-Fourier / chirplet concentration vs stationary STFT!)
     5. **Excess Kurtosis & Impulsive Sparsity** (Gini/Hoyer sparsity in time domain — shock/cavitation/click detector!)
     6. **Multifractal Cascade Width $\Delta^2 \tau$** (directly comparable on the exact same axis to `Track S188`'s neural weight clouds!)
   - Kill Gate: Real physical/biological wave families separate cleanly into the **4 mathematical regimes** (I Dispersive Waveguide, II Impulsive Shock/Click, III Nonlinear Harmonic/Stridulation, IV Turbulent Cascade) with held-out cross-domain macro-F1 / silhouette significantly beating matched `IAAFT` surrogates (`permutation p < 0.01`), AND pinpoint where unexplained NOAA **Upsweep** / **Bloop** / **Challenger Deep** / **Deep Borehole** waveforms sit inside the exact operator atlas!
2. **`KG-WAVE-2` (Universal Transform-Selection Law for `SiliQuant` / `HoloSphere` — Equal-Budget `4.0 bpw` `d=16, 64` Oracle):**
   - Benchmark 5 exact orthogonal finite-dimensional transforms (BOTH standalone AND composed with our `Track S193` `U-1` **`Zero-Perm ActGram-EF`**!) at equal `4.0 bpw` across EVERY natural wave family:
     - **(T0)** Identity (raw time-domain)
     - **(T1)** Global `Walsh-Hadamard` (`Had.16.3` / `H_64`)
     - **(T2)** Discrete Cosine (`DCT-II` — stationary harmonic/smooth optimal)
     - **(T3)** Exact Orthogonal Wavelet (`Haar` / `Kozyrev-Haar` `Track S192` — impulsive/multiscale optimal)
     - **(T4)** Localized `Slepian DPSS` / Chirp-Modulated Orthogonal Frame (dispersive/band-limited transient optimal)
   - Kill Gate: Prove on strictly held-out eval waveforms that a **2-feature coordinate-free Transform Router** (predicting the winning orthogonal basis strictly from dimensionless `(kurtosis, spectral_flatness / chirp_ratio)` calibrated ONLY on `cal` split!) beats the single best global fixed transform (`Had.16.3` or `DCT`) by **`>= +1.0 dB` mean SQNR across the multi-regime natural corpus** (and quantify how much `U-1 ActGram-EF` narrows or widens the gap across regimes!).
3. **`KG-WAVE-3` (Exact Pure-$\mathbb{Q}$ Verification + `SOP-16` Historical-Corpus Interposition):**
   - Pure `int`/`Fraction` (`0`-float) verification of orthogonal frame energy conservation (Parseval identity for `Haar`/`Kozyrev-Haar`/`Had.16.3`), exact rational harmonic ratios (`al-Fārābī` *Kitāb al-Mūsīqā al-Kabīr* `3/2`, `4/3`, `9/8`, `256/243` Pythagorean comma `531441/524288`), and dispersive waveguide phase/group velocity ratio inequality + R5 must-fail controls!

## Verification, Hygiene & Deliverables (`$HOME/Projects/expedition/track-s196-natural-wave-atlas/`)
- `PREREG_W22_S196_NATURAL_WAVES.json`, `s196_natural_wave_atlas.py`, `test_s196_cpu.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` (include an explicit **Source Provenance Table** listing every real recording source, sample rate, NOAA speed-up factor, license, and honest status of any gated source like Titan DVIDS).
- Zero bare `assert` on trust paths, `O_NOFOLLOW` + `fstat`, zero `AST_DUP_DEF`, zero `unix_home_path` leaks.
- Pass **`3x -I` parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_s196_cpu.py` AND `--check STAGE1_VERDICT.json`!
- Pass `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s196-natural-wave-atlas" --scripts --safety-scan --include-host-hygiene --strict-ancestors` (`0` leaks, `WEIGHTS=0`, `PYCACHE=0`).
- Append concise verdict row to `verification/AUDIT_LOG.md` and update `EXP-Q92` in `cartography/EXPERIMENTATION_QUEUE.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (verdict path + SHA-256, exact dataset/source counts, `KG-WAVE-1..3` results, where `Upsweep`/`Bloop`/boreholes/whales/insects/birds land in the 4-regime atlas, `Transform Router` dB gain vs `Had.16.3`/`DCT`, `3x -I` + `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
