# Worker Brief: `s195-biosonar-probe` — Track S195 (`EXP-Q91`, PI `SOP-12` Insight: Mathematical Invariants of Natural Biosonar & Bioacoustic Communications -> Non-Stationary Time-Frequency Coding & Adaptive ICI Compute Allocation)

## Mission & Strict Resource Constraints (`K-06` Safe!)
- **CPU-ONLY STAGE-1 SCIENTIFIC TOMOGRAPHY & EXACT-OPERATOR PROBE.**
- **NEVER touch GPU, CUDA, PyTorch, Hugging Face LLM checkpoints, `epistemic_rag.sqlite`, or `track-s191*`/`s192*`/`s193*`/`s194*`** (`s194-siliqwen-v2-gpu` holds the GPU lock!). Keep peak RAM `< 1.5 GiB` (`CUDA_VISIBLE_DEVICES=""`).
- **HARD `NO-CLAUDE` RULE:** NEVER invoke Claude anywhere.
- **Zero `unix_home_path` leaks & `WEIGHTS=0`:** Use `$HOME` / relative paths; store any cached audio parquet strictly under `$HOME/.cache/s195-bioacoustics/` (NEVER copy raw audio binaries into `expedition/`!).
- **Law 5 (`OWN_TERMS_FIRST` — Zero Language Smuggling, Zero Numerology):** Strip ALL biological labels ("dolphin", "sonar", "whistle", "click", "melon") into coordinate-, unit-, and radix-free mathematical invariants, and test EVERY claimed pattern against **matched adversarial nulls** (IAAFT phase-randomized surrogates preserving exact amplitude distribution + power spectrum, stationary Gaussian AR surrogates, white/pink noise, and uniform-rate controls)!

## Real Public Data Portal (Mandatory Empirical Ground Truth)
1. Download/stream real public marine mammal recordings (verify `private=false`, inspect license/citation honestly!) from Hugging Face **`DBD-research-group/beans_watkins`** (`1,017 train / 339 valid / 339 test`, Watkins Marine Mammal Sound Database — odontocete clicks/whistles including Bottlenose Dolphin, Atlantic Spotted Dolphin, Spinner Dolphin, Risso's Dolphin, Sperm Whale vs mysticete/pinniped species!) — and optionally cross-check `ivangtorre/watkins-marine-mammal-full-cuts` metadata (using `pyarrow`/`datasets` or direct HTTP/HF parquet download via `$HOME/.hf-cli/venv/bin/python` or `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""`, NEVER loading PyTorch!).
2. Keep strictly disjoint `cal` vs `held_out_eval` clip splits (never tune thresholds or basis parameters on eval clips!), logged deterministic RNG seeds, and real sampling rates from the WAV headers!

## Preregistered Kill Gates (`$HOME/Projects/expedition/track-s195-biosonar-geometry/PREREG_W22_S195_BIOSONAR.json`)
Lock `PREREG_W22_S195_BIOSONAR.json` BEFORE running experiments:
1. **`KG-SONAR-1` (Non-Stationary Time-Frequency Invariant Tomography — Real Cetacean Biosonar vs Matched `IAAFT` Nulls):**
   - Measure 5 dimensionless, scale-/unit-free invariants across real odontocete click/burst/whistle clips (`N >= 100` clips across multiple dolphin/toothed-whale species) vs `M = 20` matched **`IAAFT`** surrogates per clip (same exact PSD & amplitude histogram, destroyed phase coherence!):
     a. **Slepian / DPSS Concentration Ratio** (energy captured in top $k$ prolate spheroidal modes inside localized time-bandwidth window $2WT$ vs global Fourier/Walsh-Hadamard spread).
     b. **Affine Hyperbolic-Chirp (`HFM`) vs Stationary Linear-Fourier Concentration** (ratio of peak energy in logarithmic-frequency / constant-$Q$ wavelet basis vs uniform-grid STFT/WHT).
     c. **Inter-Event Interval (`ICI`) Burstiness & Adaptive Compression Index** ($B = (\sigma - \mu)/(\sigma + \mu)$ and lag-1 monotonic compression slope during terminal buzzes vs Poisson / shuffled inter-event intervals).
     d. **Multifractal Cascade Width $\Delta^2 \tau$** (exact same metric from `Track S188` to test structural isomorphism vs obstruction with neural weight clouds — zero handwaving!).
     e. **Cross-Timescale Modulation Coupling** (phase-amplitude coupling between broadband transient clicks and narrowband harmonic contours vs `IAAFT` nulls).
   - Kill Gate: At least `3/5` dimensionless invariants beat matched `IAAFT` surrogates at `permutation p < 0.01` on strictly held-out eval clips (honestly reporting exact effect sizes & any falsified invariants!).
2. **`KG-SONAR-2` (Exact-Operator Compression & Coding Transfer — Slepian/Wavelet-Chirp Orthogonal Frame vs Global `Walsh-Hadamard` `Had.16.3` at Equal Bit-Budget `4.0 bpw`):**
   - Construct exact orthogonal finite-dimensional operators ($d = 16$ and $d = 64$, matching our `siliquant` / `HoloSphere` slab sizes!):
     - **Op A:** Raw / identity block quantization (`4.0 bpw`)
     - **Op B:** Global `Walsh-Hadamard` (`H_16` / `Sloane Had.16.3` — uniform global energy spreading)
     - **Op C (`Biosonar-Inspired Slepian/Wavelet`):** Exact orthogonal **Haar / Daubechies-4 / Kozyrev-Haar (`Track S192`)** AND **Discrete Prolate Spheroidal (`DPSS` / Slepian)** multi-resolution orthogonal transform (preserving localized time-frequency packets!) — PLUS test composing with **`Zero-Perm ActGram-EF`** (`U-1` from `Track S193`)!
   - Test ALL 3 operators at strictly equal `4.0 bpw` on BOTH:
     1. **Real held-out dolphin/odontocete acoustic waveforms** (time-series slabs of length `16` and `64`), AND
     2. **Synthetic & real-spectrum non-stationary KV-cache / attention-trajectory benchmarks** (attention-sink impulse + local sliding-window burst + long-range harmonic echo — strictly tagged as `sampled` benchmark; if real saved KV-cache/activation stats exist in `expedition/` without loading GPU/PyTorch, include them too!).
   - Kill Gate: Identify the EXACT crossover boundary (stationary/isotropic regime where global `Had.16.3` wins vs localized non-stationary time-frequency regime where `Slepian/Wavelet` beats `Had.16.3` by `>= +1.5 dB` SQNR at equal `4.0 bpw`!) — giving a **provable, falsifiable crossover theorem/condition** (zero over-claiming!).
3. **`KG-SONAR-3` (Closed-Loop `ICI` Echo-Lock Adaptive Compute Allocation vs Static & Fixed-Threshold Halting):**
   - Formulate dolphin closed-loop echo-lock (`ICI(t) = 2 R(t)/c + τ_lag`, allocating burst precision strictly proportional to innovation/residual-entropy contraction) as a pure mathematical **adaptive-depth / step-allocation scheduler** (applicable to `sililoop` / `HoloSphere` recurrent refinement!).
   - Test on a controlled multi-regime sequence benchmark (stationary easy spans vs sharp transient reasoning/change-point spikes) comparing: (i) Uniform budget, (ii) Single-threshold early exit, and (iii) **Echo-Lock Innovation-Driven Burst Scheduler** (matching exact average compute budget!). Report honestly whether Echo-Lock beats single-threshold early exit on MSE/accuracy-per-FLOP or hits a structural obstruction!
4. **`KG-SONAR-4` (`SOP-16` Historical-Corpus Interposition & Pure-$\mathbb{Q}$ Exact Witness):**
   - Exact rational harmonic-interval (`al-Fārābī` *Kitāb al-Mūsīqā al-Kabīr* exact $\mathbb{Q}$ ratios + `Kozyrev-Haar` $p$-adic dyadic wavelet orthogonality in pure `int`/`Fraction`!) and graded-index focusing obstruction/transfer check (`Ibn al-Haytham` *Kitāb al-Manāẓir* vs acoustic melon gradient-index lens). Include a pure-$\mathbb{Q}$ (`Fraction`/`int`, zero floats) verification of exact Haar / `Kozyrev-Haar` / `Had.16.3` orthogonality & energy-concentration duality + R5 must-fail controls!

## Verification, Hygiene & Deliverables (`$HOME/Projects/expedition/track-s195-biosonar-geometry/`)
- `PREREG_W22_S195_BIOSONAR.json`, `s195_biosonar_probe.py`, `test_s195_cpu.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`.
- Zero bare `assert` on trust paths, `O_NOFOLLOW` + `fstat` on file reads, zero `AST_DUP_DEF`, zero `unix_home_path` leaks.
- Pass **`3x -I` parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_s195_cpu.py` AND `--check STAGE1_VERDICT.json`!
- Pass `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s195-biosonar-geometry" --scripts --safety-scan --include-host-hygiene --strict-ancestors` (`0` leaks, `WEIGHTS=0`, `PYCACHE=0`).
- Append concise verdict row to `verification/AUDIT_LOG.md` and update `EXP-Q91` in `cartography/EXPERIMENTATION_QUEUE.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens (`rg -n`, `<= 120L` slices).
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (verdict path + SHA-256, `KG-SONAR-1..4` exact numbers & crossovers, real Watkins dataset stats/license, `3x -I` + `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
