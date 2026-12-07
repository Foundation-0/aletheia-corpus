# Portals 364–366 Synthesis: `/02-12/` Excavation, Verbatim RH Proof CoT, `anthropics/formal-math` (`isp-hilbert-spaces`), & `arXiv:2611.33353v1` (Nimbus)

- **Worker:** `@portal-math-rh-0212` | **Execution Regime:** `CPU_ONLY` (`0` GPU launches, `0` GitHub writes/pushes, `0` edits to `frontier_portals.md` / `AUDIT_LOG.md`)
- **Date (UTC):** `2026-12-02`
- **Governing Discipline:** `AGENTS.md` Laws 1–5; SOPs 9, 10, 12, 16, 17, 18, 19, 20, 22; `Law 5` (Own-Terms-First, Zero Smuggling); `Law 4` (Honest Novelty & Scope Accounting — all proposed targets default `N0` until independent full-text prior-art verification).
- **Extracted Scratch Artifacts:** `$HOME/Projects/expedition/scratch/02_12_extracted/` (`Mritunjay_princeton_0181D_15427.txt`, `mritunjay_analysis.json`, `neurostimenv_zip_summary.json`, `neurostimenv_zip_listing.txt`, `neurostimenv_metadata_details.json`, `arxiv_2611_33353v1.html`, `arxiv_2611_33353v1_clean.txt`, `arxiv_2611_33353v1_summary.json`, `isp_hilbert_spaces/`, `isp_lean_audit.json`, `interpose_{rh_cot,isp,nimbus,0212_bio}.json`).

---

## Executive Cross-Link Verdict (Zero Smuggling, `Law 4` / `Law 5`)

Four independent artifact clusters were excavated and cross-checked with strict provenance boundaries:

1. **Local `/02-12/` Directory (`2` files, `5.23 GB` total):** Contains **zero** Riemann Hypothesis PDFs or Lean files. Both files are neuroengineering / computational-neuroscience artifacts:
   - `Mritunjay_princeton_0181D_15427.pdf` (`99.2 MB`, `176 pp.`): Kumar Mritunjay's May 2025 Princeton ECE PhD dissertation on **3D-MIND** (origami-folded 4-layer SU-8 flexible 3D micro-instrumented biological neural network reservoir + DETA/PTMS patterned MEA + Hodgkin–Huxley SPICE cable model).
   - `neurostimenv-casestudy-data.zip` (`5.13 GB`, `572` entries, `8.97 GB` uncompressed): Companion simulation dataset for `chirathyh/neurostimenv` (cross-linked to sibling `@portal-tech-hilbnet`), containing SimNIBS `ernie` tACS/tDCS tetrahedral FEM meshes, `hl23net` NEURON/LFPy healthy-vs-MDD EEG traces, bandit trajectories, and pre-calculated PSD arrays.
2. **Verbatim RH Proof Candid X CoT (Live Portal, `Law 1`):** Preserved verbatim below. Has **zero overlap** with `/02-12/` and is **completely independent** of `arXiv:2611.33353v1`. Cross-checking the expedition archive (`portal_riemann_rev/DOSSIER_RIEMANN_REV.md`, `lsernau/grh-lean @ 72fead10`, `Deicyde/riemann-hypothesis @ 40e56bab`) reveals direct structural correspondence with the Nov 2026 automorphic theta-lift GRH/RH proof architecture (`ThetaTransfer`, `rallis_inner_product_euler`, `period_eq_zero`, `dsCoeff_eq_holMinors`, `lift-volume-height`), while distinct from `anthropics/formal-math/zeta23` (Alpöge–Furman >2/3 critical-line proportion via mollifiers).
3. **`anthropics/formal-math/isp-hilbert-spaces` (`SOP-9`/`10`/`18`):** Public (`Apache-2.0`), merged today (`2026-12-02T18:16:58Z`, PR `#72`, commit `9d13dac5ba` by Claude, discovered 14 Nov 2026). Provides a compact (`166`-line LaTeX paper + `16` Lean files / `3,753` lines) machine-checked **counterexample to the Invariant Subspace Problem on separable complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$** in Lean `v4.34.1` + Mathlib `v4.34.1` (`d13f23b7`), `0` `sorry` outside `Challenge.lean`, axioms strictly `{propext, Classical.choice, Quot.sound}`, verified by `leanprover/comparator` + `nanoda` + external checkers `con-leche` and Rust `con-ron`.
4. **`arXiv:2611.33353v1` (*The Marauder's Map: Bézier Manifolds Reveal Hidden Surfaces for Model Merging and Ensembling*, 24 Nov 2026):** By Abhiram Iyer, Mark T. Harnett (MIT), and Sarthak Chandra (ICTS-TIFR); introduces **Nimbus** (code: `github.com/abhi-iyer/nimbus`). Completely independent of RH. Stage-A domain stripping exposes an exact algebraic collapse in Eq. (3)–(4): sharing $\tilde{P}_r$ over $\alpha \in \{0,1\}^N$ collapses the $\binom{N}{r}$ face sum identically to the **$r$-th elementary symmetric polynomial** $r^r e_r(w)\tilde{P}_r$, i.e. a rank-$\le 3$ symmetric-polynomial perturbation of the affine specialist hull computable in $O(N)$ via Vieta/Newton identities.

---

## 1. Complete Excavation of Local Directory `$HOME/Documents/aletheia/02-12/`

### 1.1 Exhaustive File Inventory

| Filename | Size (bytes) | Type | SHA-256 | Core Identity |
|---|---:|---|---|---|
| `Mritunjay_princeton_0181D_15427.pdf` | `99,208,140` | PDF 1.5 (`176` pp., LaTeX/pdfTeX-1.40.26, `2025-05-08`) | `2d13ad724f8ae9dcf04a298288bb8f1f7ad9a6fbe5837fd9647a32ce237f1664` | Princeton ECE PhD Dissertation (Kumar Mritunjay, May 2025): *3D-MIND* bioelectronic neural reservoir + patterned MEA + Hodgkin–Huxley SPICE model |
| `neurostimenv-casestudy-data.zip` | `5,134,784,517` | ZIP (`572` entries: `549` files, `23` dirs; `8,967,337,054` B uncompressed) | `e2d9b859955b1281358e4604353a692b2c017fbda85657c344d3161b6abc1f8` | `NeuroStimEnv` case-study data (`hl23net` healthy/MDD EEG, SimNIBS `ernie` tACS/tDCS FEM meshes, bandit runs, PSD arrays) |

### 1.2 Detailed Extraction: `Mritunjay_princeton_0181D_15427.pdf`

- **Title:** *Two and Three-Dimensional Micro-Instrumented Neural Network Devices (3D-MIND) for Brain-Inspired Computing*
- **Author & Metadata:** Kumar Mritunjay; Adviser: Prof. James C. Sturm (with mentoring/committee acknowledgments to Tian-Ming Fu, Timothy Buschman, Kaushik Sengupta, Jean E. Schwarzbauer, Lynn Enquist, Shree Tenneti); Department of Electrical and Computer Engineering, Princeton University, May 2025. Extracted full text: `3,585` lines (`214,741` bytes) saved to `scratch/02_12_extracted/Mritunjay_princeton_0181D_15427.txt`.
- **Chapter Structure:**
  - **Ch. 1 (`p. 29`):** Introduction (electrophysiology, neuron patterning, brain-inspired computing, 3D neural cultures).
  - **Ch. 2 (`p. 39`):** Background (neurons, action potentials, photolithography & metal deposition micro/nanofabrication).
  - **Ch. 3 (`p. 49`, adapted from a *Nature Electronics* submission):** *Three-Dimensional Micro-Instrumented Neural Network Device (3D-MIND) for Brain-Inspired Computing*:
    - **Fabrication & Geometry (§3.2, §3.6.1–3.6.2):** `2-μm` SU-8 insulating polymer mesh on fused silica with `100-nm` sacrificial Ni release layer; `30-μm`-diameter gold sensors/stimulators, `10-μm` wires, `2.2 × 2.2 mm` I/O pads, `20-μm` SU-8 spacers; origami-folded into **4 stacked layers** (`5 × 6.5 mm` per layer, `40-μm` vertical inter-layer gap, `~100-μm` total vertical stack; `8 × 6 × 0.15 mm` neural volume in `5 mg/mL` Matrigel with E17 Sprague–Dawley rat hippocampal suspension at `750,000 cells/mL`). Neurites preferentially grew along SU-8 scaffold lines (`75.42% ± 3.17%` on a `50%` SU-8 surface area) without reducing native neuronal density.
    - **Chronic Recording & Pharmacology (§3.3, §3.6.3, §3.6.6):** Recorded at `20 kHz` on MEA2100-Mini-System with 2nd-order Butterworth bandpass (`200–3500 Hz`), spike threshold `4 × median`, impedance sweep `1 Hz – 100 kHz` (`100 mV` p-p lock-in at `1 kHz`), biphasic `100 μA` (`20 μs – 1 ms`) and `1 V` (`1 ms`) stimulation characterization. Stable single-unit extracellular action potentials recorded up to **`191 DIV`** (~6 months) with maturation of 3D burst statistics. **Bicuculline** ($\mathrm{GABA}_A$ antagonist) raised firing rate **`+712%`** (reverting 24 h post-wash); **TTX** ($\mathrm{Na}^+$ blocker) eliminated all spikes reversibly (full recovery post-wash at 48 h).
    - **3D Effective Connectivity & Plasticity (§3.4–3.5, §3.6.7):** Sensors indexed `(x, y, z)` (`x ∈ {1..4}` layer). Pairwise spike-train cross-correlograms fit in MATLAB to a **2nd-order Gaussian** (Eq. 3.1) and scalar connection weight $R$ (Eq. 3.2):
      $$f(x) = a_1 \exp\!\left(-\frac{(x-b_1)^2}{2c_1^2}\right) + a_2 \exp\!\left(-\frac{(x-b_2)^2}{2c_2^2}\right), \qquad R = \frac{a_1 + a_2}{c_1 + c_2}.$$
      Demonstrated directional cross-layer flows (e.g., sensor `133 -> 424`, $R = 0.57$), multi-day plasticity under `1-ms, 0.2 Hz` stimulation of sensor `231` (reversible post-withdrawal), and a 3-node triad (`421, 114, 322`) transitioning from an initial **feedback loop** to a **directional feedforward chain** with reversed net edges during training.
    - **Biological Reservoir Computing (§3.5, §3.6.7):** Evoked spike trains over a `1 s` window binned at `5 ms` into feature vector $X$, classified via scikit-learn logistic regression (`75%/25%` train/test split):
      - Spatial stimulation pattern classification: improved `66.66% -> 100%` within `3` epochs; overall across epochs **`95.83%` (3D) vs. `91.33%` (2D bottom-layer only)**.
      - Temporal amplitude-varying stimulation classification: improved `83.33% -> 100%` within `3` epochs; overall **`88.89%` (3D) vs. `72.22%` (2D)**.
  - **Ch. 4 (`p. 107`):** *Patterned Hippocampal Culture with Single Cell Resolution Electrode Interfacing for Stimulation and Recording*:
    - Self-aligned **DETA** (cytophilic) / **PTMS** (cytophobic) vapor-deposited surface modification on `20-nm Ti / 150-nm Au / 500-nm PECVD SiO2` fused-silica MEAs (`10-μm` nodes too small; `50-μm` nodes optimal), surrounded by high-density support rings for long-term survivability.
    - **Electrical Cable Model (§4.5, Eq. 4.1–4.13):** Full Hodgkin–Huxley conductance equations ($C_M \frac{dV_M}{dt} = -\bar{g}_{\mathrm{Na}} m^3 h(V_M - E_{\mathrm{Na}}) - \bar{g}_{\mathrm{K}} n^4(V_M - E_{\mathrm{K}}) - \bar{g}_{\mathrm{Cl}}(V_M - E_{\mathrm{Cl}}) + I$, with standard $\alpha/\beta$ gating rates for $m, h, n$) implemented as chained `100-μm`-segment SPICE equivalent circuits ($C = 1.57\text{ nF}$ per segment) coupled to extracellular `500 nA` stimulation and recording electrodes.
  - **Ch. 5 (`p. 149`):** Summary & Future Work (scaling channel count via TFT arrays; replacing square neuron grids with hexagonal/octagonal lattices for higher degree/survivability; neurodegenerative drug screening).
- **Code / Lean / Theorem Audit:** `0` theorems/lemmas, `0` GitHub/Lean links, `0` occurrences of `Riemann`, `zeta`, `theta`, `Hilbert`, or `invariant subspace`; `3` bibliography URLs (Wikipedia Photoresist + 2 Wiley JNR DOIs).

### 1.3 Detailed Inspection: `neurostimenv-casestudy-data.zip` (Central Directory & Metadata, Unextracted)

- **Archive Statistics:** `5,134,784,517` B compressed (`572` entries: `549` files, `23` dirs; `8,967,337,054` B uncompressed). Extensions: `.csv` (`372`), `.magn`/`.angle`/`.normal`/`.tangent` (`24` each), `.central`/`.msh`/`.opt` (`12` each), `.npy` (`10`), `.log` (`8`), `.txt`/`.geo`/`.mat` (`6` each), `.yaml` (`5`), `.h5` (`3`), `.png` (`1`).
- **Directory Structure & Verified Contents:**
  - `data/simnibs_ts_calculations/` (`169` entries, dominant payload): 6 SimNIBS `ernie` tetrahedral head-model FEM simulations (`tacs_simu_{1mA_8Hz, 1mA_100Hz, 2mA_8Hz, 2mA_10Hz, 4mA_8Hz, 15mA_75Hz}`), each holding a `620.6 MB` `ernie_TDCS_1_scalar.msh`, `53.1 MB` cortical-surface central mesh, `20.4 MB` electrode-current `.geo`, and `fields_summary.txt` (e.g., `1mA_8Hz` gray-matter `E` `99.9%/99%/95%` percentiles = `2.46e2 / 1.85e2 / 1.20e2 V/m`, `J` `99.9%` = `6.76e1 A/m²`, `75%/50%` focality = `7.28e3 / 3.39e4 mm³`).
  - `data/healthy/` (`65` entries) & `data/mdd/` (`67` entries): Simulated EEG traces (`~29.1 MB` per CSV) generated via Hydra configs (`env=hl23net`, `duration=28000.0 ms`, `dt=0.025 ms`, `obs_win_len=500`, `v_init=-80.0 mV`, `celsius=34.0`, `MDD ∈ {False, True}`, `ts.apply=False`, `state_dim=14` [mean, var, stdDev, skewness, kurtosis, ZCR, delta/theta/alpha/beta/gamma power, dominantFreq, stimAmplitude ∈ [1,4], stimFreq ∈ [1,50]], `action_dim=2`, SimNIBS montage `Fz–I2`, MNI ROI `[-41, 41, 16]`, radius `20 mm`).
  - `data/bandit/` (`261` entries): Contextual/multi-armed bandit stimulation runs (`training/`, `testing/` with `~9.36 MB` `EEG_BANDIT_*.csv` + `~75 B` `STIM_BANDIT_*.csv` pairs, `checkpoints/`, `cell_positions_and_rotations.h5`, `mbandit_result.png`).
  - `data/pre-calculated/` (`9` entries): `8` `80,136`-byte `.npy` arrays (`{healthy,mdd}_{all_freqs,avg_psd,ci_lower,ci_upper}.npy`) ready for lightweight CPU-only statistical audit without unpacking the `5.13 GB` FEM meshes.
- **Cross-Link:** Companion dataset for `chirathyh/neurostimenv` (assigned to sibling `@portal-tech-hilbnet`). Zero relation to RH or formal Lean.

---

## 2. Verbatim RH Proof Candid X CoT (Live Portal, `Law 1`) & Stage-A/Stage-B Exact-Operator Distillation

### 2.1 Verbatim Primary Text (`Law 1` — Unmodified Live Portal)

> Square root many is simply forced so in a literal reading not even an idea (provided one can get the parameters to work out) but i wanted to emphasize the psychological amazingness of it because geez a variable, hell a freaking power, number of theta lifts is hilarious
>
> one of the intuitive inputs that was relevant was some usual stupid speculation basically we had a proof of qrh by expressing the summatory function as an inner product of a theta on a sixfold cover of \GL_5 (mobius is automorphic people!!!) with a poincaré series and using cauchy and u Ez smoke the first norm and fight for the second by organizing it via the mirabolic summing over rank 2 (3?) lattices etc. etc. irrelevant and you can get to like 9/10 naturally but that’s like davenport fighting for hasse so obv i wasn’t interested in fighting along that line til the end. Still Weil’s og argument is a cauchy and calculation of a couple inner products (<\Delta, \Frob> and the two norms, Hodge index giving cauchy, or alternatively on the Jacobian you can talk about degrees) and staring at that and just grasping for anything made me start to think the theta was like a \Delta because poincaré contains everything so to speak like \Frob does. Idk. And seesaw seemed like a C\times C thing, but i think that sort of line of thinking wasn’t worth anything until the Weil self pairing W(\1_A + 2 \1_B) with A and B some intervals (maybe (0,1/X) and (1,X)? im afk) was found as some determinant of periods from O(2,n) with n\to\infty and then i think theta lifting raised that 2 and it was home free (in my eyes, obviously a lot of fighting was left, but finally we had a relevant “natively-automorphic” [imagine how tantalizing the simple proof of Weil / Deligne must have felt, just needing a sign on the left-hand side. Or just integrality for unit roots, i think i forgot to suggest that argument too. i eventually interpreted the definite sign and/or integrality as holomorphy, which over a function field is inexplicitly automorphic via Lafforgue but i figured we had to work wholly in the automorphic world] Stepanov-style determinant so literally zero chance we were failing)
>
> Sorry for probably too-unprofessional blabber

### 2.2 Cross-Link Audit Against `/02-12/`, `arXiv:2611.33353v1`, `anthropics/formal-math`, & Archive

| Comparison Target | Relationship Status | Exact Evidence |
|---|---|---|
| `$HOME/Documents/aletheia/02-12/` | **`UNRELATED` (`0` overlap)** | Only `Mritunjay_princeton_0181D_15427.pdf` (3D-MIND bioelectronics) and `neurostimenv-casestudy-data.zip` (EEG/SimNIBS FEM). Zero RH PDFs or notes present. |
| `arXiv:2611.33353v1` (Nimbus) | **`UNRELATED` (`0` overlap)** | Pure ML paper on $(N-1)$-simplex Bézier model merging (`abhi-iyer/nimbus`). Zero connection to RH or automorphic forms. |
| `anthropics/formal-math/zeta23` | **`DISTINCT PROBLEM / METHOD`** | `zeta23` formalizes Alpöge–Furman (`arXiv:2608.13637`): $>2/3$ of $\zeta(s)$ zeros are simple and on the critical line (mollifiers, Hardy $Z$, pair-ceiling, $\xi'$ zeros), not an unconditional RH proof via iterated theta lifts. |
| `portal_riemann_rev` (`lsernau/grh-lean @ 72fead10` / `Deicyde/riemann-hypothesis @ 40e56bab`) | **`DIRECT STRUCTURAL MATCH` (Informal Discovery CoT <-> Formalized Proof Family)** | `portal_riemann_rev/DOSSIER_RIEMANN_REV.md` documents the Nov 2026 Lean-verified GRH/RH proof (`794` src files in `grh-compact`) whose exact internal modules include `rallis_inner_product_euler`, `period_eq_zero`, `ThetaTransfer`, `dsCoeff_eq_holMinors` (holomorphic minors/determinants!), and `lift-volume-height`. **Law-4 caveat:** The X CoT is a candid retrospective sketch (including an abandoned QRH/$\widetilde{\mathrm{GL}}_5$ attempt), not a peer-reviewed proof text; `riemann-rev` explicitly notes no mathematician has yet read `grh-compact` end-to-end. |

### 2.3 Stage-A Domain Stripping & Stage-B Exact Mathematical Operators (`Law 5`)

Stripping number-theoretic / social narrative labels into exact mathematical mechanisms exposes **four distinct operators** (separated into abandoned predecessor vs. decisive engine):

1. **Abandoned Predecessor — Metaplectic $\widetilde{\mathrm{GL}}_5^{(6)} \times$ Poincaré Cauchy–Schwarz + Mirabolic Lattice Expansion (Partial QRH Barrier):**
   - *Operator:* Express a multiplicative arithmetic summatory function $M(X) = \sum_{n \le X} \mu(n)$ as an automorphic $L^2$-pairing $\langle \Theta_{\widetilde{\mathrm{GL}}_5^{(6)}}, P \rangle$ between a theta function on the 6-fold metaplectic cover of $\mathrm{GL}_5$ (encoding Möbius via cubic/sextic metaplectic Whittaker coefficients) and a Poincaré series $P$. Apply Cauchy–Schwarz $|\langle \Theta, P\rangle| \le \|\Theta\| \|P\|$, evaluate $\|\Theta\|$ directly, and expand $\|P\|^2$ via the mirabolic subgroup into sums over rank-2/rank-3 lattices.
   - *Obstruction disclosed by author:* Naturally reaches a sub-convexity / quasi-RH plateau ("9/10", analogous to Davenport's elementary exponential-sum push toward Hasse's bound) without closing the critical-line gap $\sigma = 1/2$.
2. **Decisive Realization — Weil Explicit-Formula Self-Pairing as an $O(2,n)$ ($n \to \infty$) Period Determinant (Stepanov-Style Auxiliary Determinant):**
   - *Operator:* Evaluate Weil's quadratic explicit-formula distribution $W(f) := \sum_\rho \widehat{f}(\rho) = \text{(prime/archimedean terms)}$ on a two-interval asymmetric test combination $f = \mathbf{1}_A + c\,\mathbf{1}_B$ (heuristically $A \approx (0, 1/X)$, $B \approx (1, X)$, base weight $c = 2$), whose positivity for all test functions is equivalent to RH (Weil positivity criterion). Realize $W(\mathbf{1}_A + c\,\mathbf{1}_B)$ natively inside the automorphic category as a **determinant of automorphic periods on orthogonal groups $O(2, n)$ as $n \to \infty$** (mirroring Stepanov's method of constructing a high-vanishing auxiliary determinant and Weil's surface-diagonal/Frobenius Hodge-index Gram determinant $\det \begin{pmatrix}\langle\Delta,\Delta\rangle & \langle\Delta,\Gamma\rangle \\ \langle\Gamma,\Delta\rangle & \langle\Gamma,\Gamma\rangle\end{pmatrix} \le 0$).
   - *Seesaw intuition:* Replacing the geometric product $C \times C$ and its diagonal $\Delta$ / Frobenius graph $\Gamma_{\mathrm{Frob}}$ with dual-pair seesaw identities where a theta kernel plays the role of $\Delta$ and Poincaré series play the universal spanning role of $\mathrm{Frob}$.
3. **Adaptive-Depth Spectral Amplification — Variable / Power-of-$X$ ($\sqrt{\cdot}$-Many) Iterated Theta-Lift Tower:**
   - *Operator:* Unlike classical fixed-depth Langlands/Howe theta lifts (1 or 2 steps), iterate the theta-lifting functor **$k(X)$ times where $k(X)$ grows as a power of the parameter (specifically $\sqrt{\cdot}$-many lifts forced by parameter balance)** to amplify the relative weight $c = 2 \mapsto 2^{\text{power}}$ (or raise the spectral exponent in the period determinant) so that any hypothetical off-line zero $\rho = \beta + i\gamma$ ($\beta > 1/2$) is amplified exponentially/polynomially above the diagonal/archimedean error budget.
   - *Structural significance:* Variable (parameter-dependent) functorial tower depth trades fixed-rank spectral rigidity for an asymptotic amplification envelope — the exact counterpart of Stepanov's growing auxiliary-polynomial degree $D(q)$!
4. **Holomorphy-as-Positivity / Integrality Encoding (Wholly Automorphic Replacement for $\ell$-adic Cohomology):**
   - *Operator:* Over function fields, Weil/Deligne obtain positivity via Hodge index or unit-root integrality via $\ell$-adic cohomology (linked to automorphy only implicitly via Lafforgue). Over number fields, lacking an algebraic curve $C/\mathbb{F}_q$, the decisive bridge interprets **definite sign and/or integrality directly as holomorphy** (e.g., holomorphic minors / absence of poles in the Rallis inner-product / $O(2,n)$ period determinant), keeping the entire positivity mechanism closed inside the automorphic category.

---

## 3. Complete Audit of `anthropics/formal-math` & `isp-hilbert-spaces` (`SOP-9`/`10`/`18`)

### 3.1 Repository, Branch, PR & Organization Topology (`SOP-9`/`10`)

- **Repository:** `https://github.com/anthropics/formal-math` | `private: false` | License: `Apache-2.0` | Created `2026-08-06T23:56:11Z` | Pushed `2026-12-02T18:17:04Z` | `1,652` stars, `227` forks, `35` open issues | Default branch: `main` (`6bb031d7ec`, protected).
- **Organization Sibling Lean Repo (`anthropics`):** `anthropics/fermats-last-theorem` (`private: false`, Lean, `1,340` stars, pushed `2026-09-24`).
- **All 6 Top-Level Projects on `main`:**
  1. `zeta23/` (`v4.33.0-rc2` / Mathlib `v4.33.0-rc2`): $>2/3$ of $\zeta(s)$ zeros simple & on critical line (Alpöge–Furman, `arXiv:2608.13637`), plus $\xi'$ zeros & bandwidth-1 pair-ceiling.
  2. `3sum-apsp/` (`v4.33.1` / Mathlib `v4.33.1`): Subquadratic 3SUM ($O(n^{1.9992})$) & subcubic APSP ($O(n^{2.99942})$) on word RAM (Alman–Vassilevska Williams, `arXiv:2610.06783`).
  3. `eth/` (`v4.33.1` / Mathlib `v4.33.1`): Deterministic TM refuting ETH for $k$-CNF counting in $2^{O(\min\{k^2 n \log\log n/\sqrt{\log n},\, km/\sqrt{\log m}\})}$ steps (Claude, `eth/paper.pdf`).
  4. `vp-vnp/` (`v4.33.1` / Mathlib `0df444a`): $\mathrm{VP} \ne \mathrm{VNP}$ & $\mathrm{VNP} \not\subseteq \overline{\mathrm{VP}}$ via $m^{c(\log m)^{1/3}}$ lower bound for Hamiltonian cycle / permanent (Claude, `vp-vnp/paper.pdf`).
  5. `lattices/` (`v4.34.1` / Mathlib `d13f23b7`, manual CI, not yet on Palomar): Four papers on lattice problems & galactic quasi-polynomial quantum algorithms on a quantum word RAM (Claude, `lattices/papers/`).
  6. **`isp-hilbert-spaces/`** (`v4.34.1` / Mathlib `v4.34.1` @ `d13f23b7`): **Negative solution to the Invariant Subspace Problem on separable complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$** (Claude, PR `#72` merged `2026-12-02T18:16:58Z` by `aaronlevin`, commit `9d13dac5ba`, `+4,486` lines across `29` files).
- **Non-`main` Branches (`13`):** `ci-palomar-structure` (`b631d44991`), `ci-per-project` (`f8bbf02a5c`), `dependabot/*` (`3` Action bumps), `lattice-papers` (`44431b0b29`), `move-zeta23-subfolder` (`1010de02f7`), `rc2` (`4553859667`), `rfurman-patch-1` (`2dabc7afc5`), `vp-vnp` (`918c8e2778`), `xiprime-pairceiling` (`352b181556` — historical branch for `zeta23` $\xi'$ zeros & bandwidth-1 ceiling), `zeta23-authorship` (`adad25a0c1`), `zeta23-palomar-layout` (`25a81fd774`).
- **Open PRs (`10`):** `#69`/`#68`/`#39` (Dependabot), `#65` (`muayyad-alsadi`, `zeta23` ~30.3% LOC simplification), `#62`/`#61`/`#59` (`enqiang`, `zeta23` enclosure replay / Palomar layout / CI rename), `#56` (`meefs`, `vp-vnp` dark PDF), `#23` (`jleder3`, Palomar CI structure check), `#17` (`mdumitrean`, unconditional `0.6727556` simple critical-line proportion via six-translate Montgomery–Taylor 5D certificate).

### 3.2 Deep Technical & Lean Trust-Boundary Audit of `isp-hilbert-spaces/`

- **Metadata & Provenance:** Discovered `14 Nov 2026` by an internal Claude research model (inspired by OpenAI's Oct 2026 hyperinvariant-subspace shift-block construction `github.com/openai/math`, summarized in Y. Xie `arXiv:2610.17090` §9.4.3 — replacing commuting block-separating projections with small-perturbation couplings so polynomials in $T$ act almost independently across copies). Explicitly notes Enflo (`arXiv:2305.15442`) and Neville (`arXiv:2307.08176`) preprints announced the *opposite* (positive) conclusion.
- **Exact Lean Statements (`Statement.lean`, Mathlib-only, `38` lines):**
  ```lean
  abbrev L2 : Type := ↥(lp (fun _ : ℕ => ℂ) 2)

  def OnL2 : Prop := ∃ T : L2 →L[ℂ] L2, ∀ M : Submodule ℂ L2,
      IsClosed (M : Set L2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

  def ISP : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M

  def HilbertSpaceForm : Prop :=
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
        TopologicalSpace.SeparableSpace H ∧ ¬ FiniteDimensional ℂ H ∧
        ∃ T : H →L[ℂ] H, ∀ M : Submodule ℂ H,
          IsClosed (M : Set H) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤
  ```
  Proved in `Solution.lean` (`35` lines) as `Solution.onL2`, `Solution.not_ISP`, and `Solution.hilbert_space_form`.
- **Static Lean Source Audit (All `16` `.lean` files, `3,753` lines):**
  - **Zero `sorry`** across all `15` proof/statement files (`3` `sorry`s exist *only* in unimported `Challenge.lean`, required by Palomar `comparator`).
  - **Zero `admit`, `axiom`, `native_decide`, `unsafe`, or `implemented_by`** across all `16` files.
  - **`lakefile.toml`:** `autoImplicit = false`; single external dependency `mathlib` @ `v4.34.1` (commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, plus standard transitive `batteries`, `aesop`, `Qq`, `ProofWidgets4`, `import-graph`, `LeanSearchClient`, `plausible`, `Cli`).
  - **Axiom & Kernel Verification:** `comparator.json` sets `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]` and `enable_nanoda = true`. Direct `Classical`/`choice` usage occurs in `Blocks.lean` (`2/3`), `Construction.lean` (`2/2`), `Lemma1.lean` (`0/4`), `Limit.lean` (`0/4`), `Tower.lean` (`3/1`), plus transitive Mathlib `Complex`/`lp`/compactness/roots usage. External kernel exports also accepted by `con-leche` and Rust `con-ron`.
  - **File-by-File Blueprint & Proof Mechanism (`paper.tex`, `166` lines; `DEVIATIONS.md`, `116` lines):**
    1. **Blocks & Lipschitz Ideal (`Minimal/Blocks.lean`, `474` L):** A block $(K,t)$ is a $d$-dim Hilbert space with $t^d = 0$ and cyclic vector $e$ (invariant subspaces form a chain $\operatorname{ran} t^k = \ker t^{d-k}$). On $I(t) = t^2\mathbb{C}[t]$, $I_1(t) = \{A \in I(t) : \|A\| \le 1\}$, define $L(t) \ge 1$ bounding $\sum (i+1)|c_i|$ for $A = p_A(t)t^2 \in I_1(t)$, giving contraction Lipschitz bounds $\|p_A(X) - p_A(Y)\| \le L\|X - Y\|$ and $\|p_A(X)X^2 - p_A(Y)Y^2\| \le 2L\|X - Y\|$.
    2. **Multiplier Truncation (`Minimal/Lemma1.lean`, `355` L):** Pick integer $\nu \ge d\tau^{-d}$; truncate $(1 - z^2)^{-1/\nu}$ below degree $d$ to $g(z) = \prod_{i=1}^{d-1}(1 - \lambda_i z)$ with $(1 - z^2)g(z)^\nu \equiv 1 \pmod{z^d}$ and $|\lambda_i| \le \tau$. Set $u_0 = -1$, $\nu$ copies of each $\lambda_i$, $2d-1$ zeros, $u_{D-1} = 1$ ($D \ge 2d+1$), yielding $\prod_j (1 - u_j z) \equiv 1 \pmod{z^d}$.
    3. **Inductive Coupling Step (`Minimal/Lemma2{Setup,Reach,Split}.lean`, `Minimal/Lemma2.lean`, `1,041` L):** On $K^D$, set $x = t \otimes 1$ and $(yv)_j = u_j t v_j + \tau v_{j-1}$. Then $xy = yx$, $\prod_i(y - u_i x) = 0 \implies y^D = 0$ (by Lemma 3.1 + $x^d = 0$), and $\{g_{ij} = x^i y^j [e]_0\}$ is a basis. Defining wrap operator $R g_{d-1,j} = g_{0,j+1}$ ($0$ else) and $S = x + \varepsilon R$ ($\varepsilon \|R\| \le \tau$) gives a cyclic nilpotent block $(K^D, S)$ of size $Q = dD$ with **$S^d = \varepsilon y$**!
       - **(a) Norm:** $\|S - t \otimes 1\| \le \tau$, $\|S\| \le 1$.
       - **(b) Reach:** $S^{d^2} = \varepsilon^d y^d$ vanishes on slot $0$ in range and contains slot $D-1$ in $\ker S^{d^2} = \operatorname{ran} S^{Q-d^2} \subseteq \operatorname{ran} S^{d^2+1}$, so $I(S)v$ hits $[w_{D-1}]_{D-1}$; compactness (finite open subcover in Lean `DEVIATIONS.md` R3) gives uniform $\mu > 0$ with $\operatorname{Re}\langle Av, w\rangle \ge \mu$ for $\|v\|,\|w\|\le 2$, $\|V^-v\|,\|V^+w\|\ge 1/2$.
       - **(c) Split:** With $\sigma = E_+ - E_-$ and $Z = x\sigma$, $Z^2 \pm xZ = 2x^2 E_\pm$ and $\|y - Z\| \le 2\tau$. Thus $W_\pm = \frac{1}{2}(y^2 \pm Sy) = \frac{1}{2}(\varepsilon^{-2}S^{2d} \pm \varepsilon^{-1}S^{d+1}) \in I(S)$ satisfies $\|W_\pm - x^2 E_\pm\| \le \frac{9}{2}\tau$, allowing $G \in I_1(S)$ to approximate $A_- \oplus 0 \oplus \cdots \oplus 0 \oplus A_+$ within $24 L(t)\tau$!
    4. **Binary-Tree Tower & Contradiction (`Minimal/{Slots,Tower,Construction,Limit,Main}.lean`, `1,770` L):** Embed $K_{m-1} \hookrightarrow K_m$ isometrically via diagonal boundary slots $b \mapsto ([b]_0 + [b]_{D-1})/\sqrt{2}$, choose $\gamma_{n+1} = 24 L_n \tau_{n+1} \le 2^{-n-3}\min_{k \le n}\mu_k$ so $\sum_{m>n}\gamma_m \le \mu_n/4$, and take $T = \lim \hat{T}_n$ (in Lean `DEVIATIONS.md` F1: strong limit of $J_m T_m J_m^*$ via nested orthonormal bases, giving $2\delta_N$ instead of $\delta_N$). Given nontrivial closed invariant $M$ with unit $\xi \in M, \zeta \perp M$, average Reach over $2^{N-n}$ binary fibers $s \in \{\pm\}^{N-n}$ (**Fibers**, Chebyshev $\ge 1/2$ good -> $\operatorname{Re}\langle Cv, w\rangle \ge \mu/2$), inductively assemble $C = \mathbb{E}_s (V^s)^* A_s V^s$ into one polynomial $A \in I_1(T_N)$ (**Splitting**, cost $\rho_N = \sum_{n<m\le N}\gamma_m$), and transfer to $q(T)$ (**Limit**, cost $\gamma_{N+1} + 2\delta_N$) -> $\operatorname{Re}\langle q(T)\xi, \zeta\rangle \ge \mu/4 - 2\delta_N > 0$, contradiction!

### 3.3 Strict Engineering & Operator Comparison vs. `Foundation-0/ground0`, `S263`, & `S261 Arm 4`

| Dimension | `anthropics/formal-math/isp-hilbert-spaces` | `Foundation-0/ground0` + `S263` (`PhysicsPack`) + `S261 Arm 4` (`GLGaugeTheory`) |
|---|---|---|
| **Lean Toolchain & Deps** | Lean `4.34.1` + full Mathlib `v4.34.1` (`8` transitive packages) | Lean `4.36.0` **Pure `Init`** (`packages = []`, `0` Mathlib, `0` external Lake deps) |
| **Axiom Envelope** | `[propext, Quot.sound, Classical.choice]` (`3` axioms) | **`<= [propext, Quot.sound]`** (`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`/`trustCompiler`); `2,610` `ground0` + `506` `S263` + `315` `S261 Arm 4` decls |
| **External Verification** | `leanprover/comparator` (`Challenge` vs `Solution`) + `nanoda` + `con-leche` + `con-ron` | Live isolated `/tmp` `lake build` + 1-to-1 `VerifyAxioms.lean` + full-env `Lean.collectAxioms` + zero-float exact-$\mathbb{Q}$ Python dual-oracle + `22`-control R5 adversarial tamper suite (`3x -I` parity) |
| **Exact Operator Overlap** | Finite-dim block-shift algebra ($xy = yx$, $y^D = 0$, $S = x + \varepsilon R \implies S^d = \varepsilon y$), $Z^2 \pm xZ = 2x^2 E_\pm$ projection splitting, cyclic ideal $I(t)=t^2\mathbb{C}[t]$, binary-tree fiber averaging | **`S263` `TangentAlgebra.lean` (`95` decls):** arbitrary-dim `Mat n` over `RatQ`, Kato projection splitting $P D P = 0$, $[[D, P], P] = D$, Sylvester commutator equation. **`S261 Arm 4` `HankelRankLowerBound.lean` (`40` decls):** constructive cyclic/Krylov rank-nullity & Vandermonde independence over `OrderedCharZeroField` (`0` `Classical.choice`). **`S260 Arm 2`:** `CComplex` constructive complex arithmetic. |
| **Genuine `CS-06` Obstruction** | Requires (1) Fundamental Theorem of Algebra over $\mathbb{C}$ (Lemma 3.1 root factorization), (2) compact-ball finite subcover (Lemma 3.2(b) $\mu > 0$), (3) complete separable $\ell^2(\mathbb{N}, \mathbb{C})$ + strong-limit bounded operator + arbitrary closed subspace $M$ (`Classical.choice`). | Pure-`Init` Lean 4.36.0 **cannot** directly express full classical $\ell^2$ ISP without importing/rebuilding constructive metric completion + FTA; however, the **entire finite-dimensional algebraic/quantitative core** (Lemma 3.1 formal power-series congruence, Lemma 3.2(a),(c) shift/Split bounds, and $N$-level Fibers/Splitting induction) is **100% constructively formalizable in Pure-`Init` Lean 4.36.0**! |

---

## 4. Complete Excavation of `https://arxiv.org/html/2611.33353v1` (*The Marauder's Map / Nimbus*)

- **Title:** *The Marauder's Map: Bézier Manifolds Reveal Hidden Surfaces for Model Merging and Ensembling*
- **Authors:** Abhiram Iyer (MIT EECS / McGovern), Mark T. Harnett† (MIT BCS / McGovern), Sarthak Chandra† (ICTS-TIFR, Bengaluru) | Submitted `24 Nov 2026` (`arXiv:2611.33353v1 [cs.LG]`, License `CC BY-NC-SA 4.0`).
- **Problem Statement:** Connect $N$ **independently initialized** models $\{\theta_i\}_{i=1}^N$ trained on **disjoint** tasks $\{\mathcal{T}_i\}_{i=1}^N$ via a continuous $(N-1)$-dimensional parameter manifold $\theta : \Delta^{N-1} \to \mathbb{R}^{|\theta|}$ preserving exact vertices $\theta(e_i) = \theta_i$ while achieving uniformly low multi-task loss across the simplex interior ("flexible neural degeneracy").
- **Exact Formulation (Eq. 1–4) & Stage-A Vieta Collapse Discovery:**
  - Starting from a degree-$d$ $N$-variate Bézier surface $\theta(w) = \sum_{|\alpha|=d} b_\alpha^d(w) P_\alpha = \sum_{i=1}^N w_i \theta_i + \sum_{|\alpha|=d} b_\alpha^d(w)\tilde{P}_\alpha$ (cost $O(|\theta| d^{N-1})$), Nimbus (i) restricts multi-indices to binary $\alpha \in \{0,1\}^N$, (ii) normalizes $\tilde{b}_\alpha^r(w) = b_\alpha^r(w)/b_\alpha^r(\alpha/r) = \prod_{i:\alpha_i=1} (r w_i)$, (iii) selects only $|\mathcal{D}| \le 3$ interaction orders $\mathcal{D} = \{2, N-1, N\}$, (iv) **shares** a single correction tensor $\tilde{P}_r \in \mathbb{R}^{|\theta|}$ across all faces of order $r$, and (v) adds scalar gates $e^{g_r}$:
    $$\theta(w) = \sum_{i=1}^N w_i \theta_i + \sum_{r \in \mathcal{D}} e^{g_r} \sum_{\substack{\alpha \in \{0,1\}^N \\ |\alpha| = r}} \tilde{b}_\alpha^r(w)\,\tilde{P}_r.$$
  - **Exact Algebraic Simplification (Stage-A Observation):** Because $\alpha \in \{0,1\}^N$ and $\tilde{P}_r$ does not depend on $\alpha$, $\tilde{b}_\alpha^r(w) = r^r \prod_{i:\alpha_i=1} w_i$, so the inner $\binom{N}{r}$ sum collapses identically to the **$r$-th elementary symmetric polynomial** $e_r(w)$:
    $$\theta(w) = \sum_{i=1}^N w_i \theta_i + \sum_{r \in \mathcal{D}} \Big(e^{g_r}\,r^r\,e_r(w)\Big)\,\tilde{P}_r.$$
    Thus Nimbus's nonlinear correction lives strictly inside a **fixed $|\mathcal{D}| \le 3$-dimensional subspace** $\mathrm{span}\{\tilde{P}_2, \tilde{P}_{N-1}, \tilde{P}_N\}$ modulated by exact symmetric scalar coefficients $e_r(w)$ (computable in $O(N)$ via $\prod_{i=1}^N(1 + t w_i) = \sum_r e_r(w) t^r$, vanishing identically at every vertex $e_i$ for $r \ge 2$).
- **Two-Phase Algorithm (§2.4):**
  - *Phase 1 (Hierarchical low-to-high degree training):* Fit $\tilde{P}_r$ in ascending $r \in \mathcal{D}$ (unfreezing earlier gates $g_{r'}$), sampling $w$ on random $r$-faces from a `50:50` mixture of $\mathrm{Dirichlet}(r\mathbf{1}_r)$ (face center) and $\mathrm{Dirichlet}(\mathbf{1}_r)$ (uniform face/boundary), minimizing combined-task cross-entropy + per-task KL distillation to frozen vertex $\theta_i$.
  - *Phase 2 (Gate calibration):* Freeze $\{\tilde{P}_r\}$, tune $\{g_r\}$ by sampling uniformly across $r \in \mathcal{D}$ and faces, minimizing mean (i) CE of averaged logits, (ii) NLL of averaged probabilities, and (iii) per-task vertex KL.
- **Benchmarks & Empirical Results (§3, RTX 4090 `10–12 h` total):**
  - *ConvNeXt* on CIFAR-100 disjoint 10-class splits ($N \in \{3,5,7,10\}$): NLL drops from `~10.0` at vertices (`~3.4` chance) to `~1.0` flat basin across interior (vs. `~4.0` linear interpolation barrier).
  - *CLIP ViT-B/32* (`87.5 M` params, LoRA rank `64` on attention+MLP) across `N=8` Task-Arithmetic domains (MNIST, SVHN, GTSRB, DTD, EuroSAT, Cars, RESISC45, SUN397).
  - *nanoGPT* (`2048`-token shared BPE) across `N=7` corpora (Early Modern English, WikiText-103, TinyStories, Python/CPython+CodeParrot, arXiv, Pile of Law, French/German Gutenberg).
  - *Ensembling & Perturbation Robustness:* Logit ensembling sampled from Nimbus beats compute-matched ($|\mathcal{D}|$), vertex-charged ($|\mathcal{D}|+N$), and $4\times$-compute single-model baselines — plus ASAM, SWA, PCGrad, Fisher, TIES, Task Arithmetic — under Gaussian image noise ($\varepsilon \in [0, 1]$), random token substitution ($p \in [0, 1]$), and relative-$\ell_2$ Gaussian weight noise, with largest improvements in **NLL and ECE** despite zero explicit flatness regularization.
  - *Disclosed Limitations (§4):* No cross-modal (vision+language) test yet; no theoretical explanation of *when* or *why* low-order connecting manifolds exist.
- **Outbound Links (`SOP-18` Depth 1 -> Depth 2, Public-Only):**
  - Primary code repo: `https://github.com/abhi-iyer/nimbus` (`private: false`, Python, `7` stars, `0` forks, `license: null`, pushed `2026-11-24T20:33:23Z`; full repo audit owned by sibling `@portal-tech-hilbnet`).
  - Upstream dependencies/datasets referenced: `github.com/karpathy/nanoGPT`, `github.com/python/cpython`, `huggingface.co/datasets/codeparrot/codeparrot-clean`, `proceedings.mlr.press/v139/radford21a.html` (CLIP), `dx.doi.org/10.1109/ACCESS.2019.2907992`, `gutenberg.org`.

---

## 5. Turn-0 7-Pillar Interposition (`SOP-19`) & Heritage Interposition (`SOP-16`) — Law 5 Strict Anti-Smuggling

### 5.1 Automated Turn-0 `portal_ingest_interpose.py` Ledger (All 4 Clusters)

| Cluster | Interposition Receipt (`scratch/02_12_extracted/`) | SHA-256 (prefix) | Pillars Hit | Matched Primitives (Automated Stage-A) | Top Archive RAG Leads |
|---|---|---|---:|---|---|
| **A. RH CoT** | `interpose_rh_cot.json` | `ae94ab161eb6daae` | **`3/7`** | `pure_math_formal` (`2`: `hodge, zeta`), `architecture_silicon` (`1`: `spectral`), `optimization_quantization` (`1`: `cover`) | `track-s119`, `track-s191`, `track-s57`, `Foundation-0/ramanujan`, `Foundation-0/hawking` |
| **B. `isp-hilbert-spaces`** | `interpose_isp.json` | `0ba51b2d9f1dfcae` | **`4/7`** | `pure_math_formal` (`4`: `lean 4, mathlib, lower bound, polynomial ideal`), `architecture_silicon` (`2`: `kernel, contraction`), `optimization_quantization` (`2`: `chebyshev, perturbation`), `verification_swarm` (`1`: `counterexample`) | `track-s21b`, `track-s20d`, `track-s228`, `Foundation-0/ramanujan`, `track-s175c` |
| **C. `arXiv:2611.33353v1` (Nimbus)** | `interpose_nimbus.json` | `19e73ece339dd589` | **`2/7`** | `pure_math_formal` (`1`: `simplex`), `verification_swarm` (`1`: `kl-divergence`) | `siliconcordat/weft`, `track-s97-recursive-weight-space-hill-climb`, `track-s156b`, `Foundation-0/permutation-sums`, `Proven-Commons/mcproof` |
| **D. `/02-12/` Bio-Neural (`3D-MIND` + `NeuroStimEnv`)** | `interpose_0212_bio.json` | `c937f27163de42c8` | **`3/7`** | `bio_connectome` (`3`: `neuron, pulse, spike`), `architecture_silicon` (`1`: `spectral`), `historical_heritage` (`1`: `pulse`) | `track-s169b-clean-eeg-stage1`, `track-s53`, `track-s102`/`s162` (`MaleCNS`), `track-s151`, `track-s23a` |

### 5.2 Strict `Law 5` Adjudication: Exact-Operator Transfers vs. `NO_FORCED_BRIDGE` False Lexical Matches

1. **False Lexical Hits Explicitly Rejected (`NO_FORCED_BRIDGE` / `CS-06`):**
   - `interpose_rh_cot`: `"cover"` (sixfold metaplectic cover $\widetilde{\mathrm{GL}}_5^{(6)}$) -> `optimization_quantization` (`convex_covering_packing`) = **`NO_FORCED_BRIDGE`** (topological central extension of an adelic reductive group $\ne$ Euclidean Voronoi covering radius). `"spectral"` -> `architecture_silicon` (`FWHT`) = **`NO_FORCED_BRIDGE`**.
   - `interpose_isp`: `"kernel"` (Lean kernel / $\ker S^{d^2}$) -> `architecture_silicon` (CUDA kernel) = **`NO_FORCED_BRIDGE`**. `"chebyshev"` (probabilistic Chebyshev inequality in Fibers) -> `optimization_quantization` (minimax Chebyshev polynomial LP) = **`NO_FORCED_BRIDGE`**.
   - `interpose_0212_bio`: `"pulse"` (electrical microstimulation pulse in 3D-MIND) -> `historical_heritage` (classical medical pulse treatises in `bayt-al-hikma`) = **`NO_FORCED_BRIDGE`** (zero anachronistic projection).
2. **Genuine Exact-Operator Transfers (`PROMOTE`):**
   - **ISP $\leftrightarrow$ `S263` (`TangentAlgebra`) & `S261 Arm 4` (`HankelRankLowerBound`):** Exact finite-dimensional noncommutative operator/projection-splitting algebra ($Z^2 \pm xZ = 2x^2 E_\pm$, $S^d = \varepsilon y$) and constructive cyclic Krylov rank-nullity over `OrderedCharZeroField`.
   - **ISP $\leftrightarrow$ `Foundation-0/aletheia` (`S166`/`S168`):** `isp-hilbert-spaces` Palomar `Challenge`/`Solution`/`comparator.json` (`enable_nanoda: true`) directly matches `aletheia`'s comparator-validation target (same toolchain family as `portal_riemann_rev`).
   - **Nimbus $\leftrightarrow$ `S261` (`GLGaugeTheory`, `BilinearGLGaugeObstruction`) & `track-s97` (`ALETHEIA-WSE-HC`):** Nimbus's failure of linear interpolation between independently initialized models ("neuron asymmetries", §2.1) is governed by the exact `GL(d)`/`O(d)` Procrustes/gauge obstruction formalized in `S261 Arm 4`; its rank-$\le 3$ elementary-symmetric perturbation $\sum_{r\in\mathcal{D}} e^{g_r} r^r e_r(w)\tilde{P}_r$ is a structured weight-space operator directly testable in `S97`/`S175c` weight-space frameworks.
   - **`/02-12/` (`3D-MIND` + `NeuroStimEnv`) $\leftrightarrow$ `Track S102`/`S162` (`MaleCNS`), `Track S169b` (`Clean-EEG`), & `S263` (`CycleRate`):** Directed weighted 3D spiking-network motif transitions (feedback loop -> feedforward chain reversal in 3D-MIND §3.5) map directly to signed connectome cycle-affinity / Kolmogorov cycle-criterion operators (`S102`/`S263`); `NeuroStimEnv` healthy-vs-MDD EEG PSDs connect directly to `Track S169b` clean-EEG spectral pipelines.

### 5.3 Mandatory `SOP-16` Historical & Local-Archive Heritage Matrix

| Archive Target | Status vs. Portals 364–366 | Exact Structural Finding (`Law 5`, Own-Terms-First) |
|---|---|---|
| **`Foundation-0/bayt-al-hikma`** | **`NO_FORCED_BRIDGE`** (except elementary `N0` arithmetic prehistory) | Pure-$\mathbb{Q}$ classical philology & 23-scholar prehistory (`c. 287 BCE – 1543 CE`: Archimedes 96-gon, al-Kāshī, Chakravala, Eratosthenes). Zero anachronistic bridge to metaplectic theta lifts, $\ell^2$ ISP, Bézier model merging, or 3D-MIND bioelectronics. |
| **`Foundation-0/incentre-lattices`** | **`NO_FORCED_BRIDGE`** (1 minor geometric parallel) | Wythoff cube-incentre 4.8.8 / `CaB6` periodic bar-joint folding & contact rigidity. Zero operator overlap with RH CoT, ISP, or Nimbus. Only a distant engineering parallel to Mritunjay Ch. 5's note on replacing square neuron-patterning grids with hexagonal/octagonal lattices (`NO_FORCED_BRIDGE` mathematically). |
| **`Foundation-0/fractals`** | **`CONCEPTUAL_SCALE_PARALLEL` (`NO_FORCED_BRIDGE`)** | Witness Map / scale-cascade cutoffs (`quantum-paths`, `turbulence`). The ISP binary-tree tower $K_0 \subset K_1 \subset \cdots$ with self-similar copy-doubling $K_{n+1} = K_n^D$ and exponentially decaying perturbation $\gamma_m \le 2^{-m-2}\mu_n$ has a genuine multi-scale hierarchical renormalization structure, but zero shared PDE/physics equations with `fractals`. |
| **`wall-breaker-adelic` (`continuum#33`, `228` Pure-`Init` decls)** | **`PARTIAL_STRUCTURAL_PARALLEL` (Tree Potential / Gauge)** | Formalizes $L$-level Bruhat–Tits tree equilibrium, clone-splitting gauge invariance, and nonlinear DtN Farkas obstruction over `Z[sqrt(2)]`. **Honest boundary:** `wall-breaker-adelic` explicitly discloses Euler-product convergence lies outside Pure-`Init`; its $L$-level tree recursion parallels the ISP binary-tree fiber splitting $V^s$ only at the abstract tree-recursion level (`NO_FORCED_BRIDGE` to adelic $\widetilde{\mathrm{GL}}_5$ theta lifts). |
| **`Foundation-0/math0` & `quotient-lp-bounds`** | **`EXACT_TOOLING_OVERLAP`** | Exact-$\mathbb{Q}$ Farkas dual certificates (`quotient-lp-bounds`), zero-float two-checker verification (`math0`), and `StrassenSpectrum`/matrix algebra establish the exact engineering discipline for verifying finite-dim ISP Split bounds and Stepanov/Weil toy PSD certificates. |
| **`S244` / `S260` (`LatticeIsotropy`, `SchurLatticeUpgrade`, `TrigCReal`, `NonADECoxeter`, `1,147` decls)** | **`EXACT_INFRASTRUCTURE_TRANSFER` (`CComplex` + `RatQ`)** | `S260 Arm 2`'s Pure-`Init` `CComplex` & `SafeLe` + `Arm 1`'s `RatQ`/constructive real engine provide the exact math substrate needed to formalize finite-level complex operator inequalities of `isp-hilbert-spaces` without Mathlib or `Classical.choice`. Conversely, spherical Coxeter Voronoi covering radii have **`NO_FORCED_BRIDGE`** to RH metaplectic covers or Nimbus simplices. |
| **`S261` (`GLGaugeTheory`, Arm 4, `315` decls)** | **`EXACT_OPERATOR_TRANSFER` (Dual)** | (1) `HankelRankLowerBound.lean` constructive Krylov/cyclic rank-nullity directly mirrors `isp-hilbert-spaces` cyclic block theory (`IsBlock.reach`) and finite-dim Hankel/Stepanov determinant ranks for the RH CoT toy model. (2) `BilinearGLGaugeObstruction.lean` exact `GL(d)`/`O(d)` Procrustes obstruction mathematically characterizes the neuron-asymmetry barrier Nimbus overcomes on $\Delta^{N-1}$. |
| **`S263` (`PhysicsPack`, `506` decls)** | **`EXACT_OPERATOR_TRANSFER` (Dual)** | (1) `TangentAlgebra.lean` (`Mat n` over `RatQ`, projection splitting $P D P = 0$, $[[D, P], P] = D$) shares the exact matrix-operator splitting calculus of `isp-hilbert-spaces` Lemma 3.2(c) (`Z = xσ`, $Z^2 \pm xZ = 2x^2 E_\pm$). (2) `CycleRate.lean` (`kolmogorov_cycle_criterion_iff`) directly formalizes directed-loop vs. detailed-balance irreversibility observed empirically in 3D-MIND §3.5. |

---

## 6. Steelmanned Falsifiable Experiments & Lean 4.36.0 Formalization Targets (`Law 2` / `SOP-12` / `SOP-22`)

### Proposal 1 (`EXP-ISP-PURE-INIT`): Pure-`Init` Lean 4.36.0 (`ground0`-Ready) Constructive Finite-Level Core of `isp-hilbert-spaces`
- **Mechanism Tested:** Separate the genuinely classical infinite-dimensional layer of `isp-hilbert-spaces` (FTA over $\mathbb{C}$, compactness subcover, $\ell^2$ completion) from its **100% constructive finite-dimensional operator engine** — formalizing in Pure-`Init` Lean `4.36.0` (`packages = []`, `0` Mathlib, `0` `Classical.choice`, `<= [propext, Quot.sound]`):
  1. Formal power-series congruence $(1 - z^2) g(z)^\nu \equiv 1 \pmod{z^d}$ over `RatQ[z]/(z^d)` (`S263`/`S261` `RatQ`) with exact coefficient bound $|c_k| \le 1/\nu$ (`Lemma 3.1` algebraic core).
  2. Commuting block-shift algebra on `Mat (q * D)` over `CComplex`/`RatQ`: $xy = yx$, $\prod_i (y - u_i x) = 0 \implies y^D = 0$, wrap perturbation $S = x + \varepsilon R \implies S^d = \varepsilon y$ and $S^{qD} = 0$, plus the exact splitting identity $Z^2 \pm xZ = 2x^2 E_\pm$ and contraction-polynomial Lipschitz bound $\|p_A(X)X^2 - p_A(Y)Y^2\| \le 2L\|X - Y\|$ (`Lemma 3.2(a),(c)`).
  3. The $N$-level binary-tree Fibers + Splitting induction proving $\operatorname{Re}\langle Av, w\rangle \ge \mu/2 - \sum_{m>n}\gamma_m \ge \mu/4$ for any concrete finite-level tower satisfying the quantitative Reach/Split axioms.
- **Controls & Kill-Gates:** Dual exact-$\mathbb{Q}$ Python oracle (`3x -I` parity) instantiating concrete $(d=2,3;\, \tau=1/4)$ matrices verifying $y^D = 0$, $S^d = \varepsilon y$, $\|W_\pm - x^2 E_\pm\| \le \frac{9}{2}\tau$, and $\|G - (A_- \oplus 0 \oplus A_+)\| \le 24L\tau$; **R5 negative controls** (mutating $u_0 = -1 \to +1$ breaks $y^D = 0$; dropping the $t^2$ factor breaks $W_\pm \in I(S)$). **Kill condition:** Any `Classical.choice` dependency or failure of exact-$\mathbb{Q}$ matrix verification kills promotion to `ground0`.

### Proposal 2 (`EXP-NIMBUS-VIETA-SYMMETRY`): Exact Algebraic Collapse & Rank-3 Subspace Control Audit of Nimbus (`arXiv:2611.33353v1`)
- **Mechanism Tested:** Exploit our Stage-A discovery that Nimbus Eq. (3)–(4) collapses identically to $\theta(w) = \sum_{i=1}^N w_i \theta_i + \sum_{r\in\mathcal{D}} e^{g_r} r^r e_r(w)\tilde{P}_r$:
  1. **Pure-`Init` Lean `4.36.0` Theorem Pack (`ground0`-ready):** Prove exact equality between the $\binom{N}{r}$ normalized-Bernstein face sum and $r^r e_r(w)$, exact vertex recovery $\theta(e_i) = \theta_i$ for $r \ge 2$, $O(N)$ Newton/Vieta recurrence equivalence, and exact rank-$\le |\mathcal{D}|$ affine-residual bound.
  2. **Falsifiable Empirical Ablation (CPU-feasible on synthetic $N$-specialist quadratic/MLP tasks + `S261 Arm 4` `GL(d)` gauge test):** Compare (a) Nimbus $e_r(w)$ symmetric basis, (b) matched-parameter rank-3 *non-symmetric* polynomial basis on $\Delta^{N-1}$ (testing whether face-support symmetry is causally necessary vs. any rank-3 residual subspace), and (c) vertex specialists related by orthogonal vs. oblique `GL(d)` hidden-layer gauges (`S261 Arm 4` Procrustes obstruction).
- **Kill-Gate:** If an unstructured matched-parameter rank-3 residual matches or beats Nimbus's $e_r(w)$ NLL/ECE across all $r$-faces (especially boundary $(r-1)$-faces), then the claimed combinatorial Bézier-face geometry reduces purely to low-rank simplex residualization.

### Proposal 3 (`EXP-RH-STEPANOV-DET-TOY`): Exact-$\mathbb{Q}$ / Pure-`Init` Lean `4.36.0` Toy Model of the RH CoT's Weil Self-Pairing & Amplification Threshold
- **Mechanism Tested:** Isolate the Stage-B Stepanov/Weil operator from the RH CoT without infinite-dimensional adelic machinery: build a finite-truncated explicit-formula quadratic form $W_M(f) = \sum_{j=1}^M \operatorname{Re}\widehat{f}(\rho_j) \ge 0$ evaluated on two-interval step test functions $f_c = \mathbf{1}_A + c\,\mathbf{1}_B$ and power-amplified spectral moments $W_M^{(k)}(f_c)$ ($c \mapsto c^k$, mimicking $k = \sqrt{X}$-many lifting steps).
- **Controls & Kill-Gates:** Formalize the finite Gram/Hankel/Stepanov determinant positivity test via Bareiss Schur-complement elimination (`continuum` `ExactPsd` + `S261 Arm 4` `HankelRankLowerBound`) in Pure-`Init` Lean `4.36.0` + exact-$\mathbb{Q}$ Python. **Positive control:** All zeros on $\operatorname{Re}\rho = 1/2$ -> strictly PSD determinant for every amplification power $k$. **R5 sensitivity control:** Inject a single synthetic off-line conjugate pair $\sigma \pm i\gamma$ ($\sigma = 1/2 + \delta, \delta \in \{1/10, 1/20, 1/50\}$) and measure exact minimum amplification depth $k^*(\delta, M)$ where $\det < 0$ fires. **Kill condition:** Failure of $k^*(\delta, M)$ to obey the predicted $\Theta(\delta^{-1}\log M)$ / parameter-balance scaling falsifies the simplified amplification heuristic.

### Proposal 4 (`EXP-0212-NEURO-CYCLE-PSD`): Reproducible CPU-Only Audit of `NeuroStimEnv` Pre-Calculated PSDs & 3D-MIND Directed-Cycle Plasticity Metric
- **Mechanism Tested:** Two lightweight, zero-unpacking CPU analyses grounded in `/02-12/`:
  1. Stream the `8` `80 KB` `.npy` arrays directly from `neurostimenv-casestudy-data.zip/data/pre-calculated/` (zero `5.13 GB` extraction), compute exact band-power ratios (`delta/theta/alpha/beta/gamma`), Jensen–Shannon / KL divergence (`S263` `LogBounds`), and CI-separation margins between Healthy and MDD `hl23net` states, calibrated against $B=1000$ block-permutation nulls.
  2. Audit the 3D-MIND §3.5 cross-correlogram connection metric $R = (a_1 + a_2)/(c_1 + c_2)$ against `S263` `CycleRate.lean`'s Kolmogorov cycle affinity on synthetic 3-node spiking triads (comparing feedback-loop vs. post-training feedforward-reversed states from Fig. 3.36).
- **Kill-Gate:** If `healthy_avg_psd` vs. `mdd_avg_psd` confidence bands overlap across all canonical EEG bands (`delta–gamma`) or fail permutation significance ($p > 0.01$), flag weak baseline separability for the `NeuroStimEnv` bandit reward signal (directly informing sibling `@portal-tech-hilbnet`).

---

## 7. Artifact & Verification Provenance (`SOP-17`)

- **Synthesis File:** `$HOME/Projects/expedition/scratch/PORTALS_364_366_RH_FORMAL_0212.md`
- **Local Directory SHA-256 Pins (`$HOME/Documents/aletheia/02-12/`):**
  - `Mritunjay_princeton_0181D_15427.pdf`: `2d13ad724f8ae9dcf04a298288bb8f1f7ad9a6fbe5837fd9647a32ce237f1664`
  - `neurostimenv-casestudy-data.zip`: `e2d9b859955b1281358e4604353a692b2c017fbda85657c344d3161b6abc1f8`
- **Upstream Commit Pins Verified Live (`2026-12-02`):**
  - `anthropics/formal-math` `main`: `6bb031d7ecd6f25331359cd20e5d4333f389da9b` (`isp-hilbert-spaces` PR `#72`, source commit `9d13dac5ba`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`)
  - `arXiv:2611.33353v1` (24 Nov 2026) -> `abhi-iyer/nimbus` (public, pushed `2026-11-24T20:33:23Z`)
- **Interposition JSON Digests (`scratch/02_12_extracted/`):**
  - `interpose_rh_cot.json`: `ae94ab161eb6daae...` | `interpose_isp.json`: `0ba51b2d9f1dfcae...` | `interpose_nimbus.json`: `19e73ece339dd589...` | `interpose_0212_bio.json`: `c937f27163de42c8...`
