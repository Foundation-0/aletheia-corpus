# Portal Excavation, SOP-27 Why-Peel & Cross-Domain Convergence: OffPolicy Inc. (`ai-in-neuro` & `sysneurobench`) (`LPI-319`)

## 1. Excavation Receipt, Branch/PR Audit & Author-Graph (`SOP-9/10/18`)

- **Primary Essay:** `https://offpolicyinc.com/work/ai-in-neuro/` (*LLMs in Systems Neuroscience*, Peter Wang & Nico Christie, Dec 23, 2026; `97,132 B` HTML, `358 L` extracted text, `28` numbered peer-reviewed citations).
- **Primary Repo:** `https://github.com/offpolicyinc/sysneurobench` (commit `91b027b652853dfc5d10e20e34c63798a8f7abf8`, pushed `2026-12-23T22:56:33Z`, `1` branch `main`, `4` commits all by `pwang724`, `0` open/closed PRs, `0` issues, `2` stars, `2` forks, `42` archived frontier LLM runs across `7` models x `3` seeds x `2` tasks; temp clone `/tmp/portal_sysneurobench` audited in full and cleanly deleted).
- **Author-Graph (`SOP-10`, full link DAG in `outbound_links_dag.md`):**
  - Org `offpolicyinc` exposes `9` public repos (`sysneurobench`, `fly-circuit-exploration`, `xbench`, `gamecraftgg`, `deep-sports-analysis`, `fruitless`, `wc3env`, `NotoriousData`, `dragonslayer`).
  - Depth-2 scan of `offpolicyinc.com` uncovered two directly adjacent sibling studies: `/work/fast-weights/` (*Fast-weight continual learning in a fly*, 4-neuron home-navigation synaptic fast weights) and `/work/theory-of-mind-circuit/` (*Mech Interping Theory of Mind* in Qwen 3.8-27B, KV rows on sentence-ending periods). Personal repos: `pwang724/SpreadsheetBench`; `nicochristie` (Udacity CarND Kalman/PID tooling).
- **Turn-0 `portal_ingest_interpose.py` Audit (`epistemic_rag.sqlite`):** Hit 3 pillars cleanly: `verification_swarm` (score `2`: `verifier`, `harbor` -> `Aletheia` / Track S160 / S168 / S201), `bio_connectome` (score `1`: `spike` -> Track S102/S162 MaleCNS connectome), and `opt_quant` (score `1`: `anisotropic` -> SiliQuant / ellipsoid affine whitening).

---

## 2. Domain-Stripped Audit: Harness Architecture & Empirical Results (`SOP-19`)

### 2.1 Author Process & Verification Harness (Domain-Stripped Bare Form)
1. **Strict Dual-Container Privilege Separation (`task.toml:17-27`, `tests/Dockerfile:20-34`, `02-2p-to-em-alignment/tests/grade.py:149-306`):**
   - Agent runs in a network-locked Harbor 1.4 / Modal sandbox (`user="agent"`, `uid=1000`, outbound TLS restricted strictly to provider inference allowlists in `run_harbor.py:29-55`, `web_search` disabled, `7,200 s` cap).
   - Verifier runs in a **separate `no-network` container** (`environment_mode="separate"`, `user="root"`, `0700` private masks/GT). Before running untrusted code, `grade.py` locks `/app/submission` read-only (`0555`/`0444`, rejecting external symlinks), drops privileges to `agent`, runs `predict.py` inside isolated 1-volume tempdirs under randomized opaque stems (`rec_<hex>.npz` / `vol_<hex>.npz`), kills lingering `agent` processes (`pkill -9 -U agent`), wipes `/tmp`, `/var/tmp`, `/dev/shm`, `[REDACTED_SECRET:unix_home_path]`, and reads JSON with `O_NOFOLLOW | O_NONBLOCK`.
2. **Hard-Zeroing Counterfactual Equivariance & Decoy Gates:**
   - *Task 1 (`01-pixels-to-spikes/tests/grade.py:168-259, 394-457`):* 2 active neighbor-soma spatial decoys (`orig_vs_decoy_self_corr < 0.70`, `>= 10` combined decoy spikes) + 10-block temporal derangement (`unshuffled_self_corr < 0.35`, `permuted_equivariance_corr >= 0.25`). Failing ANY gate zeroes `final_score` (catching `Suite2p 1.1` OOB and Step-5 ablation!).
   - *Task 2 (`02-2p-to-em-alignment/tests/grade.py:67-146, 560-614`):* centered `300 um` spherical masking (hiding cube-border orientation hints) + exact `120 deg` proper octahedral rotation (`det = +1`) + ID relabeling (`equiv_agree >= 0.50`) + fixed-point-free coordinate derangement (`scr_diff_frac >= 0.75`). Failing ANY gate zeroes `reward`.
3. **Physical Floor-to-Ceiling Normalized Slice-Geomean Scoring:** Linearly scales `exp(mean(log(slice + 0.05))) - 0.05` across balanced difficulty slices from starter `nop` floor (`0.2046` / `0.0000`) to cheating physical ceiling (`0.8568` photon noise / `0.9372` 5-fold true spline), backed by a modular 5-step reference with leave-one-out physical ablations and a `4 x 5` / `5 x 4` published SOTA matrix.
4. **Headless Subscription Multi-Model Runner (`agy_sub_agent.py:1-171`):** Clean Harbor wrapper unpacking Linux `~/.gemini/antigravity-cli` OAuth secrets for `agy --output-format stream-json` with ATIF step, cached-token, and wall-clock accounting across 7 frontier models (`3` independent trials each).

### 2.2 Empirical Scorecard Summary (7 Models x 3 Trials, Medium Effort)
- **Task 1 (`Pixels -> Spikes`, `3` labeled cells -> `16` unseen mice across `5` sensors):** `Gemini Neon` led 3-trial mean (**`0.8812 +/- 0.026`**, `0.9002` best, `19.5 m`), followed by `Carbon` (`0.8639`, `0.9157` best), `Astra 6.2` (`0.8521`, `7.9 m`), `Opus 5.6` (`0.8516`, **best single run `0.9543`** beating the `0.9183` reference!), `Astra 6.3` (`0.8502`, **`5.3 m`**), `Fable 5.2` (`0.7603`), `Opus 5.5` (`0.5790`, 1 timeout). All beat pretrained deep toolkits (`CASCADE 0.63`, `ENS2 0.66`, `C-SPIKES 0.66`) and tuned `Suite2p + OASIS` (`0.83`).
- **Task 2 (`Living 2P -> Raw 0.256 um EM`, ZERO training labels -> `4` unseen spheres, `4,177` neurons):** `Opus 5.6` led (**`0.8677 +/- 0.030`**, `0.8980` best, `3/3` beating `0.8074` reference), followed by `Astra 6.2` (`0.8212`, **best single run `0.9023`**), `Astra 6.3` (`0.8136`, **`8.6 m`**, `12/12` spheres aligned), `Carbon` (`0.5140`, `0.8687` best), `Opus 5.5` (`0.5006`), `Fable 5.2` (`0.4207`), and `Gemini Neon` (**`0.1791`**, `0.2584` best). Off-the-shelf `ICP`, `CPD`, `SimpleITK`, and `ANTsPy SyN` ALL scored **`0.0000`**.

---

## 3. SOP-27 Recursive "Why?" Peel (T1-T4 False-Bedrock Sieve)

### Surprise 1: Why Pretrained "Universal" Deep Networks (`0.63-0.66`) Lost to 3-Cell LLM Code (`0.88-0.95`) on Task 1
- **L0 (Surface):** Custom LLM scripts trained on 3 neurons crushed pretrained neuroscience neural networks (`CASCADE`, `ENS2`, `C-SPIKES`) across 16 unseen mice and 2 unseen sensors (`XCaMP-Gf`, `jGCaMP7f`).
- **L1 (Ablation Localization):** The `4 x 5` SOTA matrix (`01-pixels-to-spikes/logs/summary.md`) proves `~89%` of the gap sits in **spike inference** (`Suite2p + OASIS 0.83 -> Suite2p + blind reference 0.91`), not ROI extraction (`0.83 -> 0.85`).
- **L2 (T2 Gauge-Violation Mechanism):** Pretrained deep models condition on fixed `% dF/F_0` spike amplitude. When baseline fluorescence `F_0` shifts `2-3x` across preparations, fixed `% dF/F_0` breaks **multiplicative-affine photon-gain invariance** (`F(t) -> a F(t) + b`). Direct controlled proof: **`Opus 5.6` trial `A6treLD`** (`06-astra-and-opus-runs.md:54`) independently dropped from `0.9543` to `0.7067` solely by re-introducing fixed `% dF/F_0` (`DFF * F0 / sd`)!
- **L3 -> Bedrock:** Static offline checkpoints (`[D2]` in our Socratic Seminar!) cannot amortize unknown per-preparation biophysical gauges (`F_0`, `tau_r`, `tau_d`, Hill saturation). Self-calibrating shot-noise z-normalization + per-cell isolated-flash fitting (`Neon #1 = 0.9002`, `solution/predict.py:633`) or 2,048-frame FiLM context adaptation (`Opus 5.6 #1 = 0.9543`) **re-estimate the coordinate gauge at test time on each recording**.

### Surprise 2: Why `Gemini Neon` Was `#1` (`0.8812`) on Task 1 Yet `#7` (`0.1791`) on Task 2
- **L0 (Surface):** On Task 2, every model wrote 3D FFT, `O(3)`, B-spline, and Hungarian code, yet `Opus 5.6`/`Astra` hit `0.81-0.87` while `Neon` hit `0.18`.
- **L1 (Direct Forensic Trace Audit, `02-neon-medium-runs.md:19-23`):** Two concrete failures, NOT coding weakness:
  1. **Anisotropic Metric Blindness (`3.8 um` Isotropic Snap Catch-22):** `Neon #1` (`8Gzq7iv`) detected EM centroids accurately (`1.29 um` median error on `80%` of cells) and landed `53.2%` within `4.0 um`, yet refused to snap past `3.8 um`, ignoring the **`4-5 um` axial 2P PSF blur along rotated optical `Z` vs `0.5 um` lateral `XY`**. Raising ONE parameter (`3.8 -> 9.0 um`) jumped `8Gzq7iv` on `test_01` from **`52.5% -> 80.6%`** (`median_err` `3.54 -> 1.40 um`)! Top runs (`Opus 5.6 #1`, `Astra 6.3 #1`) explicitly estimated the rotated optical-Z covariance axis and subtracted section-staining stripes.
  2. **Missing Synthetic Perturbation Self-Tests (Zero-Label Verification Deficit):** On `test_02` (`[1.039, 0.902, 0.802]` = `1.30x` uneven stretch), `8Gzq7iv`'s top-`1.5%` threshold kept `2,444/2,499` bright `< 24 um` nuclei alongside only `55` vessels, and refined affine stretch directly at `3.0 um` blur instead of coarse-to-fine `14 -> 6 -> 2.6 um` (`0.0%` collapse). `Opus 5.6` and `Astra` invented **synthetic distortion controls** (artificially rotating, mirror-flipping, and stretching `sample_01.npz`) BEFORE submitting, exposing attraction-basin collapse without needing ground-truth labels!
- **L3 -> Bedrock:** On zero-label inverse problems, **coding capacity saturates; winning requires (i) synthetic group-equivariant self-verification (`O(3) x Anisotropic Stretch`) and (ii) matching the inference metric to the physical nuisance covariance (`Sigma_PSF`)**.

---

## 4. Rigorous 4-Step Bare-Form Convergences (ZERO Lexical Smuggling, Law 5)

### 4.1 Convergences with Our ML Stack

1. **ML-1 (`O(d)` Disconnected Chirality Wall: `Strike 3b` <-> `Task 2 Step 2a`):**
   - *Portal:* `02-2p-to-em-alignment/solution/predict.py:58-84, 304` searches both `det = +1` (`SO(3)`) and `det = -1` reflections (`8,192` poses); ablating reflections (`Step 2a`) crashes score from `0.81 -> 0.18` (`0.00` gated).
   - *Ours:* `scratch/sprint_dec24/strike3b_chirality_and_eq/SUMMARY_STRIKE3B_CHIRALITY.md:1-3` & `verify_chirality_obstruction.py` prove `S_5` cannot embed in `SO(4)` because odd permutations require `det = -1` (`pi_0(O(d)) = Z_2`), and cold gradient flow inside `O(4)` mis-predicts `51..61` token signs (`0/3` cold convergence).
   - *Exact Bare Isomorphism:* Continuous gradient optimization inside a single connected component of `O(d)` cannot cross `det = +1 <-> -1`; both 3D EM registration and non-abelian group tracking require either explicit discrete parity-branching (`det in {+1, -1}`) or lifting into `SO(d+1)`!

2. **ML-2 (Anisotropic Nuisance Whitening & Gain Invariance: `Strike 1/1b` + `Schur-EIG SEIG-2/3` <-> `Task 1 GLS/dF/F0` + `Task 2 Sigma_PSF`):**
   - *Portal:* Task 1 `solution/predict.py:308, 553` (GLS unmixing of touching neighbor dendrites + shot-noise z-whitening fixing the `0.9543 -> 0.7067` `% dF/F_0` scaling break); Task 2 `03-astra-opus-carbon-runs.md:20-26` (Mahalanobis optical-Z covariance matching + section-stripe rank-1 subtraction).
   - *Ours:* `scratch/sprint_dec24/braid_schur_eig/verify_schur_eig_braid.py` (`SEIG-2`: nuisance-whitened `(Sigma_{X|Y} + sig^2 I)^{-1}` achieves `500.75x - 8,000.8x` SNR gain over isotropic/unwhitened target projection; `SEIG-3`: exact `O(d)` invariance vs `diag(1, 2)` anisotropic scaling break) and `scratch/sprint_dec24/strike1_ridge_rls/STAGE1_VERDICT.json` (`100% vs 2.7%` correlated-nuisance recall; `lam > 0` anisotropic scale shift `0.0049 -> 0.480`).
   - *Exact Transferable Check:* Task 1's `% dF/F_0` collapse (`CASCADE/ENS2/C-SPIKES/A6treLD`) is a physical instance of anisotropic scale-gauge breaking. Directly applying our `O(d^2)` **Continuous Answer-Directed Schur-EIG (`SEIG-1..5`)** operationalizes Wang & Christie's closing wet-lab prescription: selecting which neuron to pipette-patch or which 3D fiducial landmark to annotate next to maximize `I(Warp/Kinetics; Label | H)` while whitening `4.4x` glial/brightness nuisance!

3. **ML-3 (Test-Time Per-Instance Gauge Calibration vs. Static Checkpoints: `Socratic Seminar` + `weft#527` Act 5/6 <-> `Task 1` Blind Adaptation):**
   - *Portal:* `ai-in-neuro` essay lines 14, 152-154 & `01-pixels-to-spikes/solution/predict.py:633`: per-cell blind kinetics estimation (`Neon #1 = 0.9002`) and 2,048-frame FiLM context conditioning (`Opus 5.6 #1 = 0.9543`) beat frozen cross-lab networks (`0.63-0.66`) by calibrating each recording's latent gauge at inference time.
   - *Ours:* `scratch/morning_wave_dec24/SOCRATIC_SEMINAR_SYNTHESIS.md` §3-4 (breaking `[D2]` frozen weights) and `SOP27_WHY_PEEL_ACT5_WEFT527.md` (per-document Pitman-Yor adaptation beating static `Static_2048` by `+0.50 BPB`). Plus sibling depth-2 portals `/work/fast-weights/` (`fly-circuit-exploration`) and `/work/theory-of-mind-circuit/` align with Strike 1 fast weights and `transverse-interp` (queued for separate audit).

### 4.2 Convergences with Our Research, Proof & Agent Systems (`Aletheia`, `Verge`, `Kaizen Hybrid A+B`)

1. **SYS-1 (Hard-Zeroing Counterfactual Verifier Sandbox -> Upgrade `Aletheia` / `Verge` / `SOP-29`):**
   - *Portal:* `02-2p-to-em-alignment/tests/grade.py:149-306, 560-614` (`separate` `no-network` container, `0555` read-only `/app/submission`, `purge_agent_scratch`, `O_NOFOLLOW` JSON, isolated 1-volume opaque stems `vol_<hex>.npz`, hard-zeroing `120 deg` rotation + coordinate-derangement gates) and `01-pixels-to-spikes/tests/grade.py:394-457` (dual spatial decoys + 10-block temporal derangement).
   - *Ours:* `verge/docs/PREREGISTRATION.md`, `strike3_orthogonal_primitives/bayes.py:63-91` (Astra's `100%` target-reversal & `0` sham-shift gate), `strike1_ridge_rls/language.py:39-52` (432/432 bit-exact prefix causality), `SOP-29` quarterly planted-win audit.
   - *Direct Upgrade to Steal:* Adopt SysNeuroBench's **opaque-stem isolated verifier subprocess + hard-zeroing equivariance/decoy suite** (e.g., alpha-renaming, temporal block derangement, orthogonal sensor rotation) AND its **`[nop_floor, cheating_physical_ceiling] -> [0, 1]` smoothed slice-geomean** (`eps = 0.05`) across all `weft`/`strike1..3` ML benchmarks!

2. **SYS-2 (Zero-Label Synthetic Perturbation Self-Testing -> Upgrade `Aletheia` Agent Profiles & `Kaizen`):**
   - *Portal:* `02-neon-medium-runs.md:19-23` & `03-astra-opus-carbon-runs.md`: the entire `0.18 -> 0.87` gap on Task 2 came from `Opus 5.6` and `Astra` generating synthetic distorted ground truth (`O(3)` rotations + mirror flips + `1.30x` uneven stretch) on the unlabeled sample BEFORE submitting!
   - *Ours:* Directly reinforces Aletheia's `planted_faults` discipline (`verge/tests/test_verge_independent.py`) AND reveals a concrete **blind spot of Neon-class agents**: trusting analytical heuristics + conservative cutoffs (`3.8 um`) without first running adversarial synthetic distortion recovery tests! Adding a mandatory **"Zero-Label Synthetic Perturbation Self-Test"** rule to our Aletheia/Verge agent profiles closes this failure mode permanently.

3. **SYS-3 (`agy_sub_agent.py` Harbor/ATIF Adapter + Mutual Transfer Back to `sysneurobench`):**
   - *Steal for Aletheia/Kaizen:* `01-pixels-to-spikes/agy_sub_agent.py:1-171` gives a clean, reproducible Harbor wrapper for headless `agy --output-format stream-json` + ATIF step/cached-token accounting (`model_pareto_db.json` calibration across 7 models x 3 trials!).
   - *Offer Back to OffPolicy:* (a) **Answer-Directed Schur-EIG (`SEIG-1..5`)** for active pipette/fiducial selection in wet-lab calibration splits; (b) **Zero-Mathlib Lean 4 PSD Correlation Certificates (`quotient-lp-bounds#29`, `PsdCorrCompletion`)** for certifying stitched multi-plane functional connectivity matrices; (c) **automated verifier-bug planted-fault tests** for `grade.py` itself!

---

## 5. Explicit Metaphor Kills (Strict Law-5 Rejections)

1. **KILL: "2P Calcium Deconvolution == `weft` BPE / `PY-Gauge` Tokenization."** False: continuous biophysical impulse deconvolution with Poisson shot noise & Hill saturation shares NO operator with discrete lossless MTF symbol coding; only the meta-phenomenon of per-instance non-stationary calibration overlaps.
2. **KILL: "3D 2P-to-EM Registration == `transverse-interp` Weight-Cloud Alignment."** False as an operator: physical `R^3` vascular Thin-Plate-Spline warps on `1184^3` voxels do NOT transfer to `R^{4096}` neural-network weight/activation polytopes (`transverse-interp` connects only via anisotropic nuisance whitening `SEIG-2` and OffPolicy's separate `/work/theory-of-mind-circuit/` study).
3. **KILL: "`Suite2p` Annulus == `Window-512` Attention."** False: spatial averaging over touching dendrites vs 1D temporal causal truncation are disjoint operators.
4. **KILL: "Task 2 Hungarian Assignment == `HallGrassmannian #28`."** False: Kuhn (1955) `N0` minimum-weight bipartite assignment is unrelated to rank-`r` Grassmannian nuclear-norm obstructions.
5. **KILL: "Neon `0.18` on Task 2 proves geometric inability."** False: `02-neon-medium-runs.md:21` proves `8Gzq7iv` achieved `1.29 um` centroid error on `80%` of neurons and jumped `52.5% -> 80.6%` from changing one snap radius (`3.8 -> 9.0 um`); the root cause was absent synthetic perturbation self-tests.

---

## 6. Top 5 Actionable Transfers & `frontier_portals.md` Sync Block

1. **Aletheia/Verge Harness:** Add `[nop_floor, physical_ceiling] -> [0, 1]` smoothed slice-geomean (`eps = 0.05`) + isolated read-only opaque-stem counterfactual verifier gates (spatial/temporal/rotational/alpha-renaming hard-zeroing checks) to `SOP-29` ML benchmarks.
2. **Aletheia Agent Profile Rule:** Mandate **Zero-Label Synthetic Perturbation Self-Tests** (artificial rotation/flip/anisotropic stretch/noise recovery) whenever solving unlabeled inverse/optimization tasks (directly curing the Neon `0.18` Task 2 trap!).
3. **Kaizen / Pareto Harness:** Port `agy_sub_agent.py`'s ATIF step + cached-token + wall-clock accounting into our quarterly `SOP-29` 7-model benchmark calibration.
4. **Stage-2 Scientific Outreach (`SEIG-1..5` + `quotient-lp-bounds#29`):** Package `Continuous Answer-Directed Schur-EIG` for minimal wet-lab calibration split design (active cell/fiducial selection under `4.4x` distractor nuisance) and `PsdCorrCompletion` for multi-plane neural correlation validation.
5. **Queue Depth-2 Sibling Audits:** Schedule targeted follow-up reads of `offpolicyinc/fly-circuit-exploration` (`/work/fast-weights/`) against Strike 1 and `offpolicyinc/theory-of-mind` (`/work/theory-of-mind-circuit/`) against `transverse-interp`.

### Ready-to-Paste `cartography/frontier_portals.md` Entry (10 lines)
```markdown
### Portal 801 (`LPI-319`: OffPolicy Inc. `ai-in-neuro` + `offpolicyinc/sysneurobench`, `2026-12-24`, `#8197`, Strict `PRIV=0`)
- **`DONE` (`scratch/sprint_dec24/portal_offpolicy_sysneurobench/OFFPOLICY_SYSNEUROBENCH_CONVERGENCE.md`):**
  - Excavated `https://offpolicyinc.com/work/ai-in-neuro/` (`358 L`, 28 DOIs, Peter Wang & Nico Christie) and `offpolicyinc/sysneurobench@91b027b` (`1` branch `main`, `4` commits, `0` PRs/issues, `42` archived runs across 7 frontier LLMs on 2 Harbor+Modal systems-neuroscience tasks); author-graph (`9` org repos + sibling `/work/fast-weights/` & `/work/theory-of-mind-circuit/`).
  - **Empirical Why-Peel:** Task 1 (`Pixels->Spikes`, Neon `#1 0.881`, Opus 5.6 best `0.954` vs pretrained deep SOTA `0.63-0.66`): fixed `% dF/F_0` breaks multiplicative photon-gain gauge (`A6treLD` crash `0.954->0.707`), cured by per-recording test-time calibration. Task 2 (`2P->EM`, zero-label, Opus 5.6 `#1 0.868`, Astra `0.814-0.821`, Neon `0.179`, off-the-shelf `0.000`): Neon hit `1.29 um` centroids yet failed via isotropic `3.8 um` snap (`3.8->9.0 um` jumps `52.5%->80.6%`) + missing synthetic stretch/flip self-tests.
  - **ML Convergences (Law-5 audited, 5 metaphors killed):** (1) `O(d)` disconnected chirality `det=+-1` (`Strike 3b` `S_5 not subset SO(4)` <-> Task 2 `Step 2a` `0.81->0.18`); (2) Anisotropic nuisance whitening (`Strike 1` + `SEIG-2/3` `500x-8000x` <-> Task 1 GLS/`F_0` gauge + Task 2 optical-Z `Sigma_PSF`); (3) Per-instance test-time calibration (`Socratic Seminar [D2]` + `weft#527` <-> Task 1 blind kinetics).
  - **Aletheia/Verge/Kaizen Transfers:** Steal (1) separate `no-network` opaque-stem verifier + hard-zeroing counterfactual equivariance/decoy gates + `[floor, ceiling]` slice-geomean; (2) mandatory Zero-Label Synthetic Perturbation Self-Test rule; (3) `agy_sub_agent.py` ATIF token/step accounting. Offer back `SEIG-1..5` active wet-lab calibration design + `quotient-lp-bounds#29` PSD correlation certificates.
```
