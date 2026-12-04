# External Portals Excavation Report — 4 Public GitHub Repositories

**Excavated UTC:** 2026-12-04T04:33Z–04:41Z  
**Protocol:** Read-only GitHub API excavation (SOP-9 branches & PRs, SOP-10 author portfolios, SOP-18 outbound links depth 1->2, SOP-19 Turn-0 domain-stripped interposition, SOP-23 upstream hooks, Laws 1–5).  
**Interposition Receipt:** [`EXT_INTERPOSE_REPOS.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/EXT_INTERPOSE_REPOS.json) (`aletheia.turn0_interpose.v1`, `6/7` pillars hit, `8` `EXACT_OPERATOR_VERIFIED` RAG hits).

---

## 1. Repository Ledger & Metadata (`SOP-9`, `SOP-18`)

| Repository | `isPrivate` | License | Primary Language | Stars / Forks | Branches (`SOP-9`) | PRs / Issues | Head Commit (UTC) | Key Outbound Links (`SOP-18`) |
|---|---|---|---|---|---|---|---|---|
| [`majhas/kc-maps`](https://github.com/majhas/kc-maps) | `false` | MIT (`NOASSERTION` on API due to inline 3rd-party notices in `LICENSE`) | Python (JAX / Flax / OpenMM / POT) | `6` / `1` | `main` only (`69f498ea`) | `0` PRs / `0` issues | `69f498e` (`2026-11-16`) | `arXiv:2611.12880`, HF `majhas/kc-maps`, `transferable-samplers/transferable-samplers` (`ffa71e65`), `osf.io/n8vz3/` |
| [`kolinhuang0427/open-math-results`](https://github.com/kolinhuang0427/open-math-results) | `false` | `null` (no `LICENSE` file) | Python + Lean `4.36.0` | `4` / `0` | `main` only (`20603890`) | `0` PRs / `0` issues | `2060389` (`2026-12-03`) | `arXiv:2302.00757v2` (`10.1090/conm/818/16373`), `arXiv:2312.07134v2`, `arXiv:2408.16616v2`, `arXiv:2610.00551v1`, `OEIS A284756`, `rbajaj5/a183068-supercongruence`, `kolinhuang0427/open-conjectures` |
| [`fl97inc/are-ufos-real`](https://github.com/fl97inc/are-ufos-real) | `false` | Apache-2.0 (+ MIT `THIRD_PARTY_NOTICES.md`) | Python (PyTorch) | `13` / `1` | `main` only (`e1ee009c`) | `0` PRs / `0` issues | `e1ee009` (`2026-11-05`) | `lila.ai`, `arXiv:2505.11581` (Kumar et al. 2025), `openai/grok` |
| [`frnsco/constellation`](https://github.com/frnsco/constellation) | `false` | `null` (no `LICENSE` file) | Python (PyTorch / Transformers) | `3` / `0` | `main` only (`cd559540`) | `0` PRs / `0` issues | `cd55954` (`2026-12-03`) | `arXiv:2405.07987` (Platonic Rep.), `hazyresearch.stanford.edu/blog/2026-11-25-platos-key`, `Qwen/Qwen3-8B`, `facebook/vjepa2-vitl-fpc64-256`, `mispeech/dasheng-0.6B` |

*(No non-`main` branches, open PRs, or open/closed issues exist in any of the 4 repositories as of `2026-12-04T04:34Z`.)*

---

## 2. Author Public Portfolio Scan (`SOP-10`, All Verified `private == false`)

1. **`majhas` (7 public repos):**
   - [`majhas/self-refining-dft`](https://github.com/majhas/self-refining-dft) (`27`★, Python, MIT, `arXiv:2506.01225`): Variational upper-bound KL minimization with asynchronous simultaneous DFT prediction and Boltzmann conformation sampling.
   - `majhas/hetGraphCL` (`0`★, Python), `majhas/majhas.github.io` (`1`★, HTML), plus forks `tex-diary`, `mldl-md-dynamics`, `DiffDock`.
2. **`kolinhuang0427` (2 public repos):**
   - [`kolinhuang0427/open-conjectures`](https://github.com/kolinhuang0427/open-conjectures) (`0`★, `license: null`): **18** falsifiable computational complexity conjectures targeting stepping stones toward $\mathsf{P} \neq \mathsf{NP}$ (`algebraic-gct`, `communication-krw`, `algorithmic-method`, `proof-complexity`, `rigidity-tensors`, `magnification-meta`, `non-relativizing`). **5 of these 18** (`algorithmic-method-small-field-prg-r1`, `communication-krw-strict-support-tree-r1`, `magnification-meta-nonadaptive-mkp-r2`, `proof-complexity-cpls-cheb-psd-r1`, `rigidity-tensors-disjointness-vol-r1`) already have full counterexamples + Lean 4 formalizations inside `kolinhuang0427/open-math-results`!
3. **`fl97inc` (4 public repos) & contributor `tsheppard-lila` (0 own public repos):**
   - [`fl97inc/lila_oer_manuscript`](https://github.com/fl97inc/lila_oer_manuscript) (`8`★, Python, MIT/CC-BY-4.0, `arXiv:2609.30133`): Lila Sciences reproducible figures/data for Ir/Ru-free Pd-oxide acidic OER catalysts (Jenewein et al., Gómez-Bombarelli group).
   - `fl97inc/flyte` (fork, AI workflow orchestration), `fl97inc/twilio-policy-repo` (HTML).
4. **`frnsco` (6 public repos):**
   - [`frnsco/OptimizedLenses`](https://github.com/frnsco/OptimizedLenses) (`0`★, Jupyter Notebook, HF `epicfz/OptimizedLenses`, `CC-BY-4.0`): Herded fast R-lenses (`J` Jacobians matching `stdlogits/rs-lenses` format) for `Qwen3-0.6B-Base` and `Qwen3-1.7B-Base` fitted on **100 greedy-herded DCLM docs** instead of 1,000 docs (`97.6%–97.9%` Top-10 Late, min cosine `>=0.9956`).
   - [`frnsco/pirlo`](https://github.com/frnsco/pirlo) (`0`★, Python): *CitationSkipper* MV3 Chrome extension using TF-IDF + MiniLM-L6-v2 ONNX + CrossRef BibTeX negotiation (29-case eval MRR `0.54`).
   - `frnsco/llm-technique-determinism` (`0`★, README stub), forks `ML-For-Beginners`, `twint`.

---

## 3. Per-Repo Deep Excavation (Stage A Own Terms + Stage B Domain-Stripped Primitives)

### 3.1 `majhas/kc-maps` — Kolmogorov-Chapman Maps (`arXiv:2611.12880`)
- **Stage A (Own Terms):** Trajectory-free learning of finite-lag transition kernels $q_\tau(z' \mid z)$ for underdamped Langevin molecular dynamics (tested on `AL2`, `AL4`, `AL6` alanine peptides with AMBER + GBSA-OBC potentials in JAX/OpenMM, `T_std = 0.01 ps`, `tau` up to `85 fs`). Trains without long reference MD rollouts by enforcing Chapman-Kolmogorov semigroup consistency ($L_{\mathrm{KC}}$), momentum-reversal detailed balance ($L_{\mathrm{DB}}$), and probability-flow ODE consistency ($L_{\mathrm{PF}}$).
- **Stage B (Domain-Stripped Mathematical Primitives):**
  1. **Semigroup + Time-Reversal + PF Objective Suite (`src/kcmaps/training/losses.py`):**
     - $L_{\mathrm{KC}}$: splits lag $\tau = \tau_1 + \tau_2$ via `Beta(2, 2)` draw (`split_lag`, exact difference $\tau - r\tau$ avoids drift), composes two transitions at EMA target parameters $\eta$, and minimizes one-sided capped NLL (`cap = 10.0`) with hot Maxwell source augmentation (`fraction = 0.75`, $T' \sim \mathcal{N}(500, 150^2)\text{ K}$).
     - $L_{\mathrm{DB}}$: generalized Metropolis-Hastings log-ratio $r = -\Delta H_{\mathrm{red}} + \log q(Rz \mid Rz') - \log q(z' \mid z)$ (`flip_momentum`) with exact `k2` pathwise gradient estimator differentiating through the frozen midpoint force point.
     - $L_{\mathrm{PF}}$: `jax.jvp` tangent of $z(\tau)$ along the reference probability flow vs exact Langevin PF velocity $\bigl(a p,\, F - \gamma(p + \nabla \log q)\bigr)$ under AdaNorm MSE.
  2. **Exact Constrained Equivariant Normalizing Flow (`models/kcm.py`, `models/ou.py`, `models/normalizing_flow.py`, `models/geometry.py`):**
     - **Clocked OU Preconditioner:** Closed-form underdamped OU Cholesky `(L_xx, L_px, L_pp)` (Taylor series below `gamma*tau < 0.1` preventing catastrophic cancellation) with $C^2$ saturating mechanical clock $s(\tau)$ (`identity=0.75 fs`, `transition=0.75 fs`) and torque-free ballistic midpoint force (`without_rotation`).
     - **Subspace-Constrained Coupling Blocks:** Rotates into N-CA-C body frame (`frame_from_source`), conditions on `spin_features` $\Lambda = \sum r_s \times p'$ (making momentum blocks triangular), and alternates:
       - Position lane: rank-1 Sherman-Morrison-Woodbury constrained affine step `constrained_affine_step` preserving center of mass.
       - Momentum lane: rank-6 orthogonal projector `rigid_constrained_affine_step` using $\log\det(A^T E^{-1} A) - \log\det(A^T A)$ preserving total and pinned angular momentum.
     - **Closed-Form 3×3 Angular-Momentum Transport Map $T$ (`geometry.py`):** Exact cofactor/adjugate $3\times 3$ solver mapping pinned source-lever angular momentum to current-position rigid angular momentum ($\det T = \det I_{\mathrm{mix}}(r_s, r_{\mathrm{out}}) / \det I_{\mathrm{out}}$, masked below `0.05`).
  3. **Samplers & Exact OT Evaluation (`samplers/mh.py`, `samplers/adaptive.py`, `samplers/energy_filter.py`, `evaluation/metrics.py`, `evaluation/kinetics.py`):**
     - Exact generalized MH (`Threefry2x32` stream isolation) + adaptive `1/16 fs` integer-tick halving-grid sampler with heat-bath $\chi^2_{3N-7}$ internal kinetic energy rescaling (`energy_filter.py`, accounting for rotational work $K_{\mathrm{rot}}(L, I_s) - K_{\mathrm{rot}}(L, I_{\mathrm{out}})$).
     - Exact Wasserstein-2 (`ot.emd2`) on energy, Ramachandran torus, and TICA + watershed core-set milestoning MFPTs/ACFs (`kinetics.py`).
- **SOP-23 Observations:** (1) `LICENSE` triggers GitHub `NOASSERTION` because third-party MIT notices are appended inline (splitting `THIRD_PARTY_NOTICES.md` restores clean MIT detection); (2) `constrained_affine_step` computes `jnp.log(a * b)` assuming strictly positive constraint weights (`m_i > 0`); (3) `geometry.py:_inv` divides by `_det(a)` before validity masking (`< 0.05`).

---

### 3.2 `kolinhuang0427/open-math-results` — Focus on `targets/cooper-2302.00757-conj11.2` + Siblings
- **Repository Census (Live Tree `2060389`, 4,446 items):**
  - **385 verified targets** in `targets/`: `307` paper/preprint targets, `73` OEIS targets, `5` `open-conjectures` complexity refutations.
  - **Artifacts across targets:** `385` `verify.py`, `334` `PROOF.md`, `51` `COUNTEREXAMPLE.md`, `298` `AUDIT.md`, `6` `CONTESTED.md` (`benfield-2407.20048-conj5.3`, `campbell-2509.16034-conj1`, `cassaigne-2602.21895-conjC4`, `oeis-A177259`, `oeis-A177260`, `oeis-A379459` — e.g., `A177259`/`A177260` ruled `false-alarm` against unverified external summary claim).
  - **Lean 4.36.0 Formalizations (`lean/OpenMath.lean` + `lean/OpenMath/*.lean`):** **63** theorem/refutation modules on `leanprover/lean4:v4.36.0` + `mathlib v4.36.0` (note `README.md` summary table still shows `36` non-dash Lean cells while `OpenMath.lean` imports all `63`).
  - **Lean Axiom & Hygiene Audit (`gh search code` + direct file inspection):**
    - **`0` code occurrences of `sorry`**, **`0` code occurrences of `native_decide`**, **`0` occurrences of `grind`** (all matches in `.lean` / `AUDIT.md` are `"zero sorry"` / `"zero native_decide"` comments).
    - Inspected modules (`Dris220208116Conj51`, `Li250512035Conj7`, `MagnificationMetaNonadaptiveMkpR2`, `OeisA100691`, `Ferrero251116335Conj18`, `Ziller231015628Conj62`, `RigidityTensorsDisjointnessVolR1`) explicitly run `#print axioms` and rely strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, or smaller constructive subsets where `Classical` is unused).
- **Deep Focus — `targets/cooper-2302.00757-conj11.2/`:**
  - **Exact Statement Fidelity:** Matches `arXiv:2302.00757v2` (Shaun Cooper, *Contemp. Math.* **818**, 2025, Section 11.1 Conj 11.2) verbatim for $T_{11}(n) = \mathrm{OEIS\ A284756}(n)$ defined by the four-term recurrence with $T_{11}(0)=1$:
    1. $T_{11}(3n) \equiv T_{11}(n) + 3n \pmod{3^2}$ for all $n \ge 1$ (trivially at $n=0$),
    2. $T_{11}(5n) \equiv T_{11}(n) \pmod{5^2} \iff 5 \mid n$ for all $n \ge 1$.
  - **Current Verification Status:** `"written proof, internally audited"` (`AUDIT.md` PASS, Gate 3 novelty receipts `watch-1,3,5,6` PASS; `verify.py` + independent `notes/check-check-1.py` exit `0` in `0.686s` + SymPy checks in `notes/audit-helper-cooper.md`). **No Lean 4 formalization exists yet (`—` in `README.md` row 17).**
  - **Stage B Proof Mechanism (Infinite Supercongruences $\to$ Finite Modular Forms + Sturm Certificate):**
    1. *Modular Parametrization:* $U_1(q) = \bigl(\sum_{j,k\in\mathbb{Z}} q^{j^2+jk+3k^2}\bigr)^2 \in M_2(\Gamma_0(11))$, $V_1(q) = \eta(q)^2\eta(q^{11})^2 \in S_2(\Gamma_0(11))$, $X_1 = V_1/U_1 \in q + q^2\mathbb{Z}[[q]]$ giving substitution injectivity $(\mathbb{Z}/m\mathbb{Z})[[X]] \hookrightarrow (\mathbb{Z}/m\mathbb{Z})[[q]]$.
    2. *Sturm-Bound Lifting ($p=3, 5$):* Applying $V_p: g(q)\mapsto g(q^p)$ maps homogenized identities into $M_{2d}(\Gamma_0(11p))$ where $B(k, 33)=4k$ and $B(k, 55)=6k$:
       - Mod $3$: $U_1 - V_1 = 1 + \frac{12}{5}\sum(\sigma_1(n)-11\sigma_1(n/11))q^n + \frac{3}{5}V_1 \equiv 1 \pmod 3 \implies T_{11}(n)\equiv 1 \pmod 3$.
       - Mod $9$: Weight-$30$ form $G_3 \in M_{30}(\Gamma_0(33))$ vanishes $\bmod\ 9$ past Sturm bound $B(30,33)=120$ (checked to $q^{130}$), yielding $F(X) - (1+X+X^2)F(X^3) \equiv \sum (kX^{3k}+X^{3k+1}-kX^{3k+2}) \pmod 3$.
       - Mod $5$ & $25$: Weight-$10$ form $G_{5,\text{luc}} \in M_{10}(\Gamma_0(55))$ (Sturm $60$, checked to $q^{80}$) proves $T_{11}(5k+r) \equiv T_{11}(r)T_{11}(k) \pmod 5$ (hence $5 \nmid T_{11}(k)$ always); $p$-adic Taylor expansion $X_1^5 = X_5 + 5\Delta_5$ + weight-$66$ form $G_5 \in M_{66}(\Gamma_0(55))$ (Sturm $396$, checked to $q^{400}$/`q^{405}`) yields $Z(X) \equiv P_5(X)Z(X^5) + 5R_{25}(X)Z(X^{25}) \pmod{25}$, isolating $[X^{5n}]$ as $T_{11}(n) + 5 r_{5(n\bmod 5)} T_{11}(\lfloor n/5\rfloor)$ with $r_{\{0,5,10,15,20\}} = (0,1,3,4,2)$.
- **SOP-23 Observations:** (1) `cooper-2302.00757-conj11.2` is prime for a **Lean 4.36.0 formalization** (`Cooper230200757Conj112.lean`, bridging Cooper Thm 3.1 / Sturm lemma to machine-checked polynomial & $q$-series arithmetic without `native_decide`/`sorry`); (2) minor docstring slip in `notes/check-check-1.md:11` attributing `\label{c11}` to Conj 11.2 instead of Conj 11.1 (caught in `AUDIT.md`); (3) repo lacks a `LICENSE` file and `README.md` lists 36 Lean modules vs 63 present in `lean/OpenMath.lean`.

---

### 3.3 `fl97inc/are-ufos-real` — Unified Factored Organizers (Law 2 Steelman & Methodology Audit)
- **Stage A (Law 2 Steelman):** Tests whether regularizing a 2-layer decoder-only transformer (`d=128`, `4` heads, `d_mlp=512`) trained on $\mathbb{Z}_{97}$ modular division (`50/50` split = `4,656` train / `4,656` val) with an auxiliary **Unified Factored Organizer (UFO)** accelerates generalization (`grokking` $\ge 99\%$ val accuracy).
- **Stage B (Domain-Stripped Mathematical Primitives):** Coupled bi-level optimization with a **rank-2 bottleneck ReLU autoencoder** ($\psi_\phi$: $d_{\mathrm{in}} \to H \to 2 \to H \to d_{\mathrm{sig}}$) over **per-group z-scored internal tensors**:
  - *Intercomponent:* standardizes each layer's activations (`512`-dim MLP or `20`-dim `=`-query attention probabilities) across the batch (`normalize_rows`), penalizing transformer with $\lambda\,\mathrm{MSE}$, and updates $\psi_\phi$ on the lowest $s(t)$-fraction of batch examples per layer ($s(t): 0.25 \to 0.10$ over `2,000` updates).
  - *Intracomponent:* standardizes each neuron/edge across the `512`-sample batch (`function_rows`), scatters the `512` responses into a sparse `9,312`-dim domain vector ($\mathbb{Z}_{97} \times \mathbb{Z}_{97}^*$) plus 2-dim layer one-hot, and updates $\psi_\phi$ on the lowest $s(t)$-fraction of minibatch pairs per component ($s(t): 0.50 \to 0.10$ over `30,000` updates). Mathematically, selective UFO updating is **least-trimmed-squares / self-paced manifold learning** that enforces a one-way attractor rather than fitting outliers.
- **Exact Quantitative Audit of `reference_results.csv` (`144` runs = `18` cells × `8` seeds):**

| `WD` | Family | Modality | Treatment | Grokked (`n=8`) | KM Median | Range (`*`=censored) |
|---|---|---|---|---|---|---|
| `0.03` | `—` | `—` | `baseline` | `8/8` | `98,000` | `79k..126k` |
| `0.03` | `intercomponent` | `attention` | `scheduled` | `8/8` | `13,000` (`7.5x`) | `8k..52k` |
| `0.03` | `intercomponent` | `attention` | `updates0` (frozen random AE) | `8/8` | `33,000` (`3.0x`) | `16k..64k` |
| `0.03` | `intercomponent` | `attention` | `updates1` (non-selective) | `8/8` | `41,000` (`2.4x`) | `19k..67k` |
| `0.03` | `intercomponent` | `mlp` | `scheduled` | `8/8` | `31,000` (`3.2x`) | `18k..64k` |
| `0.03` | `intercomponent` | `mlp` | `updates0` (frozen random AE) | `8/8` | `41,000` (`2.4x`) | `24k..66k` |
| `0.03` | `intercomponent` | `mlp` | `updates1` (non-selective) | `8/8` | `59,000` (`1.7x`) | `44k..84k` |
| `0.03` | `intracomponent` | `attention` | `scheduled` | `8/8` | `8,000` (`12.25x`) | `3k..81k` |
| `0.03` | `intracomponent` | `attention` | `updates0` (frozen random AE) | `1/8` | `None` (`>150k`) | `131k, 7×150k*` |
| `0.03` | `intracomponent` | `attention` | `updates1` (non-selective) | `8/8` | `38,000` (`2.6x`) | `16k..48k` |
| `0.03` | `intracomponent` | `mlp` | `scheduled` | `7/8` | `48,000` (`2.0x`) | `26k..70k, 150k*` |
| `0.03` | `intracomponent` | `mlp` | `updates0` (frozen random AE) | `8/8` | `92,000` (`1.07x`) | `58k..124k` |
| `0.03` | `intracomponent` | `mlp` | `updates1` (non-selective) | `8/8` | `79,000` (`1.24x`) | `54k..130k` |
| `0.0` | `—` | `—` | `baseline` | `8/8` | `1,255,000` | `559k..2,076k` |
| `0.0` | `intercomponent` | `attention` | `scheduled` | `8/8` | `16,000` (`78.4x`) | `11k..55k` |
| `0.0` | `intercomponent` | `mlp` | `scheduled` | `8/8` | `66,000` (`19.0x`) | `37k..1,467k` |
| `0.0` | `intracomponent` | `attention` | `scheduled` | `6/8` | `11,000` (`114.1x`) | `7k..74k, 2×4,000k*` |
| `0.0` | `intracomponent` | `mlp` | `scheduled` | **`1/8`** | **`None` (`>4M`)** | `68k, 7×4,000k*` |

- **Critical Reproducibility & Methodology Gaps Found:**
  1. **Missing `updates0`/`updates1` controls at `WD = 0.0` (`ufo/matrix.py:42-44`):** The headline `>100x` speedup claim (`1,255k -> 11k`, `114.1x`) omits both the frozen-random-AE (`updates0`) and non-selective (`updates1`) controls at `WD = 0.0`. Crucially, at `WD = 0.03`, **frozen random `updates0` outperforms trained non-selective `updates1` on both intercomponent modalities** (`33k` vs `41k` attention; `41k` vs `59k` MLP), proving that z-scored projection toward *any* fixed 2D random manifold already provides `2.4x–3.0x` speedup without learning domain regularities.
  2. **Non-convergence / censoring in `intracomponent` at `WD = 0.0`:** `intracomponent/mlp/scheduled` fails **`7/8` seeds** at 4M steps (worse than unregularized `baseline`'s `8/8`!), and `intracomponent/attention/scheduled` fails `2/8` seeds at 4M steps.
  3. **9,314-dim sparse scatter & remainder-batch asymmetry (`intracomponent_ufo.py`, `training.py:153`):** `IntracomponentAutoencoder` builds a `9,314`-dim vector where `94.5%` (`8,800/9,312`) of domain slots are hard zero, and `training.py:153` skips the `48`-sample epoch remainder batch (`4656 % 512`) for `IntracomponentUFO` (10% of steps unregularized) while `IntercomponentUFO` runs on it with 48-sample z-score statistics.
  4. **Missing linear rank-2 SVD/PCA ablation & Domain-1 code:** No comparison against a parameter-free linear rank-2 covariance/PCA bottleneck or nuclear-norm penalty; Domain-1 butterfly image-regression code and raw per-step CSV trajectories are absent; validation is quantized to `1,000`-step ticks (`3k` vs `4k` = `33%` step quantization).

---

### 3.4 `frnsco/constellation` — Zero-Training Cross-Modal Alignment (`SensoryChord_L0`)
- **Stage A (Own Terms):** Connects frozen pure-sensory foundation encoders with **zero language backbone** (`facebook/vjepa2-vitl-fpc64-256` video world model; `mispeech/dasheng-0.6B` audio SSL encoder) to a frozen text-only reasoning LLM (`Qwen/Qwen3-8B`, 36 layers) with `0` gradient steps, `0` LoRAs, and `< 1s` closed-form solve, enabling native multi-turn `<think>` reasoning.
- **Stage B (Domain-Stripped Linear Algebra & Logit-Polytope Operators, `constellation/bridge.py`, `hub.py`):**
  1. **Variance-Matched Closed-Form Ridge (`fit_ridge_bridge`):** Solves $(X_c^T X_c + \lambda I)^{-1} X_c^T Y_c$ (`lam=35` default, `lam=300` in ESC-50) mapping donor representations to Hub layer `L-3`, then rescales by $\sqrt{\|Y_c\|_F^2 / \|X_c W_{\text{raw}}\|_F^2}$ to keep predicted vectors on the Hub's exact `L-3` norm shell (`188.0 ms` MSR-VTT; `136.4 ms` AudioCaps; `264.6 ms` UCF101).
  2. **Softly Whitened Orthogonal Procrustes (`fit_whitened_procrustes_bridge`):** Computes $W = s \cdot C_A^{-\alpha/2} U V^T C_B^{+\alpha/2}$ via `eigh` + `svd` with spectral damping $\alpha = 0.35$, regularization $\gamma = 0.05 \cdot \overline{\lambda}$ (currently uncalled after commit `d3cf4a8` removed `Qwen2-Audio`, kept as library primitive).
  3. **`SensoryChord_L0` Bounce (`build_sensory_chords`):** Injects $\hat{h}_{L-3}$ at `L-3`, extracts `lm_head` logits `lg_all`, subtracts syntax/prompt reference mean `lg_mean`, masks to clean space-prefixed ASCII lowercase words (`len >= 3`) inside top-1500 `lg_all`, peels 3 stem-distinct (`w[:4]`) 6-token softmax mixtures ($T \in \{0.65, 0.80, 0.95\}$) + 1 top-8 plausibility anchor ($T=0.85$) in the Layer-0 token-embedding matrix `E_target`, and replaces `<<<CHORD_0>>>` in multi-turn chat (`hub.py`) with Qwen `"\n"` Token-0 attention-sink anchoring (`extract_lt_states`, `build_sensory_chords`).
- **Verified Benchmarks:** `MSR-VTT` (`1200` fit -> `100`-way R@5 `56.0%`, R@10 `74.0%`, MedR `4.5`, cos `+0.3137` vs Shuffled R@10 `12.0%`; Prose R@1 `33.3%`); `AudioCaps` (`1200` fit -> R@5 `58.0%`, R@10 `78.0%`, MedR `4.0`, cos `+0.4288`; Unguided Prose R@1 `50.0%`); `UCF101-10` (`96.0%` Top-1, `74.7%` 10-shot, Prose `80.0%`).
- **SOP-23 Observations:** (1) Missing `LICENSE` (`null`); (2) `build_sensory_chords` runs `_project_tail` one sample at a time (trivially batchable) and restricts `clean_mask` to ASCII lowercase English words (`s.isascii() and s.isalpha() and s.islower()`), breaking non-English or mathematical symbol hubs; (3) `hub.py:_generate_from_messages` does not inject a `"\n"` attention-sink token when `apply_chat_template` is used (unlike `extract_lt_states`), and `run_open_audio_test.py` retains stale `AST` docstring/summary labels (`OG_Ridge_AST`) after defaulting to `mispeech/dasheng-0.6B`.

---

## 4. Turn-0 Interposition Results (`SOP-19` / `EXT_INTERPOSE_REPOS.json`) & Priority Transfer / `SOP-23` Roadmap

### 4.1 Pillar Matrix (`6 / 7` Hit)
- **Architecture & Silicon (Score `6`):** `track-s164-fourier-mux-holosphere-v5`, `track-s126-holoemit-lean436-ptx-avx512`, `track-s189-silisphere-v5`, `track-s156b-bias-monarch2-fwht-head` — matched `hadamard`/`walsh`/`spectral`/`kernel` (`RigidityTensorsDisjointnessVolR1`) and `woodbury`/`recurrence` (`kc-maps` rank-1/6 Sherman-Morrison-Woodbury + Cooper 4-term recurrence).
- **Optimization & Quantization (Score `5`):** `track-s77`, `track-s31`, `track-s67`, `track-s175d` — matched `whitened`/`preconditioner`, `polytope`, `metropolis-hastings`.
- **Pure Math & Formal Proofs (Score `5`):** `track-s204-gemma4-farkas`, `track-s21h`, `track-s21d`, `track-s105` — matched `lean 4`, `native_decide`, `rigidity`, `polytope`, `closed-form`.
- **Physical & Manufacturing Systems (Score `2`):** `track-s21h`, `track-s21d`, `track-s20a`, `track-s37` — matched `equilibrium`, `hamiltonian` (`kc-maps` `reduced_hamiltonian` & Langevin detailed balance).
- **Historical & Foundational Corpora (Score `1`):** `Foundation-0/bayt-al-hikma`, `track-s138`, `portal:P193` — matched `recurrence`.
- **Verification, Governance & Swarm (Score `1`):** `track-s160`, `track-s168`, `track-s201`, `track-s147` — matched `counterexamples`.
- **Bio & Connectome (`0` hit — checked):** No direct molecular/neural connectome code inside the 4 repos; candidate transfer exists (unverified) from `constellation` closed-form Ridge/Procrustes to `Track S20c` non-linguistic biosignals and from `kc-maps` Chapman-Kolmogorov SDE kernels to continuous-time neural dynamics.

### 4.2 Top `EXACT_OPERATOR_VERIFIED` RAG Hits
1. `track:track-s164-fourier-mux-holosphere-v5` (`rrf=4/33`, `ppr=3149/500000`) — Finite-$N$ `FWHT_256` / `Monarch-3` vs `constellation` whitened Procrustes & `RigidityTensors` Walsh-Hadamard eigenbasis!
2. `repo:Foundation-0/ramanujan` (`rrf=145/1302`, `ppr=4761/1000000`) — Exact modular forms / $\eta$-quotients / supercongruence Sturm certificates directly intersecting `cooper-2302.00757-conj11.2`.
3. `track:track-s156-structured-nondiag-fwht-head` (`rrf=1/9`, `ppr=5221/1000000`) & `track:track-s117-holosphere-chunk32-bwd-and-h256` (`rrf=4/37`) — Low-cost non-diagonal preconditioners (`constellation` $\alpha=0.35, \gamma=0.05$ spectral whitening; `frnsco/OptimizedLenses` 100-doc greedy herded R-lenses).

### 4.3 Prioritized Action & `SOP-23` Upstream Backlog
1. **[P0 — Formalization / `SOP-23`] Formalize `cooper-2302.00757-conj11.2` in Lean `4.36.0` (`Foundation-0/ramanujan` $\leftrightarrow$ `kolinhuang0427/open-math-results`):** Close the missing Lean 4 gap for `README.md` row #17 (`Cooper230200757Conj112.lean`) using exact polynomial arithmetic + $q$-series truncation certificates up to Sturm bounds $120$ ($\Gamma_0(33)$) and $396$ ($\Gamma_0(55)$) with zero `sorry`/zero `native_decide`. Also cross-index `open-math-results`'s 5 refuted `open-conjectures` modules with `Foundation-0/math0`.
2. **[P1 — Exact Operator Transfer] `constellation` Spectrally Whitened Procrustes + `SensoryChord_L0` + `OptimizedLenses`:** Test closed-form $\alpha=0.35,\gamma=0.05$ whitened Procrustes and 100-doc greedy-herded Jacobian/ridge lenses as zero-backprop cross-backbone / biosignal (`Track S20c`) adapters; upstream `constellation` fixes (`LICENSE`, batched `_project_tail`, non-stale `AST` labels in `run_open_audio_test.py`).
3. **[P1 — Law 2 Empirical Control] `are-ufos-real` Missing Controls & Linear Rank-2 Baseline:** Run `updates0` (frozen random AE) and `updates1` at `WD = 0.0`, plus a linear rank-2 SVD/PCA control at both `WD = 0.0` and `0.03`, to separate z-scored 2D-subspace rank compression from learned selective manifold organization.
4. **[P2 — Exact Geometric Transport & `SOP-23`] `kc-maps` Constrained Couplings & Packaging:** Import the exact rank-1/6 Sherman-Morrison-Woodbury affine log-det + closed-form $3\times 3$ cofactor angular-momentum transport operator into continuous-time/physical studies (`OptiFab` / Langevin benchmarks), and optionally submit a tiny `LICENSE` / `THIRD_PARTY_NOTICES.md` split PR so `majhas/kc-maps` resolves cleanly as `MIT` on GitHub.
