# `PRIOR_ART_AND_GAP_AUDIT_Q129` — Full-Text/Abstract Prior-Art & Honest Novelty Gap Audit (`Track S261 / EXP-Q129`)

- **Track / Experiment:** `Track S261` / `EXP-Q129` (*Transverse Defect Tomography for Mechanistic Interpretability*)
- **Audit Timestamp (UTC):** `2026-12-02T11:34:00Z`
- **Novelty Governance (`Law 4`):** Everything inherited from `Track S259` and all external prior art starts strictly at **`N0`**. Candidate `N1`/`N2` gaps listed below earn promotion **only** if both (i) formal/analytic proofs close and (ii) empirical experiments pass preregistered Kill Gates beating the exact modern 2024–2026 baselines cataloged here.
- **Tooling Transparency Note:** Local alphaXiv MCP tool schemas under `$HOME/.gemini/antigravity-cli/mcp/alphaxiv/` (`discover_papers.json`, `get_paper_content.json`, `get_upload_instructions.json`, `publish_paper.json`, `instructions.md`) were inspected directly on disk; `list_resources(ServerName="alphaxiv")` returned `server alphaxiv is not allowed in this context` inside the isolated worker harness. Accordingly, all literature checks and alphaXiv policy verification were executed live via `search_web` against arXiv/alphaXiv/ACL/PMLR/OpenReview records (zero title-memory guessing).

---

## 1. Anchor & Turn-0 Interposition Verification (`SOP-19` + `SOP-16` + `Law 5`)

### 1.1 Public Repository & `S259` Anchor Verification
- **Public Target Repo:** `gh repo view Foundation-0/aletheia --json isPrivate,nameWithOwner` $\implies$ `{"isPrivate": false, "nameWithOwner": "Foundation-0/aletheia"}`.
- **Verified Read-Only `S259` Anchors:**
  - `scratch/PUBLIC_POST_S259_ALETHEIA144.md` (`sha256:32c3416dac2b11ac83fa82cde6b05a831fd21b5b7cccf1fe386bfe8520da5c6d`)
  - `track-s259-wall-breaker-continuum/STAGE1_SUMMARY.md` (`sha256:1f74877a28d3b40c3c2a777760946128ace0b7a4f3ed7da92789429492b33e85`)
  - `track-s259-wall-breaker-continuum/arm_d_neural_tomography/STAGE1_REPORT.md` (`sha256:ef29bcd19a15fb0f9b633961b5e7317e403f44554cf6afa641231bd8c55fc4e8`)

### 1.2 Turn-0 Domain-Stripped Interposition (`INTERPOSE_Q129.json`)
- **Artifact:** `$HOME/Projects/expedition/track-s261-transverse-interpretability/INTERPOSE_Q129.json` (`sha256:2ff53aa94824175f0c0e7e2a15b6ac3b1c9a4f77414eddc1f4eb63823cd39e0b`, `audit-check --safety-scan --include-host-hygiene` `PASS`).
- **Automated Pillar Hits (`2 / 7`):**
  1. `architecture_silicon` (`score=2`, primitive `recurrent_loop_state_transport`, terms `holonomy, loop`) — exact-operator transfer to `Inkling-2-Mini` looped core `[6, 18) x 3` contraction/holonomy and prior loop-holonomy tracks (`S76`, `S117`, `S118`, `S123`, `S126`), governed by `K-06` `SiliQuant`/`SiliGemma` streaming constraints.
  2. `bio_connectome` (`score=1`, primitive `signed_connectome_topology`, term `topology`) — exact-operator transfer of signed/non-reciprocal edge-conductance tomography ($D_{\mathrm{skew}}$, $\kappa_2$) from `Track S102`/`S162` directed connectome graphs.
- **Automated Pillar Misses (`5 / 7` — Exact Law-5 Disposition):**
  - `pure_math_formal`: automated keyword filter missed, but **exact-operator inheritance holds** from `Track S259` `WallBreakerA` (`W1cGaugeSharpness.lean`: $\kappa_2$ variance/cumulant law & clone-splitting gauge invariance) and `Arm B` ($D_{\mathrm{skew}}^{\mathrm{tan}}$, $K_m^{\mathrm{obl}}$).
  - `verification_swarm`: automated keyword filter missed, but **exact-operator inheritance holds** from `Track S179` (`LoRA-ES x SiliQuant A16` tomography) and `S259` R4/R5 oracle protocols.
  - `optimization_quantization`: **`NO_FORCED_BRIDGE`** at Turn 0 unless Stage-2 probes explicitly couple quantized weights (`A_16-BlockH4` / `NVFP4`) vs `BF16` as a quantization-distortion tomography target.
  - `physical_engineering`: **`NO_FORCED_BRIDGE`** (no physical fabrication / `OptiFab` boundary-value bridge claimed for LLM circuit interpretability).
  - `historical_heritage` (`SOP-16`, `OWN_TERMS_FIRST`): **strictly split under Law 5**:
    - *Permitted conceptual parallel (inherited from `S259`, restricted strictly to underlying mathematical operators):* **Ibn Sīnā** (*furja* — interior gap invisible to continuous coarse-graining $\leftrightarrow$ codimension-1 blind locus) and **Ibn Sahl** (anaclastic nonlinear bending exposing hidden interior structure at boundaries $\leftrightarrow$ nonlinear $\phi_\varepsilon$ / $W^{1,r}$ probes).
    - *Transformer / ML interpretability layer (`SwiGLU`, `EAP`, `SAEs`, `Grokking`, `Base vs. Instruct`)*: **`NO_FORCED_BRIDGE`** (zero anachronistic back-projection onto classical corpora).

---

## 2. Five-Cluster Literature Audit (`Law 4` — Zero Title-Memory)

### Cluster 1 — Bent Hyperplanes, Neural Identifiability, & Smooth/Gated Extraction
| Reference (Verified via Search) | Core Method & Verified Scope | Direct Overlap (`N0`) vs. Remaining Gap |
|---|---|---|
| **Rolnick & Körding** (`arXiv:1910.00744`, ICML 2020) — *Reverse-Engineering Deep ReLU Networks* | Extracts ReLU weights/architecture by tracing linear-region boundary normals & bends across layers. | `N0`: ReLU hyperplane-bend extraction. Gap: piecewise-linear only; no $\phi_\varepsilon$ smooth/gated $\beta$-homotopy or Lean formalization. |
| **Carlini, Jagielski & Mironov** (`arXiv:2003.04884`, CRYPTO 2020) | Differential cryptanalysis at critical ReLU kinks extracts weights to FP precision. | `N0`: exact ReLU critical-point extraction. Gap: breaks when exact kinks are smoothed (`Softplus`, `GELU`, `SiLU`). |
| **Phuong & Lampert** (ICLR 2020) — *Functional vs. Parametric Equivalence of ReLU Networks* | Proves permutation + positive scaling are sole function-preserving symmetries on non-increasing widths. | `N0`: ReLU identifiability up to $(P, D)$. Gap: `S259` already noted $\phi_\varepsilon$ breaks positive scaling $D$ in $F_1/F_2$; unproved for gated/smooth nets. |
| **Grigsby & Lindsey** (`arXiv:2008.09052`, SIAGA); **Grigsby, Lindsey & Rolnick** (`arXiv:2306.06179`, ICML 2023) | Formalizes bent hyperplane arrangements & "hidden symmetries" / functional dimension of ReLU maps. | `N0`: bent hyperplane topology & functional-dimension collapses. Gap: no smooth $\beta$-scaling or constructive/Lean invariants. |
| **Canales-Martínez et al.** (`arXiv:2310.08708`, EUROCRYPT 2024; `arXiv:2410.05750`, hard-label) | Polynomial-time cryptanalytic ReLU extraction (including hard-label setting). | `N0`: poly-time ReLU weight extraction. Gap: strictly ReLU, query-heavy security threat model rather than mechanistic circuit discovery. |
| **Sussmann (1992); Fefferman (1994); Vlačić & Bölcskei** (*Adv. Math.*); **Bona-Pellissier et al.**; **Zhang & Bölcskei** | Classical $\tanh$/sigmoidal & affine-symmetry identifiability; local ReLU lifting; Łukasiewicz logic. | `N0`: exact identifiability conditions for $\tanh$/ReLU. Gap: no quantitative finite-$\beta$ SNR/doublet degradation or SwiGLU gate$\times$value commutator. |
| **Shi & Fu** (`arXiv:2608.06631`, Aug 2026) — *Cryptanalytic Extraction of Isolated Bias-Free GLU Feed-Forward Blocks by Antipodal Separation* | **CRITICAL OVERLAP (`N0`):** Uses finite-difference Hessian curvature + antipodal $(x, -x)$ pairs to extract isolated bias-free **SwiGLU/GeGLU** weights on Qwen, Llama, and Gemma to sub-percent error. | **Major `N0` boundary:** Single-block SwiGLU curvature extraction IS already solved (`2608.06631`). **Remaining gap:** Multi-layer depth separation ($L=2$ vs $L\ge 3$ matched $W_{\mathrm{eff}}$), explicit $\beta$-smoothing SNR horizon, & **bilinear gate$\times$value cross-Hessian commutator** $[J_{\mathrm{gate}}, J_{\mathrm{val}}]$ for circuit interpretability rather than weight theft. |

### Cluster 2 — Superposition, Curved/Nonlinear Features, & Beyond-SAE Recovery
| Reference (Verified via Search) | Core Method & Verified Scope | Direct Overlap (`N0`) vs. Remaining Gap |
|---|---|---|
| **Elhage et al.** (Anthropic, 2022) — *Toy Models of Superposition* | Demonstrates $m > d$ nearly orthogonal features encoded via ReLU interference suppression. | `N0`: superposition phenomenon & polysemanticity. |
| **Engels et al.** (`arXiv:2405.14860`, ICLR 2025) — *Not All Language Model Features Are One-Dimensionally Linear* | Uses SAEs to discover multi-dimensional circular features in GPT-2, Mistral 7B, Llama 3 8B for modular arithmetic. | `N0`: multi-dimensional/curved features via SAEs. |
| **Ameisen, Lindsey et al.** (Anthropic, Mar 2025) — *Circuit Tracing: Revealing Computational Graphs in Language Models* | Replaces MLPs with Cross-Layer Transcoders (CLTs) + frozen attention to build prompt attribution graphs. | `N0`: SAE/transcoder replacement graphs. Gap: first-order linearized attribution over replacement graph; no 2nd-order cross-layer or antisymmetric curl channels. |
| **AEN-SAEs** (`arXiv:2605.05341`, May 2026) | Adds $\ell_2$ curvature stability + adaptive $\ell_1$ to cure SAE feature starvation/shrinkage. | `N0`: curvature-stabilized SAE training. |
| **Shang et al.** (Jul 2026) — *From Residual-Stream Curvature to Sparse Autoencoder Features* | Uses residual-stream curvature at macro level to select high-shift layers for SAE inspection & injection on Gemma. | `N0`: using layer-wise curvature to locate layers for SAEs. Gap: still relies on trained SAEs at micro level; does not recover individual $m>d$ features or separate depth vs width without SAEs. |
| **Allen Liu** (`arXiv:2512.15987`, Dec 2025) — *Provably Extracting the Features from a General Superposition* | **CRITICAL OVERLAP (`N0`):** Query algorithm searching in Fourier space recovers $n > d$ feature vectors $v_i$ from noisy oracle access to $f(x)=\sum_{i=1}^n \sigma_i(v_i^T x)$ **without SAEs**. | **Major `N0` boundary:** Single-layer additive $n>d$ ridge recovery without SAEs IS solved theoretically (`2512.15987`). **Remaining gap:** (a) Distinguishing *multi-layer compositional* superposition ($L\ge 3$) from *flat additive* superposition ($L=2$) at identical linear readout; (b) empirical head-to-head vs matched-budget L1/TopK SAE & Fourier baseline under smooth activations & `M6`-like birthday-paradox crowding! |

### Cluster 3 — Second-Order / Hessian / Jacobian Attribution & Circuit Discovery
| Reference (Verified via Search) | Core Method & Verified Scope | Direct Overlap (`N0`) vs. Remaining Gap |
|---|---|---|
| **Janizek et al.** (`arXiv:2002.04138`, JMLR 2021) — *Integrated Hessians* | Path-integrated second derivatives capturing pairwise input feature interactions. | `N0`: axiomatic scalar Hessian interaction attribution. |
| **Conmy et al.** (`arXiv:2304.14997`, NeurIPS 2023) — *ACDC* | Recursive activation-patching subgraph pruning. | `N0`: baseline circuit discovery. |
| **Syed, Rager & Conmy** (`arXiv:2310.10348`) — *EAP* | First-order gradient approximation of edge activation patching (2 fwd + 1 bwd). | `N0`: linear first-order baseline (`EAP`). |
| **Kramár et al.** (`arXiv:2403.00745`) — *AtP\** | Diagnoses AtP false negatives; adds QK-linearization & GradDrop. | `N0`: improved first-order attribution patching. |
| **Hanna, Pezzelle & Belinkov** (`arXiv:2403.17806`) — *EAP-IG* | Integrates edge gradients along clean-to-corrupted path to improve circuit faithfulness. | `N0`: integrated-gradient circuit baseline (`EAP-IG`). |
| **Zhang & Wang** (`arXiv:2606.09899`, Jun/Nov 2026) — *When Attribution Patching Lies: Diagnosis and a Second-Order Correction* | **CRITICAL OVERLAP (`N0`):** Diagnoses AtP errors from downstream non-linearities; adds 1-pass **HVP second-order correction** evaluated across 124M–9B models (incl. IOI). | **Major `N0` boundary:** Scalar-loss 2nd-order HVP attribution IS already published (`2606.09899`). **Remaining structural blind spot:** Scalar-loss Hessians $\nabla^2 \mathcal{L}$ are **identically symmetric** ($H = H^T$) and thus **100% blind to vector-valued residual-stream antisymmetric curl ($J - J^T$), non-normal transient amplification ($[J, J^T] \neq 0$), and series-vs-parallel path-conductance cumulant $\kappa_2$!** |

### Cluster 4 — Antisymmetric Residual Transport, Non-Normality, & Loop Holonomy
| Reference (Verified via Search) | Core Method & Verified Scope | Direct Overlap (`N0`) vs. Remaining Gap |
|---|---|---|
| **Chang & Chang** (`arXiv:2510.08648`, Oct 2025) — *Inverse-Free Wilson Loops for Transformers (WILSON)* | **CRITICAL OVERLAP (`N0`):** Computes layer $\times$ position loop curvature & activation commutators using JVPs + Hutchinson probes for RAG reorder sensitivity, fine-tuning regressions, and fusion gating. | **Major `N0` boundary:** JVP-based Transformer loop holonomy diagnostics EXIST (`2510.08648`). **Remaining gap:** `WILSON` outputs diagnostic risk flags/CSV thresholds; it does **not** perform oblique biorthogonal Mori–Zwanzig reduction, nor does it test causal circuit steering / faithfulness AUC against EAP/HVP-AtP on IOI/factual recall/induction. |
| **Fernando & Guitchounts** (`arXiv:2605.14258`, May 2026 / NeurIPS 2026) — *Dynamics of the Transformer Residual Stream* | **CRITICAL OVERLAP (`N0`):** Full Jacobian eigendecomposition across LLM depth: early layers are **strongly non-normal / rotation-dominated**, transitioning monotonically to near-symmetric late layers + low-rank bottlenecks. | **Major `N0` boundary:** Layer-wise Transformer Jacobian non-normality & rotation-to-symmetry depth gradient IS already documented (`2605.14258`). **Remaining gap:** `S259` Arm B showed non-normal systems require **oblique biorthogonal projectors ($P_{\mathrm{obl}} = R L^T$)** rather than orthogonal SVD / Hermitian Schur reduction; linking non-normality + oblique MZ + $D_{\mathrm{skew}}^{\mathrm{tan}}$ directly to **causal circuit ablation/steering AUC** and **Base-vs-Instruct delta** remains untested! |
| **Gurnee et al.** (`arXiv:2607.15495`, Jul 2026) & **Ostrow et al.** (`arXiv:2610.31955`, Oct 2026) — *Jacobian Lens (J-Space)* | Corpus-averaged layer-to-output Jacobian maps intermediate states to coherent Lyapunov modes; validates via causal coordinate swaps. | `N0`: 1st-order Jacobian causal subspace steering (`J-Lens`). Gap: 1st-order linearized layer-to-logit map; misses 2nd-order cross-layer interaction, $D_{\mathrm{skew}}^{\mathrm{tan}}$ internal circulation, and $\kappa_2$ topology. |
| **Wang & Wang** (NeurReps / PMLR) — *Gauge Fiber Bundle Geometry of Transformers* | Differential-geometric fiber-bundle framing of Transformer token/layer parallel transport. | `N0`: geometric bundle formalism; lacks causal circuit intervention benchmarks or $\kappa_2$ path-cumulant separation. |

### Cluster 5 — Series-vs-Parallel Circuit Topology, Grokking, & Base-vs-Instruct Shifts
| Reference (Verified via Search) | Core Method & Verified Scope | Direct Overlap (`N0`) vs. Remaining Gap |
|---|---|---|
| **Nanda et al.** (`arXiv:2301.05217`, ICLR 2023) — *Progress Measures for Grokking* | Reverse-engineers modular addition DFT circuits & tracks memorization $\to$ circuit formation $\to$ cleanup via Fourier/excluded-loss progress measures. | `N0`: Fourier progress measures in grokking. Gap: relies on Fourier-basis alignment; does not measure $\kappa_2$ series-vs-parallel cumulant or $D_{\mathrm{skew}}^{\mathrm{tan}}$ / 2nd-order bending phase transitions. |
| **Chen et al.** (`arXiv:2502.03325`, Feb 2025) — *Electronic Circuit Principles of LLMs* | Maps inference-time reasoning onto `r=2` Ohm/Faraday resistive circuits. | `N0`: `r=2` resistive circuit analogy. **Exact codimension-1 blind spot:** `r=2` collapses series bottlenecks and parallel skips onto identical effective resistance! |
| **Jin et al.** (`arXiv:2610.16349`, Oct 2026) — *RIFT: Token Influence Follows the Path of Least Resistance* | Models attention as conductances; notes aggregating all parallel routes induces positional bias, so uses `r=2` series path of least resistance via DP. | `N0`: electrical-resistance attribution at `r=2`. **Direct gap:** Explicitly drops multi-path aggregation because `r=2` conflates series vs parallel; **`S259`'s power-mean cumulant $\kappa_2 = \partial_r^2 \ln C|_{r=2}$** resolves series ($\kappa_2<0$), uniform ($\kappa_2=0$), and parallel ($\kappa_2>0$) paths cleanly! |
| **Kassem et al.** (`arXiv:2603.04426`, EMNLP) — *Delta-Crosscoder*; **Sharkey et al.** (`arXiv:2501.16496`) | Joint sparse dictionary diffing for narrow Base-vs-Instruct shifts; open problems review. | `N0`: dictionary-trained model diffing. Gap: requires training large crosscoder SAEs; no training-free comparison of $\kappa_2$, $D_{\mathrm{skew}}^{\mathrm{tan}}$, and oblique non-normality between Base & Instruct. |

---

## 3. Honest `N0` / `N1` / `N2` Novelty Matrix & Go/No-Go Paper Verdict

| Candidate Claim / Mechanism | Current Status | Closest `N0` Blocker That Already Exists | Exact Conditional `N1`/`N2` Novelty Wedge (Only If Verified!) | Kill Condition (Reverts to `N0` / Non-Publishable) |
|---|---|---|---|---|
| **A. Smooth/Gated $\beta$-Homotopy + Lean 4.36 DAG Cumulant Laws** | `N0` | ReLU/SwiGLU extraction (`1910.00744`, `2608.06631`); `S259` `WallBreakerA` | **1st machine-checked Lean 4.36 pure-`Init` proof** of directed-DAG $\kappa_2$ series-vs-parallel cumulant separation + exact $\beta$-scaling law showing SwiGLU's **bilinear gate$\times$value cross-Hessian commutator** survives smooth $\beta=1$ where ReLU cusps wash out | If smooth $\beta$-scaling reduces trivially to Taylor Hessian already in `2608.06631` with no clean depth-separation regime |
| **B. Training-Free $m>d$ Superposition Beyond Rank Wall** | `N0` | **Allen Liu (`2512.15987`)** Fourier $n>d$ recovery; SAEs (`2605.05341`) | Recovering **$L \ge 3$ multi-layer compositional** vs $L=2$ flat superposition at matched $W_{\mathrm{eff}}$ + empirical win/Pareto-frontier over **Liu Fourier + matched-budget L1/TopK SAE** | If `M6`-like crowding or smooth activations cause 2nd-order tomography to lose to matched-budget SAE / Liu Fourier on $m/d \ge 2$ |
| **C. Grokking Phase Transition via $\kappa_2$, $D_{\mathrm{skew}}^{\mathrm{tan}}$, & 2nd-Order Bending** | `N0` | **Nanda et al. (`2301.05217`)** Fourier progress measures | Demonstrating that **$\kappa_2$ (parallel memorization $\to$ serial/structured circuit or vice versa) + $D_{\mathrm{skew}}^{\mathrm{tan}}$** detects grokking transitions task-agnostically (without knowing the DFT basis) and fails cleanly on random-label/memorization controls | If $\kappa_2$ shows no statistically crisp transition (`< 3 sigma`) vs matched non-grokking / random-label controls |
| **D. Real-LLM Causal Circuit Discovery & Base-vs-Instruct Transport (`Inkling-2-Mini`, `Gemma 4 E2B-it`, `Qwen2.5-1.5B` Pair)** | `N0` | **WILSON (`2510.08648`)**, **Fernando (`2605.14258`)**, **HVP-AtP (`2606.09899`)**, **J-Lens (`2607.15495`)**, **RIFT (`2610.16349`)**, **Delta-Crosscoder (`2603.04426`)** | **Unifying vector-valued non-normal/antisymmetric curl ($D_{\mathrm{skew}}^{\mathrm{tan}}$, oblique MZ $P_{\mathrm{obl}}$, loop $\Omega_{\mathrm{loop}}$) + path-cumulant $\kappa_2$** to beat **`EAP`, `EAP-IG`, `HVP-AtP`, & symmetric $J^T J$** on **causal faithfulness AUC / steering** AND localize **Base-vs-Instruct (`Qwen2.5-1.5B`)** & **loop-pass (`Inkling-2-Mini`)** circuit rewiring without training crosscoders | **CRITICAL PAPER GATE:** If oblique/skew/$\kappa_2$ directions do **not** achieve meaningful causal faithfulness / steering gains over `EAP-IG` / `HVP-AtP` / $J^T J$ on real LLMs, **DO NOT** write an alphaXiv paper claiming mechanistic-interpretability superiority! |

### Honest Assessment: Does This Warrant a Standalone GitHub Repo + alphaXiv Paper?
- **At `Turn 0` (Right Now): NO — NOT YET.** `S259` alone is a strong math/toy-neural foundation (`N0` pending prior art), while `2025–2026` LLM interpretability already contains JVP Wilson loops (`2510.08648`), non-normal depth Jacobian analyses (`2605.14258`), 2nd-order HVP attribution patching (`2606.09899`), Fourier $n>d$ superposition extraction (`2512.15987`), SwiGLU curvature extraction (`2608.06631`), and `r=2` resistance attribution (`2610.16349`). Publishing without beating these strong modern baselines on real causal interpretability metrics would be redundant.
- **IF `Track S261` Passes the Locked `Go/No-Go Paper Bar` in `PREREG_Q129.md`: YES.** Specifically, a standalone public GitHub repo + alphaXiv AI-Track paper IS justified **if and only if**:
  1. Pure-`Init` Lean 4.36 proves the directed-DAG $\kappa_2$ cumulant & smooth/gated commutator theorems (`KG_1`),
  2. Real-LLM experiments on `Inkling-2-Mini` + `Gemma-4-E2B-it` + `Qwen2.5-1.5B` (Base vs Instruct) demonstrate **statistically significant causal faithfulness / ablation / steering gains** over `EAP`, `EAP-IG`, `HVP-AtP` (`2606.09899`), and symmetric $J^T J$, cleanly decoupled from shuffled-token / copy / symmetric negative controls (`KG_3`), AND
  3. Honest identifiability obstructions (clone-split gauge, $\beta \to 0$ washout, `M6` crowding ceiling, norm radial gauge) are reported with full negative-control symmetry (`KG_4`).

---

## 4. Exact alphaXiv Submission & Publication Requirements

Inspected directly from `$HOME/.gemini/antigravity-cli/mcp/alphaxiv/publish_paper.json`, `get_upload_instructions.json`, `instructions.md`, and live `alphaxiv.org` submission policy docs:

1. **Track Routing (Mandatory AI Track):**
   - Papers written mostly or entirely by AI (or reporting autonomous AI-executed research pipelines) **must** be submitted to alphaXiv's **AI Track** (duplicate re-uploads of papers already on arXiv are rejected because alphaXiv auto-syncs arXiv IDs).
2. **PDF Upload & `publish_paper` Schema:**
   - Upload a valid compiled PDF (`<= 50 MiB`) via the alphaXiv upload flow (`get_upload_instructions` $\to$ returns UUID `pdf_id`), then submit via `publish_paper` (automated screening returns published URL, `in_review`, or rejection reason; concurrent pending submissions are locked).
   - Required `ai_disclosure` object:
     - `stages`: `{idea, literature, experiments, analysis, writing}` each strictly in `{"ai", "mixed", "human"}`.
     - `tools`: array (max 10 items) of `{model, harness, contribution}` (where `harness` is string or `null`).
   - Metadata fields: `title` (<= 500 chars, defaults from PDF), `abstract` (<= 10,000 chars, defaults from PDF), `authors` (`[]` allowed when no human authors; defaults from PDF), `url_slug` (<= 120 chars), optional `new_version_of`.
3. **Licensing & Companion Public GitHub Repository:**
   - Publishing grants alphaXiv a non-exclusive, perpetual, irrevocable hosting/distribution license; authors may choose an open Creative Commons license per version (`CC BY 4.0`, `CC BY-SA 4.0`, `CC BY-NC-SA 4.0`, `CC BY-NC-ND 4.0`, or `CC0 1.0`).
   - Companion standalone public GitHub repository (`isPrivate: false`, OSI license e.g. `MIT` or `Apache-2.0`, `0` host-path/internal-ID leaks per `SOP-14`, `0` raw weights committed) is natively linked via `githubUrl` so readers and automated reviewers can inspect code, Lean proofs, and deterministic verifiers directly.
4. **Optional Preprint Dual-Path:**
   - If human co-authors endorse/submit to arXiv (`cs.LG` / `cs.CL` LaTeX source bundle), alphaXiv auto-indexes `alphaxiv.org/abs/<id>` without a separate AI-track PDF upload; for an autonomous/AI-authored release without prior arXiv ID, publish directly via alphaXiv's AI Track (`PDF <= 50 MiB` + `ai_disclosure` + public GitHub repo).
