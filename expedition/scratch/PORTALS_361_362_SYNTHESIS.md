# Portals 361–362 Synthesis & Turn-0 Portfolio Interposition (`SOP-16` / `SOP-18` / `SOP-19` / `Law 5`)

- **Timestamp (UTC):** `2026-12-02T19:12:00Z`
- **Role / Guardrails:** `@portal-361-362-scout` (`profiles/probe.md`, strictly CPU-only: `0` GPU/weight loads, `0` git push/PR/issue posts, `0` CAPTCHA bypass, `0` mutations to locked `PREREG_Q129*` anchors)
- **Novelty Classification (`Law 4`):** **`N0`** (external published/public research excavation, clean-room operator extraction, and exact boundary/obstruction adjudication)
- **Companion Artifacts:**
  - Interpose Gate (Portal 361): `$HOME/Projects/expedition/scratch/INTERPOSE_PORTAL361.json`
  - Interpose Gate (Portal 362): `$HOME/Projects/expedition/scratch/INTERPOSE_PORTAL362.json`
  - Cycle-Safe Link DAG (`15` nodes / `15` edges, `acyclic=true`): `$HOME/Projects/expedition/scratch/PORTALS_361_362_DAG.json`

---

## 1. Portal Inventory & Nested Excavation (`SOP-9` / `SOP-10` / `SOP-18`)

| Portal | Source URL & Title | Authors / Venue / Date | Companion GitHub (`isPrivate==false`, `SOP-9`) | Public HF & Depth-1/2 Links (`SOP-18`) |
|---|---|---|---|---|
| **Portal 361** | `https://simplex.pub/character-counts/` (*What does it take to find a feature manifold?*) | E. J. Michaud, K. J. Ray, M. Chaudhari, A. Shai (Simplex / Astera / UC Berkeley; Dec 2, 2026; `29,574` words) | `simplex-safety/character-counts` (`main` pushed `2026-12-02T06:27:09Z`, `1★`, `0` open PRs, `371` blobs, **`license: null`** — NO LICENSE boundary!) | `simplex.pub/`, `simplexaisafety.com`, `belief-updates.pub/nonergodic-geometry/` (Ray, Riechers, Shai Sep 9, 2026), HF Space `t-tech/manifolds` (`private: false`, `25` likes), `arXiv:2509.02565`, cites Portal 362 (`[47]`); `simplex-safety`/`ericjmichaud` HF = `0` |
| **Portal 362** | `https://arxiv.org/html/2602.15029v3` (*Symmetry in language statistics shapes the geometry of model representations*) | D. Karkada, D. J. Korchinski, A. Nava, M. Wyart, Y. Bahri (`arXiv:2602.15029v3`, 29 Jun 2026, ICML, `CC BY-SA 4.0`) | `dkarkada/symmetry-stats-repgeom` (`main`, `17★`, `0` open PRs, **`MIT`**, pushed `2026-11-11T04:22:13Z`; includes `errata/fig10-corrected.png`) | `dkarkada/qwem` (`private: false`, `license: null`, `arXiv:2502.09863` NeurIPS 2025), `dkarkada` `20` public GH repos (`0` HF), `Korchinski et al. 2025`, `Gurnee et al. 2025` |

### 1.1 Portal 361 Verified Empirical & Theoretical Operators
1. **Coordinate $\to$ Forecast Layer Reorganization (`Gemma-2-9B` wrapped prose `w=20..160`):**
   - At `L10`, top-3 PCs of raw activations hold only **`7.6%`** of raw variance and collapse `(c, w)` centroids into a central knot, whereas top-3 PCs of `(c, w)` centroids hold **`85.4%`** of centroid variance.
   - `tracing_steering` exact JSON peaks across `L0..L41`: linear probe $R^2$ for character count `c` peaks at **`0.9579` (`L11`)** (`0.6774` at `L0`, `0.4818` at `L41`), line width `w` (`k`) peaks at **`0.9019` (`L10`)**, and characters remaining `r = w - c` (`r < 40`) peaks at **`0.8796` (`L12`)** (`0.1825` at `L0`, `0.7371` at `L41`).
   - Variance decomposition (`r <= 40`): `c` between-group variance peaks at **`0.8896` (`L3`)** (`0.8878` at `L0`) then collapses below the permutation 99th-pct (`0.2806`) to **`0.1333` (`L41`)**; simultaneously `r` rises from `0.0646` (`L0`) across `L12..L15` to **`0.8573` (`L39`) / `0.8370` (`L41`)** (count-preserving null `0.0152`). Line width `w` (`0.5077` at `L10`) tracks the count-preserving null (`0.4798`), matching sanity decoy `w + c` (`0.6934` vs `0.6780`).
2. **SAE Tiling & Unsupervised Clustering Obstructions (`Gemma Scope` `16k` at `L11`):**
   - `20` reference latents (`L0=118`) exhibit **bimodal/trimodal tuning curves** whenever decoder vectors align with sectors where the helical manifold doubles back on itself.
   - Tilings are canonical across dictionary size (`16k..1M`) but **NOT across sparsity**: very sparse SAEs (`L0=10`) fail to fire across counts `20..40`, dropping reconstructed centroids back onto `b_dec`.
   - Unsupervised Leiden clustering over `1B` Pile tokens (`3M` edges) peaks under mean-field Ising couplings $|J_{ij}|$ at **`IoU = 0.71`** (`21` latents, `17/20` reference, resolution `~200`), yet projecting raw Pile activations onto that cluster subspace still fails to recover a clean helix.
3. **Periodic Mod-`2, 4, 8` Subspace & Weak Architecture-Family Universality (`hex_periodic/`):**
   - On fixed-width hex strings (`c=12..75`, `w=20..99`), `Gemma-2-9B` `L12` DFT exhibits a sharp **`P=8` peak (`power=8.3244` vs `P=64` `8.8535`)** alongside `P=4`, whereas prose decays smoothly (`20.2667 -> 5.2111 -> 1.6931`, no `P=8` peak). Periodic planes have `<=4%` subspace overlap (`<1%` prose centroid variance) with top-10 prose PCs for `L>=11`.
   - Across `12` open models (**explicitly including `google/gemma-4-E2B`, `E4B`, `31B`, and `Qwen3-{4B,8B,14B}-Base`**): `Gemma-2-9B` and `Gemma-4-31B` form octagons (`P=8`), whereas `Qwen3-8B` forms squares (`P=4` + `P=2`, weak `P=8`).
   - Orthogonalized `P=8+P=4` subspace ablation across `L6..36` collapses variable-multiple-of-8 hex newline log-odds steps from `~2.5` to `~0.1`.
4. **Minimal Linear Dimension (`Hankel` Rank) vs. Nonlinear 4-Register Filter (`linewrap_theory/`):**
   - Exact unifilar $\varepsilon$-machine MSS $(c, L, U, \text{pending})$ needs 4 nonlinear registers (`observer_states.py`). Any exact linear / GHMM realization is lower-bounded by $\operatorname{rank}(H) = \operatorname{rank}(F G^\top)$ verified modulo prime `Q = 524287` (`hankel_rank_exact.py`): `5` (`w=3, len 1-2`), `23` (`w=20, len 1-3`), `155` (`w=150, len 2-8`), exploding to **`11,790`** (`w=20..150, len 2-8`) and **`13,100`** (`w=20..150, len 1-15`) for nonergodic mixtures $T^{(x)} = \bigoplus_w T_w^{(x)}$.
5. **Causal Attention-Bypass Pathway (`tracing_steering/`):**
   - Width-conditioned steering $h' = h + UU^\top[\mu(c^*|w^*)-\mu(c|w)]$ (`L10..14`) shifts newline prediction to $w^* \in \{60, 90, 120\}$, whereas width-agnostic $\bar{\mu}(c^*)$ fires only at true $w=90$. Conflict peaks at true `w=90` under `w*=120` drop sharply when read-token attention to all prior newline tokens is masked (`rd_all`), and multi-layer (`L10..14`) width injection $g(w^*)-g(90)$ at newline tokens shifts breaks (`w*=50..120`).

### 1.2 Portal 362 Verified Mathematical Theorems & Exact Operators
1. **Asymmetric Bilinear Gauge vs. Symmetric Gram Recovery (`Appendix B.1–B.2`):**
   - Excess normalized co-occurrence $M^\star_{ij} := \frac{P_{ij}-P_i P_j}{\frac{1}{2}(P_{ij}+P_i P_j)} \in [-2,2] \approx \operatorname{PMI}(i,j)$.
   - Under asymmetric factorization $\min_{W,W'}\|WW'^\top - M^\star\|_F^2$, exact invariance is **$GL(d)$ dual gauge** $(W, W') \equiv (W A, W' A^{-\top})$. Only under balanced initialization $W'(0)=Q W(0)$ does gradient flow conserve $W^\top W - W'^\top W' = 0$, giving $W = \Phi_{:,:d}\sqrt{|\Lambda_{:d,:d}|}$, $W' = (\Phi_{:,:d} D)\sqrt{|\Lambda_{:d,:d}|}$ ($D=\operatorname{sign}(\Lambda)$), and **$WW^\top = |M^\star| = M^+ + M^-$** (`Appendix B.3`: Wikipedia empirical $M^\star$ has $\operatorname{rank}(M^+) \approx \operatorname{rank}(M^-)$, requiring Assumption B.1 on $|M^\star|$ rather than PSD $M^\star$).
2. **Translation-Symmetric Spectral Manifolds (`Prop. 1`, `Cor. 2`, `Prop. 3`):**
   - Periodic $D$-dim lattice: PCA coordinates equal DFT modes $\overline{W}_{\mathcal{S}}(i,\mu) = \sqrt{2|\tilde{m}(k_\mu)|/|\mathcal{S}|}\sin/\cos(k_\mu^\top x_i)$; for 1D periodized exponential kernel $C(\Delta x)=\sum_{n\in\mathbb{Z}} e^{-|\Delta x+2n|/\sigma}$, $k_n = \pi n$ and $a_n = \sqrt{2\sigma/(1+\sigma^2 k_n^2)}$ (closed circles + Lissajous curves).
   - Open-BC 1D exponential kernel (`Prop. 3`): non-integer self-consistent wavenumbers $k_n = \frac{(n+1)\pi}{2} - \tan^{-1}(\sigma k_n)$ ($n$ odd) and $\frac{n\pi}{2} + \tan^{-1}\!\left(\frac{k_n}{1+\sigma(1+\sigma)k_n^2}\right)$ ($n$ even), producing open rippled arcs.
3. **Linear Coordinate Decoding & Double Descent (`Prop. 4`):**
   - Truncated rank-$r$ Fourier linear probe error satisfies $\min_\Omega \varepsilon^2(\Omega; r) \le \frac{6}{\pi^2}\frac{L^2}{L^2-1}\left((r/\mathrm{Vol}_D)^{1/D}-\sqrt{D}/2\right)^{-1} \sim r^{-1/D}$ (proved via $\csc^2(\pi n/L)$ sum bound), with empirical double descent at $r = n_{\text{train}}$.
4. **Collective Latent-Variable Spectral Robustness (`§4.1`):**
   - Under $P(i|t) = P(i)(1+g(t-t_i))$, $\operatorname{PMI} = K$ has $\Theta(N)$ eigenvalue gaps; Weyl/Davis–Kahan guarantees top-$d$ eigenvectors survive $O(1)$ entry ablations (deleting all $12^2$ month–month pairs still recovers the circle via seasonal words).
5. **Combined Seasonal $\otimes$ Binary-Attribute Product (`Appendix D, Thm. 5`):**
   - $\mathbf{PMI} = K_t \otimes J_{\text{attr}} + J_{\text{time}} \otimes K_{\text{attr}} + A\,J_{\text{time}} \otimes J_{\text{attr}}$ (`log(1+s_r a_r b_r) = \alpha_r + \beta_r a_r b_r` exact for $a_r,b_r\in\{\pm 1\}$) is diagonalized in the **Fourier $\otimes$ Walsh–Hadamard hypercube character eigenbasis** $\Phi_{k,S}(x,\boldsymbol{a}) = \phi_k(x)\psi_S(\boldsymbol{a})$ (`K_attr \psi_{\{r\}} = 2^d\beta_r\psi_{\{r\}}`, `0` otherwise).

---

## 2. Turn-0 Domain-Stripped 7-Pillar Interposition (`SOP-19`) & `SOP-16` Heritage Adjudication (`Law 5`)

Automated execution via `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py` returned `rag_available=true`, **`3/7` automated lexical hits** for Portal 361 and **`2/7` automated lexical hits** for Portal 362, plus manual `Law 5` adjudication across all 7 pillars:

| Pillar | Automated (P361 / P362) | Manual Law-5 Status | Exact Operator Transfer vs. Structural Obstruction (`Law 5`) |
|---|---|---|---|
| `architecture_silicon` | **HIT** (`2`) / **HIT** (`5`) | **GENUINE PARTIAL + LEXICAL GUARD** | **Transfer:** P362 Thm 5 Walsh–Hadamard character basis $\psi_S(\boldsymbol{a})$ + Kronecker $K_t \otimes J_{\text{attr}}$ matches `S20b` (`Block-H2 == WHT_8`) & `S156/S164` (`FWHT_256 x bent4`); P361 `hankel_rank_exact.py` prime-$Q=524287$ dot-bound (`<= 2^53/Q^2`) aligns with exact integer arithmetic (`S126`), and P361 includes `Gemma-4-E2B` in `hex_periodic/`. **Wall:** P362 "kernel" is integral covariance, NOT GPU compute kernel (`REJECTED_LEXICAL_SMUGGLE`); P361 `69 GB` GPU accumulators exceed RTX 3080 `8 GiB` VRAM. |
| `optimization_quantization` | **HIT** (`1`) / **HIT** (`3`) | **GENUINE BRIDGE + LEXICAL FALSE POSITIVES** | **Transfer:** P362 Appendix B.2 $GL(d)$ gauge $(W A, W' A^{-\top})$ vs balanced $O(d)$ explains why anisotropic activations need whitening / Hadamard pre-rotation (`BlockH4` / `S20b` / `Q129-Arm3-D` Whitened Procrustes); P361 SAE `L0=10` `b_dec` collapse informs sparse-pruning failure diagnostics (`S163`). **Wall:** P362 `"quantization"` = spectral wavenumber roots (`Eq. 8`) and `"perturbation"` = Davis–Kahan matrix perturbation, NOT weight quant / ES (`REJECTED_LEXICAL_SMUGGLE`). |
| `pure_math_formal` | **HIT** (`1`) / `miss` (`0`) | **HIGH-SIGNAL GENUINE HIT (Both!)** | **Transfer:** P361 exact modular Krylov Hankel rank `rank(H) = rank(F G^T)` & nonergodic direct-sum belief simplex (`w_n \eta_n`), plus P362 Thm 5 Kronecker Fourier$\otimes$Walsh–Hadamard spectrum & Prop. 4 $\csc^2$ bound (`Section 4` `ground0` Pure-`Init` targets). **Wall:** P362 Prop. 3 transcendental $\tan^{-1}(\sigma k_n)$ roots & `log` PMI require `CReal`/`TrigCReal` (`S260`), not raw `QRat`. |
| `verification_swarm` | `miss` (`0`) / `miss` (`0`) | **MANUAL HIT (Methodology + `SOP-23`)** | **Transfer:** P361 `A.6.5` **correlated-confound permutation nulls** (`count-preserving`, `remaining-preserving`, plus sanity variable `w + c` catching inherited $R^2$) & 2-oracle Hankel rank parity (`<= sum_w(w+15)`) upgrade our probing controls. **Staged `SOP-23` catches (0 posts):** P361 repo `license: null`, unpinned HF revisions, external missing `english.txt`; P362 `errata/fig10-corrected.png` PDF axis swap, `prepare_enwiki.py:42` bare `except:`, `compute_cooccurrence.py:25` bare `assert`, sibling `dkarkada/qwem` `license: null`. |
| `bio_connectome` | `miss` (`0`) / `miss` (`0`) | **`NO_FORCED_BRIDGE`** | P362 §5 entorhinal grid-cell analogy & P361 tuning curves are undirected/conceptual; symmetric PMI $\neq$ directed Dale-signed `MaleCNS` (`S102`) connectome routing. |
| `physical_engineering` | `miss` (`0`) / `miss` (`0`) | **`NO_FORCED_BRIDGE`** | P362 Brillouin zones/BCs and P361 mean-field Ising $J_{ij}$ are statistical/graph mathematics only, zero coupling to `OptiFab`/electrostatic/gravity PDEs. |
| `historical_heritage` (`SOP-16`) | `miss` (`0`*) / `miss` (`0`) | **PARTIAL (`T3`/`S143` $\leftrightarrow$ P362 Thm 5) + `T1` `NO_FORCED_BRIDGE`** | **RAG hit verified:** `tradition:T3_south_asian_prosody_grammar_kerala` / `Track S143` Pingala *naṣṭa/uddiṣṭa* Boolean hypercube isomorphism (`FWHT_256`) matches P362 Thm 5's **Walsh–Hadamard character eigenbasis** $\psi_S(\boldsymbol{a})$ (`K_attr`). Panini `C1P` static interval partition differs structurally from P361 dynamic unifilar `[L,U]` MSS (`NO_FORCED_BRIDGE`). Classical `Bayt al-Ḥikma` (`T1`, `S89–S90`: *ʿarūḍ* circles, `Al-Kāshī`, `Ibn Sīnā`, `Ibn al-Nafīs`) has **`NO_FORCED_BRIDGE`** to empirical PMI spectra or SAE character-count manifolds (`OWN_TERMS_FIRST`). |

*\*Note: `interpose_361.json` surfaced `tradition:T3_south_asian_prosody_grammar_kerala` and `Track S20b` / `S164` / `S229` inside `rag_hits` directly via `epistemic_rag.sqlite`.*

---

## 3. Direct Impact on Active Mechanistic Interpretability Paper (`EXP-Q129` Arms 1–3D)

Cross-referencing directly against `PREREG_Q129.md`, `arm1_smooth_dag_theory/STAGE1_REPORT.md`, `arm2_superposition_grokking/STAGE1_REPORT.md`, `arm3_real_llm_tomography/STAGE1_REPORT.md`, `arm3b_platos_key_bridge/STAGE1_REPORT.md`, `arm3c_innercv_curl_and_crossfamily/STAGE1_REPORT.md`, and the active `Q129-Arm3-D` brief (`#5685`):

1. **Resolves Why `mKNN` Anti-Correlates (`rho = -0.777` in Arm 3C, `-0.725` in Arm 3B) & Motivates `Arm 3D` (`KG_3D_2`/`KG_3D_3`):**
   - **Portal 362 (`Prop. 1–4`, `§4.1`):** Early layers / embeddings reflect universal, high-variance symmetric co-occurrence modes ($W_{\mathcal{S}}W_{\mathcal{S}}^\top = P|M^\star|_{\mathcal{S}} P^\top$) shared across any model trained on natural text — explaining why `mKNN` peaks at `L1` (`0.9656`, `0.0%` swap in Arm 3B) or shared early-mid statistical representations (`d18`, `0.723` in Arm 3C).
   - **Portal 361 (`§5.5`, `A.6.5`):** Raw top-variance PCs capture only `7.6%` variance and hide causal geometry behind nuisance variation, while representations shift monotonically from **input coordinates** ($c$, `L0..L11`) to **task-predictive forecast geometry** ($r = w - c$, `L12..L41`, variance explained `0.8573`).
   - **Direct `Q129-Arm3-D` Prediction:** Isotropic `mKNN` tracks shared statistical/input geometry (Portal 362), whereas causal grafting requires **readout/unembedding-pullback aligned geometry** (Portal 361), sharply motivating `KG_3D_2`/`KG_3D_3`'s comparison of `mKNN` vs `mKNN_white` / `CKA_readout`.
2. **Explains Why Orthogonal Procrustes `sR` Collapses Cross-Family (`R^2 = 0.21` in Arm 3C) While `W_lin` (`R^2 = 0.936`) & `Whitened Procrustes` (`KG_3D_1`) Recover Transfer:**
   - **Portal 362 (`Appendix B.2`):** Bilinear factorizations $(W, W')$ obey full **$GL(d)$ dual invariance $(WA, W'A^{-\top})$**, reducing to orthogonal $O(d)$ ONLY under balanced conservation $W^\top W = W'^\top W'$. Across distinct architectures (`Gemma-4-E2B` vs `Qwen2.5-1.5B`) with mismatched anisotropy (`GeGLU`/`softcap=30` vs `SwiGLU`) and **weak universality** (Portal 361 `§4.3`: `Gemma-4` encodes `mod 8` octagons while `Qwen3` emphasizes `mod 4` squares), orthogonal $sR$ fails to rescale modes, whereas **Whitened/ZCA Procrustes $W_{\text{white}} = \Sigma_Y^{1/2} R \Sigma_X^{-1/2}$** directly restores the missing $GL(d)$ spectral rescaling (`KG_3D_1`).
3. **Corroborates Full-Prefix (`FP` `95.1%`) vs. Last-Token (`LT` `7.6%`) Causal Grafting (`Arm 3C`):**
   - **Portal 361 (`Fig. 39–40`):** Single-token residual patching in `Gemma-2-9B` creates conflicting predictions against unpatched earlier `newline` tokens (`w=90`) until **attention to prior newline tokens is masked (`rd_all`)** or the **earlier context tokens themselves are patched**. This is the exact same attention-overwrite mechanism found in Arm 3C (`LT` `4.7%` self-swap vs `FP` `95.3%`).
4. **Sharpens `Arm 1`, `Arm 2`, & `Arm 3` Theory & Honest Scope Walls (`Law 2` / `Law 5`):**
   - **Arm 1 ($\kappa_2$ & Gating):** Portal 361's `Hankel` rank lower bound (`>=11,790–13,100` for linear HMMs) proves bounded-width transformers (`d=8` toy, `d=1536` `Gemma-4-E2B`) MUST use **nonlinear gating/threshold circuits** (Arm 1's `SwiGLU`/`GeGLU` `D3` & cross-Hessian commutator), while nonergodic direct-sum composition $\bigoplus_n T_n^{(x)}$ maps cleanly to Arm 1's parallel-branch positive cumulant ($\kappa_2 > 0$).
   - **Arm 2 (Superposition & Grokking):** Portal 361 (`§3.2–3.4`) independently documents SAE bimodal tiling and sparsity non-canonicality (`L0=10` collapse), reinforcing Arm 2's active geometric superiority over SAEs on dense/isotropic manifolds (`0.996 vs 0.000`). **Crucial `Law-5` Obstruction on Grokking:** Portal 362 proves Fourier circles arise purely from static translation-symmetric co-occurrence $M^\star$, so **Fourier geometry alone does NOT imply algorithmic grokking** — making Arm 2's `zero_wd` & `random_label` Welch controls (`KG_2_3`) indispensable.
   - **Arm 3 (`D_skew^tan` & `eta_NN`):** Portal 362's potential-based word embeddings have symmetric Jacobians ($D_{\text{skew}}^{\text{tan}} \equiv 0$) and cannot capture non-normal forward transport (`Gemma-4-E2B` `20.4x` Henrici drop at `L15..34`) or Arm 3C's `TDT_curl` vs `EAP` gap; conversely, Portal 361's centroid/DFT methods require known equivalence labels (`c,w,r`) and cannot serve as unsupervised circuit localizers.

---

## 4. `Foundation-0/ground0` Pure-`Init` Lean `4.36.0` Formalization Targets

Grounded against the live `Foundation-0/ground0` ledger (`1,203` theorems across `5` packages thru `S249`, with `2,457` `S250..S261` decls awaiting public origin push per `GROUND0_AND_REANCHOR_AUDIT.md`), Portals 361–362 surface **4 clean Pure-`Init` Lean `4.36.0` (`packages=[]`, 0 Mathlib) theorem packs** suitable for future `ground0` categories `05`, `06`, & `03`/`09`:

1. **`HankelRankLowerBound.lean` (`Portal 361`, Cat. `05`/`06`):** Formalize over `FieldQ` / `ZMod p` (no floats, no Mathlib) that any $d$-dimensional linear/GHMM realization $P(hf) = (\eta_\emptyset T_h)(T_f\mathbf{1})$ forces finite Krylov Hankel factorization $H = F G^\top$ with inner dimension $\le d$, proving $\operatorname{rank}_{\mathbb{F}_p}(H) \le d$ and nonergodic direct-sum Hankel sub-additivity / rank witness (`w=3, len 1..2 -> rank >= 5`), bridging `S248` lumpability and `S261` `FieldQ.lean`.
2. **`NonergodicBeliefSimplex.lean` (`Portal 361`, Cat. `05`):** Constructive rational/convex-simplex proof that block-diagonal transition operators $T^{(x)} = \bigoplus_{n=1}^N T_n^{(x)}$ preserve the normalized mixture decomposition $\eta = (w_1\boldsymbol{\eta}_1,\dots,w_N\boldsymbol{\eta}_N)$ ($\sum w_n = 1$) at every step without cross-block leakage (`w_n' \propto w_n (\boldsymbol{\eta}_n T_n^{(x)}\mathbf{1})`).
3. **`KroneckerWalshSpectral.lean` (`Portal 362 Thm. 5`, Cat. `06`/`07`):** Pure-`Init` algebraic proof of Eq. `(E.1)–(E.2)` & Theorem 5: exact $\log(1+s_r a_r b_r) = \alpha_r + \beta_r a_r b_r$ binary factorization over $a_r,b_r \in \{\pm 1\}$ + Walsh–Hadamard hypercube character orthogonality ($J_{\text{attr}}\psi_\emptyset = 2^d\psi_\emptyset$, $K_{\text{attr}}\psi_{\{r\}}=2^d\beta_r\psi_{\{r\}}$, $0$ for $|S|>1$) + exact Kronecker product eigenbasis decomposition, linking `S143` (`Pingala` hypercube) and `S247` (`Strassen` tensors).
4. **`BilinearGLGaugeObstruction.lean` (`Portal 362 App. B.2`, Cat. `03`/`06`):** Finite-dimensional matrix algebra extending `S261 Arm 1` (`BilinearCurl.lean` / `GaugeObstructions.lean`): $(W A)(W' A^{-\top})^\top = W W'^\top$ dual $GL(d)$ gauge invariance, contrasted with symmetric $WW^\top \implies D_{\text{skew}}^{\text{tan}} = 0$ vs asymmetric $WW'^\top$ spectral sign flip (`D = sign(\Lambda)`), explaining why $O(d)$ Procrustes fails without balanced covariance (`Q129-Arm3-D`).
   - **Boundary Disclosure:** Portal 362 Prop. 3 transcendental $\tan^{-1}(\sigma k_n)$ roots require `S260` `TrigCReal` interval enclosures rather than pure rational `QRat` identities.

---

## 5. Verification & Locked-Anchor Check
- `PREREG_Q129.md` untouched (`sha256:6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`).
- `PRIOR_ART_AND_GAP_AUDIT_Q129.md` untouched (`sha256:d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`).
- All synthesis/interpose/DAG files checked with `aletheia audit-check --safety-scan --include-host-hygiene` (`0` leaks, `0` raw home paths, `0` CRLF).
