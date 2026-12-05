# Portal Excavation, Interposition & Braid Report — Dec 05 Wave 3B (5 Clusters, 9 Sources)

**Target Portals:**
- **Cluster L (`Science Advances` local PDF):** `$HOME/Downloads/sciadv.aej6790.pdf` (`doi:10.1126/sciadv.aej6790`, Aimone 2026)
- **Cluster M (`arXiv:2611.15852v1`):** `https://arxiv.org/html/2611.15852v1` (Asadi, Chacko, Curtin, Mellors, Neil — *Nuclear Atomic Dark Matter*)
- **Cluster N (`arXiv:quant-ph/0412187` local PDF + arXiv):** `$HOME/Downloads/0412187v1.pdf` (`https://arxiv.org/pdf/quant-ph/0412187`, Aaronson 2004 — `PostBQP = PP`)
- **Cluster O (`arXiv:2305.13035v5`):** `https://arxiv.org/html/2305.13035v5` (Alabdulmohsin, Zhai, Kolesnikov, Beyer — `SoViT`)
- **Cluster P (`soketlabs/EKA-1` 26.3B `RASLNet`):** `https://soket.ai/reports/eka-1-technical-report.pdf`, `https://huggingface.co/soketlabs/EKA-1`, `https://aikosh.indiaai.gov.in/%68ome/models/details/eka_1_26b_1.html`, `https://soket.ai/research/eka_1`

**Method & Hard-Safety Compliance:** Aletheia Laws 1–5, `SOP-9`, `SOP-10`, `SOP-12`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`, `SOP-22`/`22b`; `0` CAPTCHA bypasses (all web targets `HTTP 200`); **`0` model weights downloaded from `soketlabs/EKA-1`** (HF API + `config.json` + `README.md` + `configuration_eka.py` + `modeling_eka.py` + technical report PDF only, `eka1_pdf.pdf` quarantined in `$HOME/.cache/portal_excavation_dec05_eqb/`); `0` raw PDFs or upstream repos copied into `expedition/`; `0` edits to `cartography/operator_cards.json`.

**Companion Deliverables:**
- Nested Link DAG (`SOP-18`, `SOP-9`, `SOP-10`): `scratch/LINK_DAG_DEC05_EKA_QPH_BIO.json`
- Isolated Candidate Operator Cards (`OPERATOR_CARD_V2`, provisional `portal:TMP_EQB_L..P`): `scratch/CARDS_PORTAL_DEC05_EKA_QPH_BIO.json`
- RO Native C11 `braid_hypergraph` Preview (`70 -> 75`): `scratch/braid_preview_dec05_eka_qph_bio.json`
- Independent Exact-$\mathbb{Z}/\mathbb{Q}$ Verifier: `scratch/verify_portal_dec05_eka_qph_bio.py` (`8/8` R5 controls PASS, `3x -I` bit-exact JSON stdout `cd7b05f9933ca4ed40441d93c7b8dc1e4df21ba44421123aac9e5d750931ce87`, `aletheia audit-check PASS`)
- Turn-0 7-Pillar Interposition JSONs (`SOP-19`): `scratch/interpose_dec05_eqb_{l_trace,m_nadm,n_postbqp,o_sovit,p_eka1}.json`

---

## 1. Executive Verdicts & License-First Quarantine Matrix

| Cluster / Temp Card ID | Primary Sources | License & Quarantine (`Law 4`) | Novelty & Oracle Tag | Verdict | Core Operator / Primary Obstruction |
|---|---|---|---|---|---|
| **Cluster L** (`portal:TMP_EQB_L_aimone_structure_trace`) | `sciadv.aej6790.pdf` (`10.1126/sciadv.aej6790`) | **CC-BY-4.0** (US Gov / Sandia `DE-NA0003525`); local extract RO | `N2` paper (`exact` complexity bounds + `empirical` tables) / `N1` `S102`/`Center-2` bridge | **VERIFIED** | Separates static graph $G_N=(N,S)$ (`|G_N|, T_\infty, H, R_T, K`) from realized execution trace $\Delta G_N(t)$ (`\Phi_S, \Lambda_S, C_{VS}`): no generic time/space advantage (`PRAM` Brent limit); event-driven energy advantage holds iff $\sum_t \|\Delta S(t)\| = o(\|S\| T)$. Omits substrate leakage & GPU warp divergence. |
| **Cluster M** (`portal:TMP_EQB_M_nadm_mirror_twin`) | `arXiv:2611.15852v1` | **CC-BY-4.0** (`arXiv` HTML `HTTP 200`); `0` public code (`NO_PUBLIC_CODE`) | `N2` physics (`heuristic` lattice fits + `exact` threshold inequalities) | **PARTIAL_OBSTRUCTED** | Mirror Twin Higgs + SUSY Twin Froggatt–Nielsen ($\epsilon_B/\epsilon_A \approx 2\text{--}3$) inverts $m_{u,B}>m_{d,B}$, yielding $\sim 5\text{ GeV}$ twin neutron DM + $0.01\text{--}20\%$ `naDM` up to $\mathcal{Z}_{\max} \lesssim 6$ and two-stage DAO ($k \sim 50$ vs $0.1\,h/\text{Mpc}$). Disputed heavy-$m_\pi$ $B_{D,B}$ lattice binding & `0` public Boltzmann code; `NO_FORCED_BRIDGE` to ML/silicon. |
| **Cluster N** (`portal:TMP_EQB_N_aaronson_postbqp_pp`) | `0412187v1.pdf` (`quant-ph/0412187`) | **arXiv perpetual license**; local extract + `/abs/` RO | `N2` theorem (`exact` $\mathbb{Q}(\sqrt{2})$ / algebraic proof) / `N1` `P451` precursor | **VERIFIED** | `Theorem 4` proves `PostBQP = PP` via $2^i$ dyadic ray sweep ($i \in [-n,n]$) giving exact $\mathbb{Q}(\sqrt{2})$ squared-overlap gap $\frac{3+2\sqrt{2}}{6} > 0.971 > \frac{1}{2}$, plus `Prop. 3` adaptive error-amplification wall & `Theorem 6` $L_p$ Born-rule ($p \ne 2$) isolation (`BQP_p = PP` for even $p \ge 4$). |
| **Cluster O** (`portal:TMP_EQB_O_sovit_shape_scaling`) | `arXiv:2305.13035v5` (`SoViT`) | **arXiv license**; `google-research/big_vision` **Apache-2.0** | `N2` empirical (`sampled` TPUv3 scaling) / **`N1` `H64` catch** | **PARTIAL_OBSTRUCTED** | Quasiconvex Eq. (2) + $O(D)$ star-sweep (`115` runs) gives exponents $s_{\text{MLP}} \approx 0.60 > s_{\text{depth}} \approx 0.45 > s_{\text{width}} \approx 0.22$; `SoViT-400m/14` `(1152, 27, 4304)` matches `ViT-g/14` (`1011M`) at `2.5x` fewer params (`428M`). Drops `-1.1 PQ` on dense panoptic (`43.7 vs 44.8`) and has **`gcd(1152, 4304) = 16`** (`4304 % 64 = 16`), breaking zero-pad `H64` alignment! |
| **Cluster P** (`portal:TMP_EQB_P_soket_eka1_raslnet`) | `soketlabs/EKA-1`, `eka-1-technical-report.pdf`, AIKosh, `soket.ai/research/eka_1` | **`Apache-2.0`** (HF `EKA-1`, GH `loop`/`coom`/`litgpt`); GH `eka-v1-technical-report` **unlicensed (quarantined)** | `N2` upstream (`8.93T` tok, SFT) / **`N1` Track 2B `8 GiB` proof & Table 12 catch** | **PARTIAL_OBSTRUCTED** | `26,300,483,392` params (`23` Mamba-2 + `23` Latent MoE `128E/6` + `6` MLA + `1` MTP), `256K` Indic Unigram, **`gcd = 64` exact** (`0`-pad vs vLLM Marlin `128`-pad PR #3). **Fits `100%`-GPU (`128/128` experts) @ `64K` on `8 GiB` RTX 3080 in `7.112 GiB` (`NVFP4` KV) or `7.280 GiB` (`BF16` KV!)** at `~$3.85` HF Jobs pack, blocked ONLY by `~105 LOC` `A3-MLA` + `LatentMoE` adapter gap! Also catches Table 12 `91.0M` vs `174.2M` latent-proj omission. |

---

## 2. Outbound Link DAG, Branches (`SOP-9`), Author Graphs (`SOP-10`) & `SOP-23`

Full machine-readable depth `0 -> 1 -> 2` DAG is persisted in `scratch/LINK_DAG_DEC05_EKA_QPH_BIO.json`. Key findings:
1. **Cluster L (`sciadv.aej6790.pdf`, Sandia NERL):** Outbound DOE plan + Sandia author graph (`sandialabs` on GitHub): `sandialabs/Fugu` (`BSD-3-Clause`, `43★`, `7` branches incl. `FuguDay2026`, `stdp`, `pr-16-checks`; open PR `#20` *"Learning brick"*), `sandialabs/NeuroFEM` (`BSD-3-Clause`, `10★`, `1` branch `main`, `0` PRs), `sandialabs/Whetstone` (`GPL-3.0`, `48★`), `sandialabs/HeatEquationNeuralSimulation` (`BSD-3-Clause`), and unlicensed `sandialabs/Neural-Random-Walker` (`NOASSERTION` — quarantined).
2. **Cluster M (`arXiv:2611.15852v1`):** Links to short companion letter `arXiv:2611.07195` (`HTTP 200`); `0` public GitHub or Hugging Face repositories released (`code_release_status: NO_PUBLIC_CODE_AUX_PDF_PLOTS_ONLY`).
3. **Cluster N (`quant-ph/0412187`):** Links to companion Aaronson preprints `quant-ph/0401062` (theoryspace island), `quant-ph/0402095` (`BQP/qpoly <= PP/poly`), `quant-ph/0412143` (PhD thesis Ch. 15), and directly anchors our existing card `portal:P451_aaronson_watrous_ctc_abel` (`arXiv:0808.2669`).
4. **Cluster O (`arXiv:2305.13035v5`):** Links to `google-research/big_vision` (`Apache-2.0`, `3,581★`, `5` branches incl. `lit_b16b_2`, `paligemma2_png`, `lb-gpylint`; `6` open PRs incl. `#193`, `#127`; contains `big_vision/configs/proj/scaling_laws/train_vit_g.py`) and deployed downstream as **`google/siglip-so400m-patch14-384`** (`799,333` monthly downloads) & `google/siglip2-so400m-*` (`654,164`+ monthly downloads).
5. **Cluster P (`soketlabs/EKA-1`):**
   - **HF `soketlabs` Org (`10` models, `8` datasets, `3` spaces):** `EKA-1` (`f563592e4ddbbdb1ec87258392860a3d52348caf`, `Apache-2.0`, `52.62 GB` single `model.safetensors`, `1,346` downloads, `44` likes, `1` branch `main`), `bhasha-7b-*`, `Indic-Llama-2-7b`, `pragna-1b*`, `gemma-3-dhvani`, datasets `indic_qna_v1`, `bhasha-sft`, `CoSHE-Eval`, `SARTHI-AgriData`.
   - **HF `EKA-1` Open Discussions & PRs (`SOP-9`, `5` open):** PR `#5` (docs table), `#4` (Artificial Analysis), **PR `#3` (`vllm_patch: unlock quantized FusedMoE (W4A16/FP8) + optional lossless 128-aligned Marlin padding`, links to `skhmn/EKA-1-W4A16-Marlin-24GB` & `github.com/sukhman31/eka1-24gb`!)**, `#2` (API access), `#1` (GGUF request).
   - **GitHub `soketlabs` Org (`14` public repos — License-First Quarantine):** `soketlabs/loop` (`Apache-2.0`, `38★`, `30` branches, `15` open PRs incl. `#125/#124` UTF-8 byte offset, `#114` llm-budget, `#111` 90% auto-compact), `soketlabs/coom` (`Apache-2.0` `LICENSE` verified while GH API reports `NOASSERTION`, `32★`, `3` branches), `soketlabs/litgpt` (`Apache-2.0`, `4` branches, `1` open PR `#2`), `soketlabs/realtime-console` (`MIT`); remaining `10` repos incl. **`soketlabs/eka-v1-technical-report` and `soketlabs/loop-technical-report` lack a `LICENSE` (`null`) and are strictly quarantined read-only (`0` bytes copied)**.
   - **`SOP-23` Upstream Opportunities:** (a) Report Table 12 `91.0M` vs `174.2M` (`fc2_latent_proj` omission) & release verified `H64` `.slqw v5` 8-GiB quant artifact (`<= 7.3 GiB` @ `64K`, zero-padding unlike PR #3's `128`-aligned Marlin padding!) on `soketlabs/EKA-1` (`Apache-2.0`) after Stage-1 GPU verification + `apros` prose pass; (b) `soketlabs/loop` (`Apache-2.0`) cross-pollination on PR `#111` (`90%` compaction vs Aletheia `SOP-20`/`CS-29`).

---

## 3. Stage A -> Stage B Exact-Operator Distillation & Cross-System Correspondences (`Laws 2–5`)

### <a id="cluster-l-aimone-structure-trace"></a>3.1 Cluster L: Aimone Structure-Trace Framework (`sciadv.aej6790.pdf`)
- **Stage A -> Stage B Reduction:** Strip biological/hardware labels (`neuron/synapse/spike/Loihi`) to a static instantiated computation graph $G_N = (N, S)$ (with per-node internal DAG $n = \{n_S, n_X, n_Y, n_E\}$ and time-unrolled DAG $G_N(T)$) paired with a dynamic input-dependent execution trace $\Delta G_N(t) = (\Delta N(t), \Delta S(t))$:
  1. **Classical Depth-Size Equivalence (`Table 1`, `Eqs. 10–16`):** $C_T(G_N; T) = \Theta(T_\infty(G_N(T)))$ and $C_S(G_N) = \mathcal{O}(|G_N|)$ match PRAM Brent bounds ($C_T \ge \max(T_\infty, T_1/p)$). **No generic asymptotic time/space advantage comes from neural/spiking structure alone.**
  2. **Trace-Activity Energy Law (`Eqs. 3–4, 28–30`):** Event-driven energy $C_E = e_N \sum_t |\Delta N(t)| + e_S \sum_t |\Delta S(t)|$ achieves sublinear scaling $o(|S|T)$ iff $\sum_{t=0}^{T-1} |\Delta S(t)| = o(|S|T)$ and $|\Delta N(t)| = \mathcal{O}(\sum |\Delta S(t)|)$. Dense activations ($\Phi_S = \Theta(1)$: `CG`, `PINN`, standard `ANN` at $\Phi_S=100\%$) remain $\Theta(|S|T)$ even when implemented with spikes.
  3. **Six Dimensionless Workload Metrics (`Eqs. 31–40`):** Structural homogeneity $H(t)$ (SIMD affinity), structural reuse $R_T(G_N) = T_1(G_N(T))/|G_N|$ (`500` in `NeuroFEM`), max fan-out $K(G_N) = \max \deg_S^+(n_y)$, activity intensity $\Phi_S = \frac{1}{|S|T}\sum_t |\Delta S(t)|$ (`5-10%` `NeuroFEM` vs `100%` `CG`/`PINN`), trajectory $\Lambda_S = \frac{1}{T-1}\sum_t (a_S(t+1)-a_S(t))$ (`-80%` `NeuroFEM`), and spatial variance $C_{\text{VS}} = \sqrt{\mathrm{Var}_s[p_s]}/\mathbb{E}_s[p_s]$ (`~1.0` `NeuroFEM`, `~2.1` wavefront SP, `~0` `CG`/`PINN`).
- **Exact Correspondences & `NO_FORCED_BRIDGE` Walls (`Law 5`):**
  - **`Track S102` (`MaleCNS v1.0`) & `Track S162`:** `S102` characterizes the exact static graph $G_N$ (`164,740` neurons, `25,568,639` edges, `124,039,080` synapses, mean out-degree `25568639/164740 = 155.21`, top-`0.5%` synapse share `1472611/12403908 = 11.8722%`, `8x8` signed inertia `[8,0,0]`). Aimone explains formally why static `S102` connectome metrics bound footprint $|G_N|$, fan-out $K$, and motif reuse $R_T$ (`M3_CentralComplex` recurrent ring vs `M2_MushroomBody` sparse expansion), yet cannot determine energy without measuring $\Delta G_N(t)$.
  - **`SiliQuant` / `HoloSphere` / `SiliSense`:** Sparse MoE (`EKA-1` routes `6/128 = 4.6875%` experts -> low $\Phi_S$, high Zipf $C_{\text{VS}}$) + `Center-2` cold `mmap` governor match Aimone's non-uniform $(R_T, \Phi_S, C_{\text{VS}})$ regime, whereas `sm_86` CUDA Tensor Cores require high $H(t) \approx 1$ (`SiliKernels` dense GEMM); Aimone's omission of leakage/thermal limits connects cleanly to `thread:02_dual_center_causal_endocrine` (`UNCONTROLLED_LAPTOP_ENERGY`).
  - **`NO_FORCED_BRIDGE` Wall:** Strictly **NO algebraic morphism** to `OptiFab` (`G^3` Kerr waveguides), `math0`, `incentre-lattices`, `point-charges`, or `Bayt al-Hikma` (`SOP-16` forbids anachronistic forcing).

### <a id="cluster-m-nuclear-atomic-dark-matter"></a>3.2 Cluster M: Nuclear Atomic Dark Matter (`arXiv:2611.15852v1`)
- **Stage B Primitives (`Eqs. 1–30, 56–74, 98–118`):**
  1. **$\mathbb{Z}_2$-Correlated Coincidence Mechanism:** Mirror Twin Higgs ($v_B/v_A \sim 3\text{--}9$) + SUSY Twin Froggatt–Nielsen ($\epsilon_B/\epsilon_A \approx 2\text{--}3$, leaving $y_t^A = y_t^B$ intact) inverts $m_{u,B} > m_{d,B}$, stabilizing $\sim 5\text{ GeV}$ twin neutrons (`TNDM`) while preserving $0.01\text{--}20\%$ charged `naDM` nuclei ($\mathcal{Z}_{\max} \lesssim 6$: D..C).
  2. **Asymmetric $\beta^+$ vs Electron-Capture Thresholds (`Eqs. 19–28`):** Nuclear $\beta^+$ stability requires $B_{X,B} - \max \sum B_{Y,B} > -\Delta m_{np,B} - m_{e,B}$, whereas post-recombination atomic stability against $p_B^+ + e_B^- \to n_B + \nu_B$ flips the sign by $+2 m_{e,B}$ ($> -\Delta m_{np,B} + m_{e,B}$). Since $B_{H,B}^e = \frac{1}{2}\mu_{\text{red},B}\alpha_B^2 < m_{e,B}$ ($\alpha_B^2/2 \approx 1/37538$ at SM $\alpha$), **twin hydrogen is unconditionally unstable**, yielding 7 late-time phases (`Table 2`).
  3. **Two-Stage DAO & $\Delta N_{\text{eff}}$ Bound (`Eqs. 59–68, 114`):** $\Delta N_{\text{eff}} = \frac{29}{7}(11/4)^{4/3}\xi^4$ yields $\Delta N_{\text{eff}} \in [319/12500, 5597/218750]$ (`~0.0255 < 0.17`) at $\xi = T_B/T_A = 1/5$. Strong $n_B\text{--}p_B$ drag couples 100% of TNDM to dark radiation until $k_{n_B p_B,\text{dec}} \sim 50\,h\,\text{Mpc}^{-1}$ ($T \simeq 0.6\text{ keV}$), followed by `naDM`-only oscillations down to $k_{\text{rec}} \sim 0.1\,h\,\text{Mpc}^{-1}$ ($500\times$ scale separation).
- **Exact Correspondences & `NO_FORCED_BRIDGE` Walls:**
  - **Strict `NO_FORCED_BRIDGE` Wall:** Zero algebraic morphism to `SiliQuant`, `HALO`, `OptiFab`, `S102`, `math0`, `incentre`, `point-charges`, or `Bayt al-Hikma`. Only clean **methodological** parallel (`Law 2` / `CS-09` bracket honesty): propagating unresolved heavy-$m_\pi$ lattice QCD di-nucleon brackets (`bound` $B_{D,B}^{\min}/B_{D,B}^{\max}$ vs `unbound`) across all downstream observables rather than committing to one brittle fit; plus missing public code (`PROSE_VS_KERNEL_VERIFICATION_GAP`).

### <a id="cluster-n-postbqp-pp"></a>3.3 Cluster N: `PostBQP = PP` & Born-Rule Isolation (`quant-ph/0412187`)
- **Stage B Exact Theorems:**
  1. **`Prop. 2 & 3` (Ledger Sum & Nonadaptive Boundary):** Universal `{Hadamard, Toffoli}` circuits (Shi) express amplitudes as $\alpha_z = \sum_i a_{z,i}$ ($a_{z,i} \in \mathbb{Q}$), deciding $\sum_{z\in 11*}\alpha_z^2 > \sum_{z\in 10*}\alpha_z^2$ via signed product ledger in `PP`. Intermediate postselections collapse via CNOT+ancilla `AND`, giving closure under `BQP^{PostBQP}_{k,\text{classical}}` nonadaptive reductions — **but failing adaptive queries**, where postselection can magnify exponentially small error $2^{-p(n)}$ arbitrarily!
  2. **`Theorem 4: PostBQP = PP` via Dyadic Ray Sweeping:** Sweeping $\beta/\alpha = 2^i$ across $2n+1$ integers $i \in [-n,n]$ on $|\phi_{\beta/\alpha}\rangle \propto \alpha s|0\rangle + \beta\sqrt{1/2}(2^n-2s)|1\rangle$ straddles $|+\rangle$ iff $s < 2^{n-1}$. Verified in exact $\mathbb{Q}(\sqrt{2})$ arithmetic in `verify_portal_dec05_eka_qph_bio.py`: `YES` worst-case squared overlap is $\frac{1}{2} + \frac{1}{3}\sqrt{2} \in [\frac{291421}{300000}, \frac{145711}{150000}]$ (`> 0.9714 > 0.985^2`) vs `NO` upper bound $\frac{1}{2}$ (`> 0.471` algebraic gap!), proving Beigel-Reingold-Spielman, Fortnow-Reingold, and `BQP` truth-table closure without rational-function machinery. *(Minor PDF erratum noted at line 243: second ket in $|\phi_{2^i}\rangle$ prints $|0\rangle$ instead of $|1\rangle$.)*
  3. **`Prop. 5` & `Theorem 6` ($L_p$ Born-Rule Isolation):** Invertible nonunitary gates yield `BQP_nu = PP`; deforming $|\psi|^2 \to |\psi|^p$ ($p \ne 2$) allows $H^{\otimes K}$ ($K = 2q(n)/|2-p|$) to rescale $S$ vs $\bar{S}$ mass by $2^{\pm q(n)}$, yielding `PP <= BQP_p <= PSPACE` (and `BQP_p = PP` for even $p \ge 4$ via $p$-tuple path expansion), isolating $p=2$ uniquely where $(2-p)=0$ cancels tensor amplification.
- **Exact Correspondences & `NO_FORCED_BRIDGE` Walls:**
  - **Direct Parent Morphism to `portal:P451_aaronson_watrous_ctc_abel` (`arXiv:0808.2669`):** `0412187v1` is `P451`'s direct ancestor (`PostBQP=PP` vs `BQP_CTC=PSPACE`); both share the exact error-magnification obstruction (`ADAPTIVE_POSTSELECTION_ERROR_BLOWUP` $\leftrightarrow$ `FIXED_POINT_CONDITIONING_DISCONTINUITY`) and exact-$\mathbb{Q}$ path-ledger splitting (`Prop. 2`, matching `detreduce127`).
  - **Dyadic Bracket Correspondence (`S20a` / `P440`):** Sweeping $\beta/\alpha = 2^i$ in $2n+1$ steps mirrors `Track S20a` (`point-charges`) interval isolation and `P440` 2-way dyadic CI bisection.
  - **`NO_FORCED_BRIDGE` Wall:** `PostBQP` / `BQP_p` are unphysical complexity probes — **NO hardware speedup** claimed for `OptiFab` or `SiliQuant`, and strict `SOP-16` firewall against `Bayt al-Hikma`.

### <a id="cluster-o-sovit-shape-scaling"></a>3.4 Cluster O: `SoViT` Quasiconvex Shape Scaling Laws (`arXiv:2305.13035v5`)
- **Stage B Exact Operator (`Eqs. 2–6`):** Decomposable loss $f_k(x_k, t) \sim \alpha_k x_k^{-a_k} + (\beta_k x_k^{b_k} + \xi_k) t^{-c} + \varepsilon_k$ is proved strictly **quasiconvex** in $x_k \in \mathbb{R}^+$, giving IsoFLOP optimum $x_k^\star(t) = O(t^{s_k})$ with $s_k = \frac{c}{b_k + a_k}$. An $O(D)$ **star-sweep** (`115` runs vs `>400` in Chinchilla) from unconstrained center `(1968, 40, 6144)` + interior small-compute grid anchor `(608, 10, 928)` yields invariant shape exponents:
  - Classification (`INet 10-shot`): $s_{\text{width}} = 11/50$ (`0.22`), $s_{\text{depth}} = 9/20$ (`0.45`), $s_{\text{MLP}} = 3/5$ (`0.60`), $c \approx 0.65 \pm 0.06$ (`params ~ t^0.40`, `2.5x` per `10x` FLOPs).
  - Multitask LiT Decoding: $s_{\text{width}} = 1/4$ (`0.25`), $s_{\text{depth}} = 49/100$ (`0.49`), $s_{\text{MLP}} = 31/50$ (`0.62`).
  - `SoViT-400m/14` `(1152, 27, 4304)` (`428M` params) matches `ViT-g/14` (`1011M`, `1011/428 = 2.36x` params, `3208/1374 = 2.33x` FLOPs at $518^2$) on `INet` (`90.3%` vs `90.2%`) and `LiT` (`82.2%` vs `82.4%`).
- **Obstructions & `SiliQuant`/`EKA-1`/`P443` Correspondences:**
  1. **`H64` Alignment Catch (`N1`):** `SoViT-400m/14` has **`gcd(1152, 4304) = 16`** (`4304 % 64 = 16 != 0`) and `SoViT-150m/14` `(880, 18, 2320)` has `2320 % 64 = 16`, breaking zero-padding `H64` tiles on `SigLIP-So400m` towers unless padded `+48` cols (`4304 -> 4352`) or lowered via `H16`.
  2. **Dense Spatial & Proxy Warnings:** Dense COCO panoptic (`43.7` vs `44.8 PQ`) degrades, small-scale optima shift across tasks (`Fig. 3`), and upstream metrics diverge from downstream accuracy (`Sec. 2`, reinforcing `P443` + `Cluster D` GCL).
  3. **`EKA-1` / `HoloSphere` Convergence:** `s_MLP > s_depth > s_width` mirrors `EKA-1`'s narrow `d=2688` backbone feeding `22.03B` sparse Latent MoE capacity and `HoloSphere`'s narrow-width `H16/Monarch2` design.

### <a id="cluster-p-soket-eka1"></a>3.5 Cluster P: Soket `EKA-1` 26.3B (`RASLNet`) & Track 2B `.slqw v5` + `A1..A4` Compatibility Audit
Inspecting `soketlabs/EKA-1` `config.json`, HF safetensors API metadata, `configuration_eka.py`, `modeling_eka.py`, and the 40-page technical report (`0` model weights downloaded) yields a **bit-exact** structural verification:

| Component | Exact Config / Layer Count | Verified Exact Parameters | Linear Dims & `gcd` | Track 2B `.slqw v5` + `A1..A4` Status |
|---|---|---|---|---|
| **Token Embedding (`CPU mmap`)** | `256000 x 2688` (untied Unigram) | `688,128,000` | `256000, 2688` (`gcd=64`) | **READY:** `MXFP8_G32` (`709.63 MB`) CPU `mmap` / `TokenPage` |
| **Untied LM Head (`VRAM`)** | `2688 x 256000` | `688,128,000` | `2688, 256000` (`gcd=64`) | **READY:** `E8_H64` (`8192`-row tiled GEMV) = `354.82 MB` |
| **Mamba-2 Mixers (`23L`)** | `64H x 64D`, `N=128`, `G=8`, `k=4` | `891,132,608` | `2688, 4096, 10304` (`gcd=64`) | **READY (`A2`):** Identical dims to `SiliNemotron-3.5`! State `47.62 MiB` FP32 |
| **MLA Attention (`6L`)** | Slots `{6,13,20,27,34,43}`, `32H`, `rq=512`, `rkv=256`, `rope=64`, `YaRN` (`16x->64K`), `QK-LN` | `110,956,800` | `2688, 320, 512, 256, 4096, 6144, 8192` (`gcd=64`) | **DELTA NEEDED (`A3-MLA`, `~80 LOC`):** `320`-elem compressed KV (`67.50 MiB` NVFP4 / `240.0 MiB` BF16 @ `64K`!) + Megatron even/odd->halves YaRN |
| **Latent MoE (`23L`)** | `128E / top-6`, `d_lat=1344`, `d_int=1856`, `SwiGLU`, `1` shared (`3712`), FP32 sigmoid bias | `22,031,106,048` routed + `688,472,064` shared + `174,222,976` latent/router | `2688, 1344, 1856, 3712, 128` (`gcd=64`) | **HYBRID:** `SwiGLU` & `E8/D4_SHIFT256_H64` READY; **DELTA NEEDED (`LatentMoE`, `~25 LOC`)** for `2688<->1344` proj + `RMSNorm` |
| **Auxiliary MTP (`1L`)** | DeepSeek-V3 style `eh_proj` + `1` MLA + `1` Latent MoE | `1,028,334,208` | `2688, 5376, ...` (`gcd=64`) | **STRIPPABLE** (like `Nemotron-3.5` / `Qwen4`), or optional VRAM draft |
| **Total / Active** | `52L` + `1` MTP (`26.30B` / `25.27B` backbone) | **`26,300,483,392`** (`3,072` F32 + `26,300,480,320` BF16), active **`3,585,623,232`** | **Global `gcd = 64`** | **Table 12 Audit Catch:** Prose states `91.0M` (`91,004,928` = `fc1+router` only), omitting `fc2_latent_proj` (`true = 174,222,976`)! |

**Exact 8 GiB RTX 3080 Fit & HF Jobs Cost (`verify_portal_dec05_eka_qph_bio.py`, `0` Floats):**
- **Zero-Padding `H64` Advantage over vLLM Marlin (`PR #3`):** `1856 % 128 == 64` and `1344 % 128 == 64` broke vLLM Marlin `W4A16` (`min_thread_k=128`), forcing PR #3 to pad weights; `sili-vertical` `H64` (`D4_SHIFT256_H64`, `E8_H64`) fits `EKA-1` with **zero padding**.
- **`100%` GPU-Resident (`128/128` Experts in VRAM, `0` Cold Misses!) at Full `64K` Context (`65,536` tok):**
  - `gpu_sens` (`1,864,787,136` @ `E8_H64`) + `gpu_lmh` (`688,128,000` @ `E8_H64`) + `gpu_moe` (`22,031,106,048` @ `D4_SHIFT256_H64`) + Mamba-2 FP32 state (`49,930,240 B`) + runtime overhead (`331 MiB`):
  - With **`NVFP4` MLA KV (`1,080 B/tok`, `67.50 MiB` @ `64K`):** Total VRAM = **`7,636,147,187 B` (`7.112 GiB`)**, leaving **`+602.4 MiB` (`631,664,857 B`) headroom** below `7.700 GiB`! Archive size `7.35 GiB`, Host RAM `1.16 GiB`.
  - With **Uncompressed `BF16` MLA KV (`3,840 B/tok`, `240.00 MiB` @ `64K`!):** Total VRAM = **`7,817,026,547 B` (`7.280 GiB`)**, STILL leaving **`+429.9 MiB` (`450,785,497 B`) headroom** below `7.700 GiB`!
- **Estimated HF Jobs Pack Cost:** `1.40 hr` (`84 min` cap) on `rtx-pro-6000` (`$2.75/hr`) = **`$3.85`** (`77/20` exact USD).
- **Verdict:** **`EKA-1-26B` IS a premier flagship multilingual/Indic/GlobalSouth/Code `.slqw v5` candidate (`silieka1_26b_v2`)** — adding `~105 LOC` (`A3-MLA` + `LatentMoE`) unlocks both `EKA-1` (`100%` VRAM @ `64K`, `Apache-2.0`) AND `Mistral-Small-4-119B` (`PHASE2_NVME_MLA`).

---

## 4. Turn-0 7-Pillar Interposition (`SOP-19`) & RO Native C11 `braid_hypergraph` Preview (`70 -> 75`)

- **7-Pillar Interposition (`portal_ingest_interpose.py`):**
  - `l_trace`: `4/7` pillars (`optimization_quantization(2)`, `architecture_silicon(1)`, `bio_connectome(1)`, `physical_engineering(1)`); RAG hits `track-s79`, `tradition:T1_islamicate_golden_age`, `track-s78`.
  - `m_nadm`: `1/7` (`optimization_quantization(1)`); RAG hits `tradition:T7`, `track-s197`, `track-s20b`, `holosphere`.
  - `n_postbqp`: `2/7` (`pure_math_formal(2)`, `architecture_silicon(1)`); RAG hits `cave-expedition`, `permutation-sums`, `tradition:T1`.
  - `o_sovit`: `0/7` regex hits (domain-stripped quasiconvex terminology bypassed regex; RAG hits `tradition:T1`, `cave-expedition`, `track-s133`).
  - `p_eka1`: `3/7` (`architecture_silicon(4)`, `optimization_quantization(1)`, `verification_swarm(1)`); RAG hits `track-s79`, `track-s123` (speculative MTP), `track-s183` (`Inkling-2-Mini`).
- **RO Native `braid_hypergraph` Preview (`libbraid_hypergraph.so`, `70 -> 75` cards, `17/32` hazards, `C11 FNV-1a=0x9f88a0d38efb7375`, `100%` C11=Py parity):**
  - **Counts (`70 -> 75`):** Pairs `194 -> 226` (`+32`), Triples `235 -> 287` (`+52`), `2-hop` `223 -> 361`, `3-hop` `210 -> 429`, Rejections `5 -> 15` (`+10` new space-firewall rejections), Unresolved `27 -> 30`, DI-flagged `318 -> 699`.
  - **Top Constructive New Pairs (`Smith EV/cost`):**
    1. `253/8` (`31.625`): `portal:P444 -> TMP_EQB_P` (`PROSE_VS_KERNEL_VERIFICATION_GAP`, `DI=[]`)
    2. `3113/100` (`31.130`): `thread:14_halo -> TMP_EQB_P` (`PROSE_VS_KERNEL_VERIFICATION_GAP`, `DI=[]`)
    3. **`154/5` (`30.800`): `TMP_EQB_N -> portal:P451_aaronson_watrous_ctc_abel` (`FIXED_POINT_CONDITIONING_DISCONTINUITY`, `DI=[FIXED_POINT_CONDITIONING_DISCONTINUITY]`)**
    4. `768/25` (`30.720`): `study:aletheia_sop12_formal -> TMP_EQB_P` (`PROSE_VS_KERNEL_VERIFICATION_GAP`, `DI=[]`)
    5. `4572/175` (`26.126`): `thread:02_dual_center -> TMP_EQB_L` (`UNCONTROLLED_LAPTOP_ENERGY`, `DI=[]`)
    6. `17952/725` (`24.761`): `TMP_EQB_P -> thread:07_p438_goedel_prover_v3_guard` (`BF16_KV_8GB_OOM`, **`DI=[TWO_BPW_SERIAL_LOOP_NOISE]`**)
  - **Top New Triples:** `3564/125` (`28.512`): `TMP_EQB_N + P451 -> tradition_t1_bayt_al_hikma` (`DI=[ANACHRONISM_BRIDGE_HAZARD, FIXED_POINT_CONDITIONING_DISCONTINUITY]`); `24552/875` (`28.059`): `TMP_EQB_N + thread:09_detreduce -> tradition_t1_bayt_al_hikma`.
  - **Destructive-Interference & Space-Firewall Walls (`+10` Caught):**
    - `ERR_SPACE_FIREWALL_MISMATCH_BOUNDED_GRAPH_BUS` blocks `TMP_EQB_M`/`TMP_EQB_N` from `thread:14_halo` and `track_s175d`, and `TMP_EQB_O` from `P443`; `ERR_SPACE_FIREWALL_MISMATCH_CAUSAL_DAG` blocks `TMP_EQB_L`/`TMP_EQB_O` from `Bend/HVM2`; `ANACHRONISM_BRIDGE_HAZARD` walls `TMP_EQB_N`/`TMP_EQB_L` from `Bayt al-Hikma`; `TWO_BPW_SERIAL_LOOP_NOISE` forbids pairing `2.125 bpw` `EKA-1` with `K=2` serial loops.

---

## 5. `SOP-12` Preregistered Stage-1 Hypotheses (Matched Nulls + Kill Gates)

1. **`EXP-Q-P463-EKA1-MLA-SLQW5` (Cluster P -> Track 2B `.slqw v5` + `A3-MLA` + `LatentMoE`):**
   - *Hypothesis:* Adding `A3-MLA` (`~80 LOC`) + `LatentMoE` (`~25 LOC`) to `sili-vertical` v2 packs `soketlabs/EKA-1` (`D4_SHIFT256_H64` MoE + `E8_H64` Sens/LMH + `BF16`/`NVFP4` MLA KV) `100%`-GPU (`128/128` experts) at `64K` in `<= 7.30 GiB` VRAM (`$3.85` HF Jobs pack) with `<= 1.8%` PPL delta on English/Indic (`hi`/`bn`/`ta`)/code and `0` padding overhead vs vLLM Marlin.
   - *Matched Nulls:* Unpadded naive `vLLM` Marlin `W4A16` (fails `1856 % 128 = 64`), `128`-padded Marlin `W4A16`, and uniform `BF16` (`48.23 GiB` OOM on 8 GiB).
   - *Kill Gates:* `KG-1`: C11 `A3-MLA` / `LatentMoE` max parity diff `> 1e-4` vs `modeling_eka.py` BF16 ref (`ASan+UBSan` clean); `KG-2`: `7.700 GiB` VRAM exceeded @ `64K`; `KG-3`: Post-`LoRA-K1` PPL degrades `> 3.0%` or GSM8K drops `> 5 pp` vs BF16.
2. **`EXP-Q-P464-SOVIT-H64-ALIGN` (Cluster O -> `SigLIP-So400m` `H64` Padding vs `H16` Ablation):**
   - *Hypothesis:* Quantizing `SigLIP-So400m` (`4304 % 64 = 16`) with `+48`-col zero-padding under `H64` vs native `H16` (`4304 % 16 = 0`) achieves equal SQNR (`within 0.1 dB`) while `H64` outperforms `H16` in `sm_86` GEMV throughput (`>= 1.15x`) when `mlp_dim` is constrained to `4352` (`gcd=64`) during shape scaling.
   - *Matched Nulls:* Unpadded `H64` (fails alignment), unrotated `INT4`, and `4304 -> 4352` padded `H64`.
   - *Kill Gates:* `KG-1`: Zero-pad `+48` columns cause nonzero parity drift `> 1e-6` vs unpadded GEMV; `KG-2`: `H64` padded throughput `< 1.0x` `H16`.
3. **`EXP-Q-P465-TRACE-SPARSE-MOE-GOVERNOR` (Cluster L -> Aimone Metrics on `SiliQwen-4` / `EKA-1` + `Center-2`):**
   - *Hypothesis:* Logging Aimone's empirical trace intensity $\Phi_S$ (cold expert activation rate) and spatial CV $C_{\text{VS}}$ (expert skew) predict `Center-2` `MADV_WILLNEED` PCIe hit-rate gains more accurately ($R^2 \ge 0.80$) than static graph footprint $|G_N|$ alone, while holding laptop thermal/power constant under `SomaticCenter2Controller`.
   - *Matched Nulls:* Uniform-random cold expert traces ($C_{\text{VS}} \approx 0$), static-only footprint predictor, and unthrottled no-Center-2 baseline.
   - *Kill Gates:* `KG-1`: Trace $(\Phi_S, C_{\text{VS}})$ correlation $R^2 < 0.60$ on real token traces; `KG-2`: Static footprint predictor matches or beats trace predictor.
4. **`EXP-Q-P466-POSTBQP-DYADIC-LEAN436` (Cluster N -> Pure-`Init` Lean `4.36.0` Formalization of `Theorem 4` Gap):**
   - *Hypothesis:* The exact $\mathbb{Q}(\sqrt{2})$ separation $\frac{3+2\sqrt{2}}{6} > \frac{97}{100} > \frac{1}{2}$ and finite-$n$ dyadic ray-straddling lemma (`Theorem 4` core) compile in Pure-`Init` Lean `4.36.0` (`ZSqrt2` exact integers, `0 sorry`, `0 native_decide`, `[]` axioms).
   - *Matched Null:* Invalid negative-count quadrant witness $s \ge 2^{n-1}$ (`Theorem 4` `NO` branch) verified strictly `<= 1/2`.
   - *Kill Gates:* `KG-1`: Any `sorry` or non-standard axiom; `KG-2`: Non-empty `leanchecker` discrepancy.

---

## 6. Verification Receipts (`audit-check PASS`, `3x -I` Bit-Exact)

- `scratch/PORTAL_DEC05_EKA_QPH_BIO_REPORT.md`: *(this report; verified via `aletheia audit-check --safety-scan` post-write)*
- `scratch/CARDS_PORTAL_DEC05_EKA_QPH_BIO.json`: `sha256: 8181aa9b65c5b776293d85347b7222db8aecd0c17105b9ee01e9cf09b452cb05` (`aletheia audit-check PASS`)
- `scratch/LINK_DAG_DEC05_EKA_QPH_BIO.json`: `sha256: fa8491007b95964fba5d208514cd0007331df3bf13920927d061236098eaff9b` (`aletheia audit-check PASS`)
- `scratch/braid_preview_dec05_eka_qph_bio.json`: `sha256: 06bd7151a71dae54b4d1dceff10e75abff86cf0493a89a75d9ede54af8fe3acb`
- `scratch/verify_portal_dec05_eka_qph_bio.py`: `8/8` R5 controls PASS, `3x -I` JSON stdout `sha256: cd7b05f9933ca4ed40441d93c7b8dc1e4df21ba44421123aac9e5d750931ce87`, `payload_sha256: d5de5be41d43c7b817e489fbccfb537454534a55b27f8f8e5c9f436cdd42b759` (`aletheia audit-check PASS`)
