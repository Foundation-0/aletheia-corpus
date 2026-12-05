# Portal 440 Deep Excavation & Exact Verification: Sliced Amortized OT (`arXiv:2604.15114v2`) + OpenReview `gLFhs8AKyU` (`ASCollab`) + KL-Free OPD (`arXiv:2609.33791`)

**Portal ID:** `P440` | **Date:** `2026-12-05 UTC` | **Protocol:** Laws 1–5, `SOP-7/9/10/12/16/18/19/22/23`, `H4` (Zero Claude on ML/quant/OT/inference), `WEIGHTS=0`, `$0.00` CPU-only pure-stdlib verification.  
**Novelty Grade (`Law 4`):** `N0` (external published/preprint portals) + **`N1`** (4 new exact-$\mathbb{Q}$ $f$-divergence/TV/Hockey-Stick/Band-$L_1$ theorems refuting `2609.33791` causal interpretations + `16` verified `SOP-23` code/paper catches across all 3 portals).

---

## 1. Linked Endpoint Inventory, License Quarantine, & First-to-Push Precedence (`SOP-9/10/18`, `#6431`)

Prior-hit check against `cartography/frontier_portals.md` and `cartography/EXPERIMENTATION_QUEUE.md`: **0 prior hits** across all IDs, authors, and methods (100% net-new portal cluster).

| Sub-Portal | Primary Sources & HEAD SHA | Venue / Status | License & Quarantine (`SOP-10`, `WEIGHTS=0`) | Branches / PRs / Issues / CI | First-to-Push UTC Precedence (`#6431`) |
|---|---|---|---|---|---|
| **P440a** (`2604.15114v2`) | *Amortized Optimal Transport from Sliced Potentials* (Minh-Phuc Truong, Khai Nguyen) + `tmp0810/Sliced-Amortized-OT @ 59234586542d905d951eae1af7b03566733e528f` | NeurIPS 2026 (25 pp., HTML `v2`) | Paper: `arXiv nonexclusive-distrib 1.0`. Repo: **`license: null` — STRICT ZERO-COPY QUARANTINE** (analyze only). Sibling `tmp0810` repos `Extended_Amortized_OT`, `LSOT_GMM` (`codex/fix-barycenter-avg-grid`, `main`, `master`), `LM-KD` (`NOASSERTION`) quarantined; `tmp0810.github.io` is `MIT`. | `1` branch (`main`), `0` PRs, `0` issues, `0` releases, `0` CI workflows | **PORTAL PUSHED FIRST** (`GH created 2026-03-05T09:37:46Z`, `arXiv v1 2026-04-16`, `pushed 2026-09-27T02:38:13Z` vs our earliest `Foundation-0`/`siliquant` repos `2026-10-11..11-15`; `+197–220d` earlier). |
| **P440b** (`gLFhs8AKyU`) | *Open-Ended Scientific Discovery and the Social Dynamics of Evolving Agent Networks* (Tennison Liu, Silas Ruhrberg Estévez, Rob Davis, Ryan M Sheridan, David L. Bentley, Mihaela van der Schaar); public preprint `arXiv:2510.08619v1` (*Hypothesis Hunting with Evolving Networks of Autonomous Scientific Agents*) + `vanderschaarlab/Ascollab-Discovery-Platform @ d9ca5f12490495f371835feef228185c740862bb` | NeurIPS 2026 Poster (`gLFhs8AKyU`: direct OpenReview PDF/API returned **`403 ChallengeRequiredError` — NOT bypassed** per anti-bot policy; excavated via official `arXiv:2510.08619` + official NeurIPS 2026 GitHub repo) | Paper (`2510.08619`): **`CC-BY-4.0`**. Repo (`Ascollab-Discovery-Platform`): **`Apache-2.0`** (clean!). Org `vanderschaarlab` mixes `Apache-2.0`/`MIT` (`SeqMaestro`, `synthcity`, `Datagnosis`, `hyperimpute`) with `NOASSERTION`/`null` (`mlforhealthlabpub`, `ml-as-prostate-cancer` — quarantined). | `1` branch (`main`), `0` PRs, `0` issues, **`1` CI workflow** (`.github/workflows/tests.yml`) | **PORTAL PUSHED FIRST** (`arXiv:2510.08619v1 2025-10-08T08:47:07Z`, `GH pushed 2026-11-05T18:41:56Z` vs `Foundation-0/aletheia@6a6c1af8 2026-11-21T01:48:05Z` & `track-s31 2026-11-23`; `+408d` preprint / `+15.3d` repo). |
| **P440c** (`2609.33791`) | *Do We Really Need KL Divergence for On-Policy Distillation of Large Language Models?* (Wenze Lin, Jiyuan Long, Jiale Zhao, Shenzhi Wang, ..., Gao Huang; LeapLab Tsinghua) + `LeapLabTHU/KL-Free-OPD @ 98f57414ac6e1e9d8141f1a01cae8d4a0f23f21e` | arXiv preprint (`2026-09-27`) | Paper: `arXiv nonexclusive-distrib 1.0`. Repo: **SPLIT-LICENSE QUARANTINE** — root repo & custom launchers/eval scripts are **`license: null` (strict zero-copy quarantine)** while embedded `verl/` carries `Apache-2.0` (`LICENSE` + file headers in `binary_opd.py`, `mopd_routing.py`). Sibling `LeapLabTHU` repos `OPDVR`, `limit-of-RLVR`, `Transformer-to-TTT` (`null`) & `Simple-WAM` (`NOASSERTION`) quarantined; `Absolute-Zero-Reasoner`, `ViTTT`, `AdaptiveNN`, `RvR` (`MIT`) and `ExpeL`, `OVM3D-Det`, `UltraBot` (`Apache-2.0`). | `1` branch (`main`), `0` PRs, `0` issues, `0` root CI workflows | **PORTAL PUSHED FIRST** (`arXiv v1 2026-09-27`, `GH pushed 2026-09-27T17:21:55Z` vs `siliquant 2026-11-15T21:22:52Z` & `siliqwen 2026-11-27T17:11:48Z`; `+49–61d` earlier). |

**Net-New Precedence Note:** While all three external portals published first, our **4 exact-$\mathbb{Q}$ theorems** (`BinaryOPD = -grad L1`, `ALL+1(A+B) == ALL-1(C)` baseline invariance refuting `2609.33791` Section 5, `Verifier-Aligned == Verifier-Conflicted = Half-TV` refuting Appendix B, `C-MOPD = Band-L1`), our exact algebraic proof of `Sliced-Amortized-OT`'s doubled-Sinkhorn objective distortion (`Catch S1`), and our exact 2-way dyadic variance collapse proof for `ASCollab` (`Catch A1`) are **net-new verified results**.

---

## 2. Own-Terms Core Decomposition & Turn-0 Domain-Stripped Interposition (`SOP-19` / `SOP-16`)

### Own-Terms Structural Primitives (`OWN_TERMS_FIRST`)
1. **P440a (`2604.15114v2`):** Predicts discrete entropic Kantorovich potentials $\hat{f}_\omega = \sum_{l=1}^L \omega_l f^\star_{\theta_l}$ linearly from $L$ closed-form 1D sliced OT potentials (`RA-OT` via ridge least-squares against Sinkhorn ground-truth potentials; `OA-OT` via gradient optimization of the Kantorovich dual), keeping parameter count $|\omega|=L$ atom-count-independent (enabling multi-resolution transport, warm-starting Sinkhorn, Altschuler polytope rounding, and mini-batch OT-CFM).
2. **P440b (`gLFhs8AKyU` / `ASCollab`):** Distributed multi-agent LLM research community (`N=16` agents across GPT-4o/GPT-5/DeepSeek, `T=40` rounds, Docker Python sandbox) combining FAISS cumulative/Markovian public paper archives with citation boosting (`w_cit=0.1` on `_minmax` scores), 25 regex/embedding review metrics, `K=2` peer review, `L=4` meta-review tournaments, and pairwise LLM-judge `AutoRanker` comparisons evaluated via `stat_tests.py`.
3. **P440c (`2609.33791`):** Replaces reverse-KL token rewards $\ell_t = \log(\pi_T(o_t)/\pi_\theta(o_t))$ in on-policy distillation with `BinaryOPD` ($r_t = \operatorname{sign}(\ell_t) \in \{-1,0,+1\}$), tests thresholded `ALL+1` / `ALL-1` token subsets (`A: \ell_t > \epsilon`, `B: |\ell_t| \le \epsilon`, `C: \ell_t < -\epsilon`, $\epsilon=0.8$), and introduces `C-MOPD` consensus multi-teacher vetoing (`r_t = +1` if $\ell_{k^*}>0$ and $\min_{k\neq k^*} \ell_k > -\epsilon$; mirror for $-1$; else $0$).

### Turn-0 Interposition Receipt (`scratch/INTERPOSE_OT_OPENREVIEW_CLUSTER.json`, `sha256: 79a53372444dac48...`)
`portal_ingest_interpose.py` hit **`5/7` pillars** (`optimization_quantization`, `physical_engineering`, `pure_math_formal`, `architecture_silicon`, `verification_swarm`; misses: `bio_connectome`, `historical_heritage`) with `15` RAG hits (`Foundation-0/ramanujan`, `cave-expedition`, `track-s50`, `track-s123`, `track-s85`, `track-s146`, etc.). Applying strict **Law 5 (`NO_FORCED_BRIDGE`)**:

| Pillar | Turn-0 Hit | Law-5 Verdict | Exact Operator / Obstruction Basis |
|---|---|---|---|
| **Optimization & Quantization (`SiliQuant`/`SLQW4PLE`)** | Yes | **SPLIT: `KILL` on `D4` OT quant; `PROMOTE` `C-MOPD(0.8)`** | Suite 4 empirically **kills** Sliced-Amortized-OT for `D4` codebook transport (`0/5` warmstart wins, `+7.31%` MSE penalty vs `O(d)` Babai); `C-MOPD(0.8)` Band-$L_1$ trust-region **promoted** for multi-teacher quantized student recovery (`PostTrain-KN`). |
| **Architecture & Silicon (`HoloSphere`/`SiliQwen-4`)** | Yes | **PROMOTE (`P440c` multi-teacher OPD)** | `C-MOPD(0.8)` directly governs multi-teacher (Math+Code) on-policy distillation of `SiliQwen-4` / `Inkling-2` students without single-teacher forgetting or $\epsilon=0$ dead-zone freeze (`87.3%` zero-mass). |
| **Pure Math & Formal Proofs (`math0`/`quotient-lp`)** | Yes | **PROMOTE (Exact-$\mathbb{Q}$ $f$-div & dyadic proofs)** | 4 exact-$\mathbb{Q}$ `Fraction` theorems on `TV`/Hockey-Stick/Half-TV/Band-$L_1$ subgradients + exact `2/1`, `17/1`, `25/1` dyadic U-statistic variance identities (pure-`Init` Lean-formalizable). |
| **Verification & Swarm Governance (`Aletheia`/`HALO`)** | Yes | **PROMOTE (`P440b` direct bridge)** | `ASCollab` exposes exact failure modes (1-way dyadic CI collapse, regex Goodharting, Matthew-effect citation lock-in) that `Aletheia`'s exact-operator & R5 gates eliminate; 2-way pigeonhole CI directly upgrades pairwise LLM-judge harnesses. |
| **Physical & Manufacturing (`OptiFab`)** | Yes (keyword) | **`NO_FORCED_BRIDGE`** | Turn-0 `"flow matching"` / `"structural"` keyword hit carries no exact operator isomorphism to OptiFab physical manufacturing constraints. |
| **Biological & Connectome (`S102` MaleCNS)** | No | **`NO_FORCED_BRIDGE`** | Although `ASCollab` runs case studies on TCGA cancer cohorts, its operator is LLM social-network peer review, not biological connectome graph conductance. |
| **Historical Heritage (`Bayt al-Hikma`, `SOP-16`)** | No | **`NO_FORCED_BRIDGE`** | Zero exact algebraic operator bridge (conceptual resemblance between peer-review disputation and classical *munāẓara* is strictly historical context, not an operator claim). |

---

## 3. Independent Zero-Shared-Code Exact & Empirical Verification (`3x -I` Bit-Exact)

**Verifier:** `scratch/verify_ot_openreview_cluster.py` (`sha256: a1db0f114c8696487a6fa6c99332e0c0cc08b516d546a1bd901ad7fd61191efa`, pure Python stdlib, `0` external deps, `0` bare `assert`s, `0` shared code with any quarantined repo).  
**3× `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** **BIT-EXACT PASS**  
- `payload_sha256`: `fc483aa2899d910d549a0d850a4a4adc9b2334b9e9574d31bdc2d6c35135df3e`  
- `envelope_sha256` (`scratch/ot_openreview_cluster_verify.json`): `1900689d400573c3b2f3f1b890d3bf39f215023721e922393bf5dad2d1b434f6`  
- **`R5` Negative Controls:** **`8/8 PASS`** (`FAIL_DUP_KEY`, `FAIL_NONFINITE_FLOAT`, `FAIL_UNDERFLOW_FLOAT`, `FAIL_MARGINAL_SWAP_DIM`, `FAIL_ENTROPY_DUAL_MISMATCH`, `FAIL_ONE_SIDED_DYADIC_CI`, `FAIL_EFFECT_SIZE_NONMONOTONE`, `FAIL_TV_BASELINE_INCONSISTENCY`).

### Suite 1 — `arXiv:2604.15114v2` (`Sliced-Amortized-OT`)
- **Break-Even Tables 18–20 (Exact `Fraction`):** `RA-OT` vs scratch `212000/6181 = 34.30` (rep. `34`), `OA-OT` vs scratch `1668000/12187 = 136.87` (rep. `137`), `Meta-OT` vs scratch `620500/2603 = 238.38` (rep. `238`); `RA-OT` vs `Meta-OT` `412375/407 = 1013.21` (rep. `1013.5` from unrounded ms), `OA-OT` vs `Meta-OT` `2055000/3431 = 598.95` (rep. `599.2`). Arithmetic consistent.
- **Core Mechanism Verified (5 blind seeds, $6\times 6$ grid, $\varepsilon=0.05$, $L=16$, clean-room NW-corner 1D potentials):**
  - Fair 1-step `RA-OT` beats cold-start (`5/5` seeds, Plan RMSE `0.00066043` vs `0.00343111` — **`5.20×` lower**) and beats matched shuffled-potential null (`5/5`, `0.00348006` — **`5.27×` lower**).
  - Warm-starting Sinkhorn cuts iterations to `0.8883×` (`-11.2%`); Altschuler rounding drops marginal $L_1$ error from `0.16958 -> <= 1e-16` while ALSO cutting Plan RMSE (`0.00066043 -> 0.00046356`).
- **Exact Reproduction of Confounds & Bugs:**
  - Code's extra row+col Sinkhorn step (`Catch S2`) artificially drops Plan RMSE an additional **`-39.1%`** (`0.00066043 -> 0.00040227`, `5/5` seeds) relative to fair 1-step inference!
  - `10×` $\varepsilon$ mismatch (`Catch S3`) inflates Plan RMSE **`2.89×`** (`0.00191125` vs `0.00066043`).
  - `J_code(f)` exact doubled-Sinkhorn identity (`Catch S1`) holds with **`0.0` error** (`total_sum - 1 = 0.0`), shifting the 1D linear-subspace maximizer (`w*_code = 0.2541` vs `w*_true = 0.2577`, shift `0.0036`).
  - `emd1D_dual` clamping (`Catch S5`): exact on strictly positive weights (`L2 = 1.3e-11` vs NW-corner — honest confirmation!), but **collapses ALL trailing zero-mass atoms to `0.0` gradient** on sparse supports (`nw_trailing_atom_gap = 0.32`, `L2 = 0.1453`).

### Suite 2 — `arXiv:2609.33791` (`BinaryOPD` / `ALL+1` / `C-MOPD` / `Verifier-Conflicted`)
All **4 exact-$\mathbb{Q}$ theorems** verified with `diff == 0` over rational probability simplices:
1. **Theorem K-1 (`BinaryOPD = Exact Total Variation Subgradient`):**
   $$\mathbb{E}_{a\sim \pi_\theta}\!\left[\operatorname{sign}(\pi_T(a)-\pi_\theta(a))\nabla_z\log\pi_\theta(a)\right] = -\nabla_z\|\pi_\theta - \pi_T\|_1 = -2\nabla_z \operatorname{TV}(\pi_\theta, \pi_T).$$
   `BinaryOPD` is NOT heuristic magnitude-free feedback — it is exact subgradient descent on the $L_1$/TV $f$-divergence ($f(u)=|u-1|$), which also explains its **`2.73×` higher near-optimum chatter** (`0.016045` vs `0.005875` for smooth reverse-KL) at the non-smooth $\pi_\theta = \pi_T$ kink.
2. **Theorem K-2 (`Hockey-Stick + Score-Baseline Invariance` — Refutes Section 5 Group-B Causal Claim):**
   - `ALL+1(A)` $= -\gamma^{-1}\nabla E_\gamma(\pi_T\|\pi_\theta)$ and `ALL-1(C)` $= -\nabla E_\gamma(\pi_\theta\|\pi_T)$ (exact Hockey-Stick divergences, $\gamma=e^\epsilon$).
   - Because $\sum_a \nabla \pi_\theta(a) = 0$, **`ALL+1(A+B) == ALL-1(C)` IDENTICALLY** (`diff=0`, reward variance inflated by $(1-p_C)/p_C = 3/1$ on our witness and $\sim 20\times$ at $p_C=5\%$), **`ALL-1(B+C) == ALL+1(A)` IDENTICALLY**, and **`ALL+1(A+B+C) == 0` IDENTICALLY** (pure REINFORCE noise, explaining Table 4's collapse `64.5 -> 40.3`).
   - Thus `ALL+1(A+B)` does **NOT** pull Group B away from the teacher! When Group B IS genuinely reversed (`r = -sign(l_t)` on B, `+1` on A, `-1` on C), **distillation degrades on `5/5` blind seeds** vs BOTH `AC-only` (`TV 0.4451` vs `0.1911`) AND `BinaryOPD` (`0.0348`), trapping logits on the $|\ell|=\epsilon$ boundary!
3. **Theorem K-3 (`Half-TV Identity` — Refutes Appendix B `Verifier-Conflicted` Paradox):**
   $\sum_{a:\pi_T>\pi_\theta}\nabla\pi_\theta(a) \equiv -\sum_{a:\pi_T<\pi_\theta}\nabla\pi_\theta(a) \equiv -\nabla\operatorname{TV}(\pi_\theta,\pi_T) = \frac{1}{2}\nabla L_{\text{BinOPD}}$ (`diff=0`). Both `Verifier-Aligned` and `Verifier-Conflicted` are **algebraically identical unbiased estimators** of $-\nabla\operatorname{TV}(\pi_\theta,\pi_T)$ per token state!
4. **Theorem K-4 (`C-MOPD = Exact Band-L1 Distance`):**
   `C-MOPD`($\epsilon$) has exact expected gradient $-\nabla\sum_a \operatorname{dist}(\pi_\theta(a), [L_a, U_a])$ with $L_a=\min(\pi_{T_{k^*}}, e^\epsilon\min_{k\neq k^*}\pi_{T_k})$, $U_a=\max(\pi_{T_{k^*}}, e^{-\epsilon}\max_{k\neq k^*}\pi_{T_k})$. At $\epsilon=0$, the entire inter-teacher interval is a zero-gradient dead zone (empirical 5-seed zero-mass **`87.26%`**, matching Figure 4's `>90%`, KL `0.2490`), whereas $\epsilon=0.8$ shrinks KL to `0.1709`.

### Suite 3 — OpenReview `gLFhs8AKyU` (`ASCollab`)
- **Exact-$\mathbb{Q}$ Two-Way Dyadic Variance Proof (`Catch A1`):** For $N_A\times N_B = 25\times 25$ paired comparisons, true variance is $\frac{\sigma_A^2}{N_A}+\frac{\sigma_B^2}{N_B}+\frac{\sigma_{AB}^2}{N_A N_B}$. `ASCollab`'s 1-way A-paper cluster bootstrap omits $\sigma_B^2/N_B$ (exact **`2/1` underestimate** symmetrically, **`17/1`** at $\sigma_A^2=\frac{1}{16}\sigma_B^2$), while `stat_tests.py`'s IID `binom_two_sided_p` underestimates variance by **`25/1`**.
- **Empirical 120-Trial 95% CI Coverage (`20x20` dyadic tournaments):**
  - Symmetric (`sd_A=1, sd_B=1`): Wilson IID **`40.0%`**, ASCollab 1-way **`80.0%`**, Fixed 2-way pigeonhole **`91.7%`** (`1.45×` wider).
  - Asymmetric (`sd_A=0.2, sd_B=1.0`, e.g. `single_agent`/homogeneous vs `ascollab`): Wilson IID **`43.3%`**, ASCollab 1-way collapses to **`33.3%`**, Fixed 2-way pigeonhole restores **`97.5%`** (`4.93×` wider) and restores `A <-> B` swap symmetry!

### Suite 4 — Concrete Law-5 Bridges & Honest Kills
- **Bridge 1 (`SiliQuant` `D4` 24-Root Lattice Codebook Transport) — CLEAN KILL:** On 5 blind seeds ($n=24$ `D4` shell, $\varepsilon=0.2$, $L=16$), `RA-OT` warm-starting beats cold-start on **`0/5` seeds** (`iter_reduction_ratio = 1.0000`) because isotropic 4D shell cold-start already converges quickly and random 1D projections carry high 4D variance; meanwhile balanced OT incurs **`+7.31%` MSE overhead (`1.0731×`)** over `O(d)` unconstrained Babai rounding (imbalance only `0.05`). **Verdict: `KILL` for `D4`/`E8` nearest-lattice quantization; keep Sliced-Amortized-OT strictly for low-$d$ spatially coherent repeated grids/spheres with small $\varepsilon$.**
- **Bridge 2 (`PostTrain-KN` / `SiliQwen-4` Multi-Teacher Distillation) — SPLIT (`PROMOTE` `C-MOPD(0.8)` / `KILL` Fixed-LR `Huber-C-MOPD`):** `C-MOPD(0.8)` beats `C-MOPD(0.0)` (`KL 0.1709` vs `0.2490`, avoiding `87.3%` dead zone), whereas fixed-LR smooth `Huber-C-MOPD` (`tanh(ell/0.5)`) beat `C-MOPD(0.8)` on only **`1/5` seeds** (`0.1737` vs `0.1709`, because `tanh` attenuates in-band step sizes at fixed LR).
- **Bridge 3 (`Aletheia` / `HALO` Multi-Agent Governance) — PROMOTE:** 2-way pigeonhole dyadic CI + anti-Goodhart metric gates directly cure `ASCollab`'s `33.3%` CI collapse and regex-stuffing vulnerabilities.

---

## 4. `SOP-23` Forensic Catches Registry (`16` Verified Catches; Upstream PRs Held)

### P440a — `2604.15114v2` / `tmp0810/Sliced-Amortized-OT` (`6` Catches: `S1–S6`)
- **`S1` [HIGH, CODE+MATH]:** `OT_Objective_Sliced._dual_obj_from_f` (L116–129) & `OA_OT_CIFAR._dual_objective` (L95–115) do NOT compute Kantorovich dual Eq. (6)/(18). Exact proof (`err=0.0`): `div_a + div_b + eps*(1 - total_sum)` has `1 - total_sum == 0` identically and equals $J_{\text{dual}}(f, g^\star(f)) + J_{\text{dual}}(f_{\text{next}}(g^\star(f)), g^\star(f)) + \text{const}$ (a 2-step Sinkhorn-unrolled objective that shifts constrained linear-subspace optima `w*_code = 0.2541` vs `w*_true = 0.2577`).
- **`S2` [HIGH, BENCHMARK CONFOUND]:** Asymmetric extra Sinkhorn iteration at inference — `OT_Regression_Sliced` & `OT_Objective_Sliced` run 1 Sinkhorn step in `_predict_potentials` (`g_from_f` + `f_from_g`) PLUS a **second** row+col scaling step in `_potentials_to_plan` (L205–208), whereas `Meta_OT_gray_scale.pred_transport` (L149–155) runs only 1 step (`Table 17` confirms: RA/OA-OT have `MargErr_b = 4.2e-9` [capped by `+1e-12` denom], Meta-OT has `MargErr_a = 8.5e-16, MargErr_b = 0.43`). In Suite 1, that undocumented extra step accounts for **`-39.1%` Plan RMSE** (`5/5` seeds).
- **`S3` [CRITICAL, BENCHMARK BUG]:** `Eval_report/eval_grayscale.py:113,194,212` sets `eps = 1e-2` for GT, RA-OT, and OA-OT, but **never sets `cfg_meta["epsilon"] = eps`** — leaving `Meta-OT` at `cfg.py`'s `epsilon = 0.1` (`10×` mismatch, inflating RMSE `2.89×` in Suite 1!). Meanwhile Paper Section 4.1 & Table 1 caption claim MNIST $\varepsilon = 0.1$, contradicting `eval_grayscale.py`, `eval_warm_start.py`, and Table 17 ($\varepsilon = 0.01$ with identical `7.77e-6` / `6.02e-6` numbers).
- **`S4` [HIGH, CRASH BUG]:** `Eval_report/eval_margin_rounding.py:88-115` (`evaluate_with_round`) references `before[...]` and `after[...]` without initializing either dict — guaranteed `NameError` on execution.
- **`S5` [MEDIUM, NUMERICAL]:** `regression_OT_utils.py:93,163` (`emd1D_dual`) clamps `cumsum(u_weights)` at `1.0`. While exact on strictly positive weights (`L2 = 1.3e-11`), on unclipped sparse MNIST supports (`a_k = 0` outer pixels) all trailing zero-mass atoms collapse to identically `0.0` gradient (`L2 = 0.1453`, missing `0.32` NW-corner gap).
- **`S6` [MEDIUM, PAPER/CONFIG]:** Paper Eq. (8)–(9) swap $\bm{\alpha} \leftrightarrow \bm{\beta}$ (dimensionally invalid for $n \neq m$, e.g. $100 \times 10{,}000$ World Pair); Eq. (5)–(7) omit the $-1$ entropy shift for $H(P)=-\sum P\log P$; `cfg.py:48` uses World `ridge=0.05` vs Table 5 `1e-3`; `Solvers/FlowMatching/RA_OT_flow.py:61,105` hardcodes `eps=1` (causing Table 4's `4.20×` $W_2^2$ degradation vs I-CFM on `scurve` via entropic blur, understated as "slight degradation").

### P440c — `2609.33791` / `LeapLabTHU/KL-Free-OPD` (`6` Catches: `K1–K6`)
- **`K1` [HIGH, THEORY]:** Section 3 Eq. (L150–151) has the **wrong sign** for $\min_\theta \mathbb{E}[D_{\text{KL}}(\pi_\theta\|\pi_T)]$ (writes $\log\pi_T - \log\pi_\theta$ instead of $\log\pi_\theta - \log\pi_T$) AND silently drops the trajectory-continuation REINFORCE term $\sum_{s>t} D_{\text{KL}}(\cdot|o_{<s})\nabla\log\pi_\theta(o_t)$.
- **`K2` [HIGH, CAUSAL INTERPRETATION]:** Section 4.3 attributes `BinaryOPD` to heuristic state redundancy, missing Theorem K-1 (`BinaryOPD == -grad ||p_s - p_T||_1` exact TV subgradient, with `2.73×` near-optimum chatter).
- **`K3` [HIGH, REFUTED CAUSAL CLAIM]:** Section 5 claims Group B ("vast majority of tokens") can be updated away from the teacher without breaking OPD based on `ALL+1(A+B)`. Theorem K-2 proves `ALL+1(A+B) == ALL-1(C)` identically via score-baseline invariance; genuine Group-B reversal breaks `5/5` seeds (`TV 0.4451` vs `0.1911`).
- **`K4` [HIGH, REFUTED PARADOX]:** Appendix B claims `Verifier-Conflicted` matching `Verifier-Aligned` shows verifier alignment does not affect BinaryOPD. Theorem K-3 proves both are algebraically identical unbiased estimators of $-\nabla\operatorname{TV}(\pi_\theta,\pi_T)$.
- **`K5` [MEDIUM, TABLE ARITHMETIC]:** Table 4 reported `Avg` exceeds exact 6-benchmark means beyond 1-decimal rounding (`0.05`): `ALL+1(A)` exact `1287/20 = 64.35` vs reported `64.5` (**`+3/20 = +0.15`**); `ALL+1(A+B)` exact `769/12 = 64.0833` vs reported `64.3` (**`+13/60 = +0.217`**, hiding that `ALL+1(A+B)` actually ties `OPD = 64.0833`).
- **`K6` [MEDIUM, REPRODUCIBILITY]:** `evaluation/run_eval.py:26-29,219` defaults to `N_SAMPLES=16`, `TEMPERATURE=1.0`, `MAX_PROMPT=4096`, and hardcodes `top_p=1.0` (mismatching Paper Table 9: `Avg@8`, `temp=0.7`, `top_p=0.95`, `max_prompt=1024`), and Appendix B (`Verifier-Aligned`/`Verifier-Conflicted`) code is omitted from the public repo.

### P440b — `gLFhs8AKyU` / `vanderschaarlab/Ascollab-Discovery-Platform` (`4` Catches: `A1–A4`)
- **`A1` [CRITICAL, STATISTICAL INFERENCE]:** `scripts/analysis/aggregate.py:134-179` (`cluster_bootstrap_ci`) resamples ONLY Condition-A papers (`_condition_a_paper_id`), omitting Condition-B paper variance (`2×` symmetric / `17×` asymmetric variance underestimate; 95% CI coverage collapses to **`33.3%`** in asymmetric tournaments; breaks `A <-> B` swap symmetry). Meanwhile `stat_tests.py:65,140` (`binom_two_sided_p`) treats $N_A N_B = 625$ correlated dyadic pairs as IID (`25×` variance underestimate).
- **`A2` [HIGH, METRIC BUG]:** `system/review_metrics.py:844-857` (`_effect_size_strength`) omits `abs()` and lower-clamp `0.0` on `"bounded"` metrics (`Cohen's d = -1.8 -> score = -1.8`, violating `[0,1]`), suffers a **`2×` downward cliff** at `val = 1.0` (`1.00 -> 1.0`, `1.01 -> 0.505`), rewards chance `AUC=0.50` as `0.50`, and double-matches `roc auc`.
- **`A3` [MEDIUM, GOODHART/REGEX]:** `review_metrics.py:773-797,705-743` uses unanchored substring checks (`"os"` hits `"most"`, `"cost"`, `"hypothesis"`; `"patient"` + `"patients"` double-count), duplicates `clinical_relevance_score`/`analytical_depth`, and penalizes honest reporting of `"contradictory"` (`-0.07`) or violated diagnostics (`diagnostic_validity_pass_rate`), directly clashing with Experiment 06's contradictory-evidence prompt!
- **`A4` [MEDIUM, MATTHEW EFFECT]:** `stores/paper_archive.py:264-276` applies `_minmax` normalization separately to cosine similarity and citation counts inside the `2k` window, allowing a single citation (`+0.1`) to overtake strictly higher-similarity uncited papers whenever top-$2k$ similarities cluster tightly.

**Held Upstream PR Candidates (0 unsolicited pushes; Apache-2.0 clean for P440b, issue-only advisory for quarantined P440a/P440c):** (1) `Ascollab` 2-way pigeonhole bootstrap + `_effect_size_strength` fix + word-boundary regexes; (2) `Sliced-Amortized-OT` issue on `eval_grayscale.py` `cfg_meta["epsilon"]` + `eval_margin_rounding.py` `NameError` + `_dual_obj_from_f`; (3) `KL-Free-OPD` issue on Table 4 averages + `run_eval.py` `top_p`/`temp` parity.

---

## 5. Recursive Forward-Unlock Horizon (`U-1..U-5`, `SOP-22` / `CS-31`)

| Unlock | Mechanism & Coupling | Stage-1 Kill Gate | Exact $\mathbb{Q}$ Smith `EV/cost` |
|---|---|---|---|
| **`U-1` Compositional** | **`C-MOPD(eps=0.8)` Band-$L_1$ + `SiliQwen-4`/`PostTrain-KN` Multi-Teacher Quantized Recovery:** Distill 2-bit/4-bit quantized student simultaneously from Math + Code teachers with Band-$L_1$ trust-region vetoing (`eps=0.8`) and logged zero-reward ratio (`< 60%`). | Beat single-teacher routed `MOPD` on worst-domain pass@1 without regressing best domain; `zero_reward_ratio < 0.60`. | `17/4` (`4.25`) |
| **`U-2` Parameter-Free** | **2-Way Pigeonhole Dyadic Bootstrap (`Aletheia` / `ASCollab` Judge Harness):** Drop-in zero-hyperparameter replacement for 1-way cluster bootstrap and IID binomial $p$-values in any $N_A \times N_B$ LLM-judge pairwise benchmark. | Restore `>= 90%` empirical 95% CI coverage on both symmetric & `1:16` asymmetric dyadic nulls with `|width(A,B) - width(B,A)| <= 0.02`. | `19/2` (`9.50`) |
| **`U-3` $N^*$ Crossover** | **Exact Break-Even Map for Sliced-Potential Sinkhorn Warm-Start:** Analytic/empirical boundary in $(d, n, \varepsilon, N)$ separating where `RA-OT` wins (2D/3D spatially coherent grids at $\varepsilon \le 0.05$, $N \in [35, 1000]$) vs where cold-start/Babai wins (isotropic $d \ge 4$ `D4`/`E8` shells). | Predict empirical break-even $N^*$ within `15%` across 3 dimensions ($d \in \{2, 3, 4\}$) and $\varepsilon \in \{0.01, 0.05, 0.2\}$. | `5/2` (`2.50`) |
| **`U-4` Dual `LOCK x KEY`** | **Anti-Goodhart Exact-Operator Review Gate (`ASCollab` $\times$ `Aletheia`):** Replace regex/heuristic `review_metrics.py` proxies with `Aletheia` AST/R5 executable verification receipts inside evolving agent networks so citation boost compounds ONLY verified proofs/oracles. | `0/10` keyword-stuffed fake manuscripts pass gate; `10/10` honest negative/contradictory verified results suffer `0.0` soundness penalty. | `7/1` (`7.00`) |
| **`U-5` Depth-2** | **Pure-`Init` Lean `4.36.0` Formalization of Theorems K-1..K-4 & Exact Dyadic Variance (`math0`/`aletheia`):** Machine-check `BinaryOPD = -grad L1`, `ALL+1(A+B) == ALL-1(C)`, `Half-TV`, `Band-L1`, and $V_{\text{2-way}} / V_{\text{1-way}} = 2, 17$ over exact `Rat` with `0` `Mathlib` / `0` `sorry`. | `lake build` + `leanchecker --fresh` `RC=0`, `0` non-`Init` axioms. | `6/1` (`6.00`) |

---

## 6. Verification Receipts & Reproducibility

- **Report:** `scratch/PORTAL_OT_OPENREVIEW_CLUSTER_EXCAVATION.md`
- **Zero-Shared-Code Verifier:** `scratch/verify_ot_openreview_cluster.py` (`sha256: a1db0f114c8696487a6fa6c99332e0c0cc08b516d546a1bd901ad7fd61191efa`)
- **Canonical 3× `-I` Receipt:** `scratch/ot_openreview_cluster_verify.json` (`envelope_sha256: 1900689d400573c3b2f3f1b890d3bf39f215023721e922393bf5dad2d1b434f6`, `payload_sha256: fc483aa2899d910d549a0d850a4a4adc9b2334b9e9574d31bdc2d6c35135df3e`)
- **Turn-0 Interposition Receipt:** `scratch/INTERPOSE_OT_OPENREVIEW_CLUSTER.json` (`sha256: 79a53372444dac488671355a6a22f811dbbd6008dd77679f92e1532880d57244`)
- **Repro Command:** `python3 -I -B scratch/verify_ot_openreview_cluster.py && python3 -I -O -B scratch/verify_ot_openreview_cluster.py && python3 -I -B -W error scratch/verify_ot_openreview_cluster.py`
