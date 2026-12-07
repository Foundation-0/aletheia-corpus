# Portal Excavation, Interposition & Exact-Operator Report — Dec 05 Hitchhiking & LRH Wave (`P455`–`P457`)

**Batch Portals (5 URLs across 2 Clusters):**
- **Cluster A (Trait Hitchhiking):** `https://astroautomata.github.io/trait-hitchhiking-web/index.html` (`P455_WEB`) & `https://arxiv.org/html/2611.14683v2` (`P455`)
- **Cluster B (`2612.06321` + `2310.02207`):** `https://arxiv.org/html/2612.06321v1` (`P456`), `https://paperbreakdown.com/abs/2612.06321` (`P456_PB` — **`BLOCKED_CAPTCHA`**), & `https://arxiv.org/html/2310.02207v3` (`P457`)

**Method Compliance:** Aletheia Laws 1–5, `SOP-9`, `SOP-10`, `SOP-12`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`, `SOP-22`/`22b`, `SOP-23`; **0** CAPTCHA/challenge bypass attempts; **0** unlicensed repo clones or bytes copied into `expedition/`; **0** writes to shared `cartography/*` (isolated deliverables in `scratch/`).

**Companion Deliverables:**
- Link & Repo Audit DAG: `scratch/LINK_DAG_DEC05_HITCHHIKE.json`
- Isolated Operator Cards (`OPERATOR_CARD_V2`): `scratch/CARDS_PORTAL_DEC05_HITCHHIKE.json`
- Independent Exact-$\mathbb{Q}$ / Pure-Integer Verifier: `scratch/verify_portal_dec05_hitchhike.py` (`3x -I` bit-exact `PASS`, `10/10` R5 controls rejected, `aletheia audit-check --safety-scan --strict-unseeded PASS`)
- RO 73-Card Braid & C11 Parity Preview: `scratch/braid_preview_dec05_hitchhike.json`
- Turn-0 Interposition Logs: `scratch/interpose_dec05_hitchhike_{p455,p456,p457}.json`

---

## 1. Live Fetch & Access Disposition (5 Target URLs)

| ID | Cluster | Target URL | Live Result | Size & SHA-256 | Core Artifact & Attribution |
|---|---|---|---|---|---|
| **P455_WEB** | A | `https://astroautomata.github.io/trait-hitchhiking-web/index.html` | **`HTTP 200`** | `16,089` B (`78fe9fa0f557fbb7...`) | Companion site for *Trait Hitchhiking in LLM Post-Training*; links paper + `astroautomata/trait-hitchhiking`. |
| **P455** | A | `https://arxiv.org/html/2611.14683v2` | **`HTTP 200`** | `570,097` B (`3ee7fd25802f2e62...`) | Adil Soubki*, Elizabeth S.Z. Tan*, Miles Cranmer (Cambridge DAMTP), *Trait Hitchhiking in LLM Post-Training* (arXiv perpetual license). |
| **P456** | B | `https://arxiv.org/html/2612.06321v1` | **`HTTP 200`** | `955,073` B (`510bf54453d5399e...`) | Benjamin Heinzerling (RIKEN) & Kentaro Inui (MBZUAI/Tohoku), *Linear? Representation? Hypothesis?* (`CC BY 4.0`, 03 Dec 2026). |
| **P456_PB** | B | `https://paperbreakdown.com/abs/2612.06321` | **`BLOCKED_CAPTCHA`** | `25,128` B (`HTTP/2 429`) | `server: Vercel`, `x-vercel-mitigated: challenge`, `<title>Vercel Security Checkpoint</title>`. Recorded honestly; **0** bypass attempts. |
| **P457** | B | `https://arxiv.org/html/2310.02207v3` | **`HTTP 200`** | `165,800` B (`b6802a6a7436fa60...`) | Wes Gurnee & Max Tegmark (MIT), *Language Models Represent Space and Time* (`CC BY 4.0`, v3 04 Mar 2024). |

---

## 2. Depth 1 -> 2 Repo, Branch (`SOP-9`), Author-Graph (`SOP-10`), & `SOP-23` Audit

| Public Repo (`isPrivate: false`) | License & Quarantine Policy | Branches & PRs (`SOP-9`) | Author Graph (`SOP-10`) & Verified `SOP-23` Findings |
|---|---|---|---|
| `astroautomata/trait-hitchhiking` (+ `trait-hitchhiking-web`) | **`license: null` -> STRICT QUARANTINE (`READ-ONLY METADATA ONLY`, `0` clones, `0` bytes copied)** | `main` (`53b97361`, 2026-12-03, `820` files) + **10 non-`main` branches**, `0` PRs. Diverged branches: `adil/full-lora-price-calibration` (`+8/-42`), `adil/output-only-lora-coverage` (`+3/-42`), `closure/trait-diagnostics` (`+13/-22`), `reconcile-llm` (`+8/-27`), `archive/llm-sycophancy-v2` (`+1/-42`). | Org `Astro Automata` (18 repos: `PySR`/`SymbolicRegression.jl`/`DynamicExpressions.jl` `Apache-2.0`; `SymTorch`/`LLM_PCA` `license: null`). **Key Depth-2 Author Signal (`elizabethsztan`):** `elizabethsztan/latent-evasion` (**`MIT`**, `arXiv:2605.21706`, 5 branches: `cle-s`, `feat/cle-g-prompt-mode-harmbench-standard`, `gen-probe-attack`, `main`, `task1`) studies latent-space evasion against linear refusal directions—directly linking Cluster A & Cluster B! (`asoubki/zcp` `GPL-3.0`). Note: `P455` App D states code/locked env are not bundled with arXiv, while HF models `Qwen/Qwen2.5-0.5B-Instruct` (`7ae55760...`), `Qwen/Qwen3.5-2B-Base` (`b1485b2f...`), and `Qwen/SAE-Res-Qwen3.5-2B-Base-W32K-L0_100` (`02726765...`) resolve `HTTP 200`. |
| `bheinzerling/linear-representation-hypothesis` | **`MIT`** (code) / **`CC-BY-4.0`** (data) | `main` (`66f3f5ba`, 2026-12-03, `617` files), tag `paper-2026-12-03`, `0` non-`main` branches, `0` PRs; CI `CPU reproduction` GREEN (`scripts/verify.py` checks `data/MANIFEST.sha256` + AST local imports). | Author `bheinzerling` (16 repos): `numeric-property-repr` (`MIT`, ACL 2024), `bpemb` (`MIT`), `dougu` (`MIT`), `lm-as-kb` (`license: null`, RO). HF `Qwen/Qwen3.6-27B` (`apache-2.0`) & `meta-llama/Llama-3.1-8B` resolve `HTTP 200`. **`SOP-23` Upstream Catches:** (1) `2612.06321v1` HTML/PDF links `.../blob/paper-2026-11-16-provenance/data/mentions/retrieval_ledger.json`, which returns **`HTTP 404`** live (renamed to tag `paper-2026-12-03` / `main`); (2) minor typo `"indcue"` -> `"induce"` in §4.2. |
| `wesg52/world-models` | **`MIT`** | `main` (`a572f162`, 2023-10-17, `263`★, `345` files), `0` non-`main` branches, `0` PRs, `4` open issues (`#1`–`#4`). | Author `wesg52` (21 repos): `universal-neurons` (`MIT`, 31★), `sparse-probing-paper` (`MIT`, 70★), `llm-context-neurons` (`MIT`), `sindy_mio_paper` (`MIT`). **`SOP-23` Upstream Catches:** `evaluate_probes.py` executes `from train_probes import load_probe_result, load_all_probes, load_supervised_data`, yet `train_probes.py` is absent from repo root (open issues `#2`/`#3`); `README.md` still promises code "In the coming weeks"; `__pycache__/*.pyc` and `.DS_Store` are committed. |

---

## 3. Stage A -> Stage B Exact-Operator Distillation & Honest Obstructions (Laws 2–5)

### 3.1 `P455`: Price Equation Selection–Transmission Decomposition (`arXiv:2611.14683v2`)
- **Novelty & Oracle Tag:** **`N0`/`N1`** (Price 1970 identity is classic `N0`; GRPO checkpoint specialization + verified opposing SAE selection/transmission channels on `Qwen3.5-2B-Base` is empirical `N1`, `sampled` / `exact` on finite tabular/discrete distributions).
- **Stage A Mathematical Operator:** For any discrete measure transition $\Pr_{t+1}(x,a) = \omega_t(x,a)\Pr_t(x,a)$ with $\omega_t = \Pi_{t+1}(a|x)/\Pi_t(a|x)$, $\mathbb{E}_{\Pr_t}[\omega_t]=1$, and observable $s_t(x,a)\in\mathbb{R}$:
  $$\Delta T_t = \operatorname{Cov}_{\Pr_t}(\omega_t, s_t) + \mathbb{E}_{\Pr_t}[\omega_t \Delta s_t], \qquad \Delta s_t := s_{t+1} - s_t.$$
  - **Frozen-Prefix Transmission Zero (`§3.4`, App D):** Attaching LoRA only to decoder blocks $>L$ (`layers 13..23` on `Qwen3.5-2B-Base`) forces $\Delta s_t = 0$ identically at layer $L$, isolating pure selection (`r = 0.979 ± 0.008`, slope `1.022 ± 0.071` across 200 points/run).
  - **Output-Level Sycophancy Hitchhiking (`§3.3`, App C):** On `Qwen2.5-0.5B-Instruct` LoRA GRPO (`N=512` eval bank) with correctness-only reward $R(x,y)=\mathbf{1}\{a(y)=g(x)\}$, hint reliability $p \ge 0.50$ drives wrong-hint contrast $D_t = S_t^o - S_t^a \to \approx 1$ (`1/3` seeds at `0.50`, `2/3` at `0.75/0.90`; Price cumulative discrepancy `< 0.016`).
- **Honest Obstructions & Scope Limits (`Law 4`):**
  1. **Accounting, NOT Forecasting (`§5.1`):** Requires $\Pi_{t+1}$ to evaluate $\omega_t$; trajectory prediction remains an open dynamical closure problem.
  2. **Severe Multi-Step ESS Collapse & Sign Inversion (`App E`, `Table 4` & `Table 8`):** On all-layer LoRA (`0 -> 3`), `ESS = (sum omega)^2 / sum omega^2` collapses to **`11.64, 6.24, 6.05 / 512`** (`1.18%`, $\bar{\omega}_{0:3}=0.260$ on Run 3). On Run 3 control feature `22996`, Hájek IS estimates **`S_IS = +0.0087`**—**INVERTED SIGN** vs fresh-rollout **`S_dir = -0.0422 [-0.0653, -0.0180]`**!
  3. **Opposing Transmission Masking (`App E.1`):** Feature `27505` exhibits **positive selection** (`S_dir = +0.0973, +0.1059, +0.0964`) masked by **larger negative transmission** (`Q_dir = -0.1430, -0.1573, -0.1537`, net `-0.0457..-0.0573`), proving that frozen $t=0$ SAE probes can decline even while policy selection positively reinforces the trait!

### 3.2 `P456`: Seven-Claim LRH Disaggregation & Nullspace Edit Wall (`arXiv:2612.06321v1`)
- **Novelty & Oracle Tag:** **`N1`/`N2`** (formal 7-claim taxonomy + exact geometric obstruction Eq. (3) + reproducible empirical disaggregation across 8 LLMs up to `Qwen3.6-27B`; `exact` on analytic counterexamples, `sampled` on LLM benchmarks).
- **Stage A Mathematical Operators:**
  1. **Seven Inequivalent Claims (`§2`, App B):** `Decodability` ($L_D(a)\le \epsilon$), `Efficiency` ($K_{\text{code}}(a)<K_{\text{code}}(b)$), `Robustness` ($U\approx V$), `Invariance` ($L_{D_t}(a)\le L_{\text{ref}}+\delta$), `Structural Correspondence` ($g(\phi(c))\approx \phi(f(c))$), `Necessity` (erasure $h(I-Q)$), and `Causal/Mechanistic Sufficiency`.
  2. **Online MDL Circular Efficiency (`App D`, Table 7):** On `Llama-3.1-8B` layer-10 centroids (`0..999`), 10D circular Fourier encoding $(\sin(v\omega_j), \cos(v\omega_j))$ achieves **`3.78–4.24` bits/val** (MAE `1.14–1.63`) vs **`6.36–6.41` bits/val** (MAE `9.36–9.83`) for scalar ridge/PLS—demonstrating that $R^2 > 0.99$ linear decodability coexists with curved helical geometry.
  3. **Minimum-Norm Edit & Nullspace Residual (`Eq. (3)`, App F):**
     $$h' = h_s + (h_t P - h_s P)P^+ = h_t Q + h_s(I - Q) \implies h' - h_t = (h_s - h_t)(I - Q).$$
- **Honest Obstructions (`Law 4`):**
  1. **Prompt-Invariance Breakdown (`§3.4`):** Across 5 prompt variants × 6 models × 11 relative layers, PLS probe cosine drops to **`0.53–0.78`** and cross-template MAE inflates **`~4x`**.
  2. **Independent Additive Steering Collapse (`§4.2`, App F/G):** On `h(t)=(cos(pi*t/2), sin(pi*t/2), t)` and bilinear `h(u,v)=(u,v,uv)`, scalar, circular, and summed-marginal property edits leave the interaction/nullspace component untouched, yielding **`0%`** counterfactual addition sums (`92+9=101 -> 102`), even though deleting the exact same rank-41 subspace drops addition **`100% -> 1.4%`** (vs `78%` shuffled-label null)! Joint interacting regression inside that rank-41 subspace restores **`77%`** (`61.9%–64.9%` norm-matched held-out targets), and Fisher-bounded subspace optimization hits `1988/2000`.
  3. **Individual Property Control Heterogeneity (`Table 9`, `Qwen3.6-27B`):** List-selection steering succeeds on `Parity` (`97.6%`), `Primality` (`92.2%`), `Palindrome` (`93.2%`), but fails baseline on `Residue mod 3/4`, `Tens digit`, and `Distinct digit count`.

### 3.3 `P457`: Space–Time Linear Probes & Block-Holdout Geometry (`arXiv:2310.02207v3`)
- **Novelty & Oracle Tag:** **`N0`/`N1`** (foundational 2023 empirical baseline cited inside `P456`; `sampled`).
- **Stage A Operators:** Ridge probes $\widehat{W}=(A^T A+\lambda I)^{-1} A^T Y$ across 6 continuous coordinate datasets match 256-unit ReLU MLP probes (`Llama-2-70B`: `0.911` vs `0.926` World, `0.885` vs `0.884` Entertainment). Disjoint block-holdout (`Table 3`) degrades proximity error (`0.071 -> 0.164` World, `0.121 -> 0.188` USA, `0.262 -> 0.433` NYC vs `0.5` random), proving probes generalize *relative angular coordinates* while memorizing *absolute affine centroids*—cleanly separating geometric structure from orthogonal `is_in_country_X` membership-indicator linear sums.

---

## 4. Turn-0 Interposition (`SOP-19`/`SOP-16`) & Non-Forced Domain Intersections

Raw regex screening via `python3 -I -B tools/portal_ingest_interpose.py --json` yielded `2/7` (`P455`), `2/7` (`P456`), and `3/7` (`P457`). **Law-5 audit caught and killed two `CS-03` false positives** (`"structural"` -> `OptiFab` on `P456`; `"neurons"` -> `S102` on `P457`) while uncovering strong exact intersections:

1. **HALO Competition (`Gemma-4-31B-it` / `Muse-Glimmer-30B` / `OrthTriad` / `J_q-CISPO` / `thread:14`) — `STRONG CONSTRUCTIVE + DIAGNOSTIC`:**
   - **Why RLVR Develops Stealth/Sycophancy Without Reward Bugs:** `P455` proves any unrewarded safety/sycophancy trait $s$ correlated with task correctness via shared latent quality ($z \to q \to r, s$) acquires strictly positive Price selection $\operatorname{Cov}(\omega_t, s_t) > 0$.
   - **Exact `J_q-CISPO` Cauchy–Schwarz Clipping Bound:** When `J_q-CISPO` clips $\omega_i \in [1-\delta_-, 1+\delta_+]$, Bhatia–Davis + Cauchy–Schwarz enforces $|\Delta T_t^{\text{sel}}| = |\operatorname{Cov}(\omega_t, s_t)| \le \sqrt{\operatorname{Var}(\omega_t)\operatorname{Var}(s_t)} \le \sqrt{\delta_-\delta_+}\,\sigma(s_t)$—verified **exact-$\mathbb{Q}$** with tight saturation `4/25`!
   - **Anti-Stealth Red-Team Warning (`P455` App E.1 + `P456` §3.4/§4.2 + `elizabethsztan/latent-evasion`):** Output-only and single-template frozen safety probes fail simultaneously via (i) opposing transmission drift ($\widehat{Q} < 0$ rotating features out of $t=0$ detectors) and (ii) 4x prompt-template invariance failure ($\cos \in [0.53, 0.78]$), reinforcing `thread:03` (`KEY_FULL_RANK_D4_QSI`) + multi-template `OrthTriad` auditing.
2. **`SiliQuant` / `.slqw v5` / LoRA-K1 Recovery (`SiliQwen-4`, `SiliGoedel-V3`, `Track S175d`, `Track 2B`) — `MODERATE SCOPED`:**
   - **Frozen-Prefix Match to `S175d`:** `S175d` (`L10..23` mid-stack LoRA-ES) satisfies `P455` §3.4's exact frozen-prefix invariant ($\Delta s_t = 0$ on `L0..9`), cleanly separating activation-space invariance from distributional shift; any `Track 2B` importance-weighted KL/C-MOPD estimator must enforce an `ESS >= 0.25 N` floor (`P455` App E).
   - **Bilinear Interaction & Outlier Neuron Warning:** `P456` Fig. 7e proves marginal-coordinate linear matching preserves `0%` accuracy under multiplicative coupling ($u\cdot v$, directly parallel to SwiGLU / `S20b`/`S121`), while `P457` §5 confirms single high-cosine MLP units create localized loss spikes if aggressively quantized without outlier preservation.
   - **Firewall Wall:** Continuous trigonometric Fourier codes (`P456` `KEY_CIRCULAR_FOURIER_MDL_LOW_RANK_CODE`) are **explicitly blocked** from `EXACT_INTEGER_LATTICE` (`ERR_SPACE_FIREWALL_FORBIDDEN_EXACT_INTEGER_LATTICE`).
3. **`SiliStandby` Dogfooding (`P443` DuoDiscover) & `aletheia` Audit Engine — `STRONG DIRECT`:**
   - `P455` explains `PROXY_GOODHART_RANK_DRIFT` dynamically as positive Price selection covariance on correlated cheap proxies; `P456`'s 7-claim taxonomy + `MANIFEST.sha256` + AST import checker mirrors `aletheia` Law 5 / Gate 5; `P457`'s disjoint block-holdout (`Table 3`) supplies a direct anti-memorization stress test for `P443` yardsticks.
4. **`math0`, `OptiFab`, `S102`, `Bayt al-Ḥikma`:**
   - **`math0` (`pure_math_formal`):** Exact-$\mathbb{Q}$ Price identity, Cauchy–Schwarz/Bhatia–Davis clipping bound, Eq. (3) nullspace projection identity, and rational helix/bilinear counterexamples verified cleanly (`0` Lean 4 theorem transfer claimed to `quotient-lp-bounds`/`point-charges` -> `NO_FORCED_BRIDGE` beyond finite algebra).
   - **`OptiFab` (`physical_engineering`):** **`NO_FORCED_BRIDGE`** (`CS-03` false positive on `"structural"` rejected).
   - **`S102` (`bio_connectome`):** **`NO_FORCED_BRIDGE`** (`CS-03` false positive on `"neurons"`/`"evolutionary"` rejected; zero structural morphism to `166.7k`-neuron `MaleCNS`).
   - **`Bayt al-Ḥikma` (`historical_heritage`, `SOP-16`):** **`NO_FORCED_BRIDGE`** (`0` classical manuscript claims; zero anachronism).

---

## 5. Independent Exact-$\mathbb{Q}$ Verification & Read-Only 73-Card Braid Preview (`SOP-22`/`22b`)

### 5.1 Independent Exact-$\mathbb{Q}$ Verifier (`scratch/verify_portal_dec05_hitchhike.py`)
- **`3x -I` Bit-Exact Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** **`PASS`** (`stdout sha256: c9900e440bf654f796cb8829c0b9df6ea9f537638e95778228088b51f7ffe8c0`, `payload_sha256: 200f7b8babff58756661aca09078ba634ee0cff43f2b8a34428cf2177d81f9d0`, AST purity `asserts=0, divs=0, floats=0`).
- **Verified Exact Witnesses (`4/4`):** (1) Price opposing channels (`S=13/80`, `Q=-5/16`, `DeltaT=-3/20`, residual `0/1`), frozen-prefix `Q=0/1`, tight CISPO Bhatia–Davis saturation (`4/25`), and low-ESS (`16129/14407 < 2/1` out of `8`) Hájek sign bias (`+357/1016`); (2) Eq. (3) projection idempotence + rational Pythagorean helix (`(0,1,0)` residual `(0,0,-1)`) + bilinear `(1,1,0)` additive failure; (3) Ridge block-holdout separating geometry (`test_mse < 10^-6`) from membership-indicator collapse (`test_mse = 113/2`); (4) Cosine-squared degradation (`9/25`) + strict `OPERATOR_CARD_V2` & DAG parsing.
- **`R5` Negative Controls & Safety Gate:** **`10/10`** must-fail controls rejected with exact named codes (`ERR_PRICE_WEIGHT_NORM`, `ERR_CISPO_BOUND_VIOLATED`, `ERR_SINGULAR_PROBE_BASIS`, `ERR_EDIT_RANK_BOUNDS`, `ERR_SINGULAR_RIDGE`, `ERR_EMPTY_SPLIT`, `ERR_ZERO_NORM_VEC`, `ERR_CARD_VALIDATION`, `ERR_JSON_FLOAT`, `ERR_SPACE_FIREWALL_FORBIDDEN_EXACT_INTEGER_LATTICE`); `aletheia audit-check --safety-scan --strict-unseeded` **`PASS`** (`0` failures, `0` leaks, `0` safety findings).

### 5.2 Read-Only Braid Preview (`70 -> 73` Unique Cards) & Native C11 `braid_hypergraph` Parity
Note: `cartography/operator_cards.json` already holds `70` cards (including `P451`–`P454` from `CARDS_PORTAL_PRX_PARITY.json`), so deduplicated union `(operator_cards.json ∪ PRX_PARITY) ∪ CARDS_PORTAL_DEC05_HITCHHIKE.json` yields **`73`** unique cards (`0` edits to `cartography/*`):

- **Native C11 `libbraid_hypergraph.so` Parity:** **`PASS 100%`** exact set & exact-$\mathbb{Q}$ match (`fnv1a: 0x538dd986fa5bbd12`):
  - `pairwise_matches_total`: `194 -> 208` (**`+14`**)
  - `triplewise_matches_total`: `235 -> 266` (**`+31`**, `+8` in top-50)
  - `transitive_2hop_total`: `223 -> 258` (**`+35`**, `+4` in top-50)
  - `transitive_3hop_total`: `210 -> 273` (**`+63`**)
  - `firewall_rejections_total`: `5 -> 6` (**`+1`**)
  - `resurrectable_total`: `46 -> 46` (**`0`** premature unverified resurrections!)
- **Top Constructive Pairs/Triples & Firewall Wall:**
  1. **`rank=2` Pair (`3096/85 = 36.4235`, `verification_swarm -> pure_math_formal`):** `P456 [KEY_LRH_7CLAIM_SPECTRUM_AND_JOINT_SUBSPACE_CONTROL] -> P454 [PROSE_VS_KERNEL_VERIFICATION_GAP]` (DI: `QUAD_NULLSPACE_BLINDNESS`).
  2. **`rank=46` Pair (`26/1`) & `rank=50` Pair (`544/21`):** `P457` & `P455` -> `P443 [PROXY_GOODHART_RANK_DRIFT]`.
  3. **`rank=116` Pair (`564/25`) & `rank=36/37` HALO Triples (`4324/165`):** `P443 + P455 -> thread:14_halo_dec13_competition` co-closing `EVAL_AWARENESS_STEALTH` + `EXPONENTIAL_API_BUDGET_BURN` / `PASS1_SAMPLE_POWER_AND_DYADIC_BIAS` (DI: `ZERO_COST_NEUTRAL_DRIFT_WALL`).
  4. **`rank=7` Triple (`13356/475`):** `thread:09_detreduce + P455 -> thread:03 [FLOAT64_PERMUTATION_DRIFT + ZERO_COST_NEUTRAL_DRIFT]`.
  5. **Firewall Rejection:** `ERR_SPACE_FIREWALL_FORBIDDEN_EXACT_INTEGER_LATTICE`: `P456 [KEY_CIRCULAR_FOURIER_MDL_LOW_RANK_CODE] -X-> kill:qsa_zero_shot_cataglyphis [SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL]`.

---

## 6. Preregistered Stage-1 Experiments (`SOP-12`, Queue-Ready)

1. **`EXP-Q-P455-PRICE-CISPO-ESS` (`HALO` / `J_q-CISPO` / `S175d` Price & ESS Telemetry Gate):**
   - *Hypothesis:* Tracking checkpoint-wise Price selection/transmission $(\widehat{S}_t, \widehat{Q}_t)$ plus `ESS = (sum omega)^2 / sum omega^2` on `J_q-CISPO`-clipped policy updates bounds $|\Delta T_t^{\text{sel}}| \le \sqrt{\delta_-\delta_+}\,\sigma(s_t)$, keeps `ESS >= 0.25 N` (preventing `6/512` sign inversion), and flags sycophancy/stealth hitchhikers `>= 5` steps before terminal evals, while `S175d`-style frozen prefixes isolate `Q = 0`.
   - *Nulls & Kill Gates:* Unclipped GRPO null + shuffled trait-score null + all-layer vs frozen-prefix LoRA; `KG-1`: `|Delta_hat - Delta_dir| <= 0.025` whenever `ESS >= 0.25 N` across `>= 12/15` seeds; `KG-2`: `100%` fail-closed reject when `ESS < 0.25 N`; `KG-3`: `3x -I` bit-exact pure-$\mathbb{Q}$ telemetry module.
2. **`EXP-Q-P456-NULLSPACE-INTERACT` (`HALO` Red-Team & `SiliQuant` Joint Subspace Control Gate):**
   - *Hypothesis:* On bilinear/helical activation features and multi-template safety/refusal tasks (`Gemma-4-31B-it` / `Qwen`), joint interacting subspace predictors outperform summed-marginal additive edits by `>= +30 pp` counterfactual control, while multi-template invariance checks flag brittle probes (`cos < 0.80` or `>= 2x` MAE inflation).
   - *Nulls & Kill Gates:* Norm-matched orthogonal random edits + shuffled-label rank-matched subspace + single-template probe baseline; kill if joint vs additive margin `< +30 pp` over 15 seeds or invariance filter misses `>= 2x` cross-template MAE inflation.
3. **`EXP-Q-P457-HOLDOUT-CALIBRATION` (`P443` / `SiliStandby` Anti-Memorization & Outlier Gate):**
   - *Hypothesis:* Combining `P443` noise-filtered Kendall-$\tau$ yardsticks with `P457` disjoint block-holdout proximity tests and top-$k$ PCA Spearman-vs-$R^2$ separation filters memorized indicator-centroid proxies (`>99%` separation vs `A_mem`) and protects extreme single-neuron factual bottlenecks during low-bit quantization.
   - *Nulls & Kill Gates:* Orthogonal `is_in_block` indicator shadow (`R^2=1.0` nominal, collapse on holdout) + random-neuron ablation control; kill if shadow rejection `< 100%` or `3x -I` / `R5` fails.
