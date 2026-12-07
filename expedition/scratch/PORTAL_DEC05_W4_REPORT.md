# Portal Excavation, Interposition & Exact-Operator Report — Dec 05 Wave 4 (`2612.05253v1` & `2409.10967v3`)

**Target Portals (2 Papers, 0 CAPTCHA Bypasses):**
- **Portal 1 (`2612.05253v1` — TRIP):** `https://arxiv.org/html/2612.05253v1` (`HTTP 200`), `https://arxiv.org/abs/2612.05253` (`HTTP 200`), `https://arxiv.org/pdf/2612.05253v1` (`HTTP 200`).
- **Portal 2 (`2409.10967v3` — TopoRobRelTrans):** `https://www.alphaxiv.org/pdf/2409.10967` (`HTTP 200` SPA HTML viewer; 0 CAPTCHA), `https://arxiv.org/abs/2409.10967` (`HTTP 200`), `https://arxiv.org/html/2409.10967` (`HTTP 200`), `https://arxiv.org/pdf/2409.10967` (`HTTP 200`).

**Method Compliance:** Aletheia Laws 1–5, `SOP-9`, `SOP-10`, `SOP-12`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`, `SOP-22`/`22b`, `SOP-23`; `$0.00` CPU-only; `0` upstream bytes copied into `expedition/` (`0` weights downloaded; external cache confined to `$HOME/.cache/portal_excavation_dec05/w4/`); `0` edits to `cartography/operator_cards.json` (`sha256: d2e849f75a2371a6cfa8e336f270399c7792050eefbbd21dc140dbc517f4a33a` unchanged across `87` live cards).

**Companion Deliverables:**
- Link DAG (`SOP-9`, `SOP-10`, `SOP-18`): `scratch/LINK_DAG_DEC05_W4.json`
- Isolated Candidate Operator Cards (`OPERATOR_CARD_V2` superseding `V1` per `tools/braid_matcher.py`, provisional IDs `portal:TMP_W4_1_*` & `portal:TMP_W4_2_*`): `scratch/CARDS_PORTAL_DEC05_W4.json`
- Turn-0 7-Pillar Interpositions (`SOP-19`/`SOP-16`): `scratch/interpose_dec05_w4_trip.json`, `scratch/interpose_dec05_w4_toporobrel.json`
- RO Native C11 `braid_hypergraph` Preview (`87 -> 89` cards): `scratch/braid_preview_dec05_w4.json`
- Independent Pure-$\mathbb{Q}/\mathbb{Z}$ Verifier (`3x -I` bit-exact): `scratch/verify_portal_dec05_w4.py`

---

## 1. Executive Verdicts & License-First Quarantine Matrix

| Portal / Temp Card ID | Primary Sources | License & Quarantine (`Law 4`) | Novelty & Oracle Tag | Verdict | Core Operator / Primary Obstruction & Audit Catch |
|---|---|---|---|---|---|
| **Portal 1: TRIP** (`portal:TMP_W4_1_trip_thoughtful_pretraining`) | `arXiv:2612.05253v1` (Hsieh, Band, Ma, Hashimoto — Stanford) + `hf.co/JackHsieh` (`17` `TRIP.*` models, `47` corpora/thought sets) | **Paper `CC BY 4.0`**; HF `TRIP.*.predictor.*` **`Apache-2.0`**, `peS2o-humanities` **`ODC-By`** (`dclm-baseline-1.0` `CC-BY-4.0`; `statML-arxiv` `null`); metadata-only (`0` weights, `0` standalone GH code repo) | `N2` empirical (`Qwen3-4B`/`8B`, `40M–160M` tok) + **`N1` HF `CISPO` config discrepancy & `HALO`/`P463`/`P471` bridges** (`exact` $\mathbb{Q}$) | **PARTIAL_OBSTRUCTED** | Alternating minimization of Jensen upper bound $\mathcal{L}_{\mathrm{thoughtful}}$ over $K=8$ spans: CPT warmstart on prepended `<|note|>` thoughts enables stable RL (`1.94x–2.36x` at `4B`, **`3.00x` at `8B`** beating `2x` raw CPT `1.1907 < 1.1925` on `stat.ML`; `1.56x` on `peS2o`), defeating cold-reward collapse (`r=0.154` cold vs `r=0.817` warm) and `RLP` EMA cancellation. **Catches:** HF `prestar_rl_config.resolved.yaml` executes **`loss_mode: cispo`** (`clip_ratio=0.2, clip_ratio_c=3.0`) under `vLLM/FSDP2`, not pure on-policy RLOO (`§3.3.2`); `200–750` tok/chunk inflates inference `25x–94x` unless distilled (`NO_FORCED_BRIDGE` to raw `8 GiB` latency). |
| **Portal 2: TopoRobRel** (`portal:TMP_W4_2_toporobrel_intertwiner_ph`) | `arXiv:2409.10967v3` (García-Castellanos, Marchetti, Kragic, Scolamiero — KTH/UvA) + `AGarciaCast/TopoRobRelTrans` | **Paper `CC BY 4.0`**; **`AGarciaCast/TopoRobRelTrans` & `Topo_Reg_Relative_Rep` have `license: null` -> STRICTLY QUARANTINED RO** (`0` bytes in `expedition/`); vendored `c-hofer/torchph` is **`MIT`** | `N2` algebraic/empirical (`RoBERTa` `en<->fr` stitching) + **`N1` Prop 3.1 `|D|` proof catch & `modules/relAttention.py` bug** (`exact` $\mathbb{Q}$) | **PARTIAL_OBSTRUCTED** | Affine batch whitening $z \mapsto \Sigma_{\mathcal{B}}^{-1}(z-\mu_{\mathcal{B}})$ before $L_2$ anchor cosine gives exact invariance to monomial intertwiners $DPz+h$ and $O((\ln m)/\sqrt{m})$ Barvinok approx-$O(m)$ invariance (`+9..+40 pp` `en<->fr` stitching); dual pre/post Kruskal-MST 0-D PH ($\lambda_1=2\times 10^{-3},\lambda_2=1.8\times 10^{-2},\beta=3$) + $K+1$ unstratified sub-batch prevents collinear centroid sphere collapse. **Catches:** Prop 3.1 proof omits $|D|$ in $\Sigma_{\mathcal{B}'}=|D|P\Sigma P^\top$ (`D_ii<0`); `relAttention.py:39-72` allocates `self.x_norm` unused and runs `self.anchor_norm` on both `x` & `anchors`; `relRoberta.py:119` freezes encoder when `fine_tune=True`. |

---

## 2. Outbound Link DAG, Branches (`SOP-9`), Author Portfolios (`SOP-10`) & `SOP-23`

Full cycle-safe depth `0 -> 1 -> 2` DAG is stored in `scratch/LINK_DAG_DEC05_W4.json`. Key findings:
1. **Portal 1 (`2612.05253v1` — TRIP):**
   - **No standalone GitHub code repo in manuscript**, and `JackHsieh` GitHub (`7` public repos) holds only 2013–2014 web plugins; co-author `nband` (Neil Band) holds `GRPO-Zero` (`Apache-2.0`, `main`), `nano-vllm` (`MIT`, `main`), `linguistic_calibration` (`Apache-2.0`), while `tatsu-lab` holds `hinted-scaling-laws` (`license: null`). Depth-1 repo `allenai/pes2o` (`Apache-2.0`, `192★`) exposes `3` branches (`main`, `soldni/2024`, `soldni/2024-refresh`), `0` open PRs.
   - **Massive Hugging Face Ecosystem (`hf.co/JackHsieh`, `59` models, `191` datasets, `0` spaces, `0` weights fetched):** Includes **17 `TRIP.*` checkpoints** (`Apache-2.0` on `Qwen3-4B/8B-Base` predictors) and **47 `TRIP.*` / corpus datasets** (`statML-arxiv-iid-160M-20M`, `peS2o-humanities-160M-20M-iid` `odc-by`, `dclm-replay.seq-4096.tokens-32B`, plus `TRIP.warmstart.thoughts.*`, `TRIP.round-1.thoughts.*`, `TRIP.round-2.thoughts.*`, `TRIP.filler-ablation.*`, `TRIP.interject-ablation.*`) plus exploratory `prestar`, `jepo_frozen_rewarder`, `FAKE-noise`, `FAKE-pause` datasets and `wandb.ai/latent-thoughts/prestar/runs/vit63y1w`.
   - **Critical HF Metadata Discovery:** Inspecting `JackHsieh/TRIP.round-1.thinker.Qwen3-4B.40M.statML-arxiv/prestar/prestar_rl_config.resolved.yaml` revealed **`policy_loss.loss_mode: cispo`** (`clip_ratio=0.2, clip_ratio_low=0.2, clip_ratio_high=0.2, clip_ratio_c=3.0`, `ppo_epochs=1`, `ppo_mini_batch_size=64 == train_batch_size=64`, `loss_agg_mode=seq-mean-token-sum`, `adv_estimator=rloo`, `FSDPVLLMShardingManager`), whereas `arXiv:2612.05253v1` §3.3.2 & §A.8 describe pure on-policy RLOO (`Eq. 10`).
2. **Portal 2 (`2409.10967v3` — TopoRobRelTrans):**
   - **`AGarciaCast/TopoRobRelTrans` (`0★`, `1` fork, `main`, `0` PRs) has `license: null`!** Author public portfolio (`AGarciaCast`, `SOP-10`) also contains sibling **`AGarciaCast/Topo_Reg_Relative_Rep`** (`0★`, `license: null`) with two active branches **`main-code` and `main-tex`** (`SOP-9`), plus `HyperSteiner`, `RandomizedHyperSteiner`, `CEConv`, `rlcourse-2026` (`13★`), `RoVE` (`5★`). Both `TopoRobRelTrans` and `Topo_Reg_Relative_Rep` are **strictly quarantined RO (`0` bytes in `expedition/`)**.
   - **Depth-2 Repos (`SOP-18`):** `c-hofer/torchph` (`MIT`, `76★`, branches `['development', 'master', 'pershom_devel']`, `0` PRs — vendored inside `TopoRobRelTrans/torchph/`); `c-hofer/topologically_densified_distributions` (`license: null`, `3★`, branches `['developement', 'master']`, `0` PRs); `pnnl/modelsym` (`NOASSERTION`, `7★`, `master`, `1` open PR `#1` DOE archive notice); `icannistraci/latent-invariances`; `grok-ai/nn-template` (`MIT`, `647★`).
   - **`SOP-23` Eligibility Check:** Blocked until `AGarciaCast` adds a permissive `LICENSE` file matching the `CC BY 4.0` paper; if opened, the clean PR fixes are: (a) removing dead `self.x_norm` and fixing `relAttention.py:71-72` so `anchors` are standardized with $\mathcal{B}$'s batch stats as Prop 3.1 defines (rather than `self.anchor_norm(anchors)` updating `running_mean/var` on `anchors` independently in `.train()`), (b) clarifying `relRoberta.py:119` (`fine_tune=True` freezes `self.encoder`), and (c) adding $|\cdot|$ around $D$ in Prop 3.1's proof.

---

## 3. Stage A $\to$ Stage B Exact-Operator Distillation & Cross-System Intersections (`Laws 2–5`)

### <a id="portal-1-trip-2612-05253v1"></a>3.1 Portal 1 (`2612.05253v1` — TRIP) vs `HALO` (`J_q-CISPO`), `P455`, `P463`, `P443`, `EKA-1`, & `SiliStandby`
- **Stage A $\to$ Stage B Operator:** Partition $x \in \mathcal{V}^T$ into $J$ contiguous $K$-token spans ($K=8$, $T=4096 \implies 511$ thoughtful chunks $c_2,\dots,c_J$). Optimizing the document NLL $-\log p_{\theta,\phi}(x)$ via its Jensen upper bound:
  $$\ell_{\mathrm{thoughtful}}(\theta,\phi;x) = -\log p_\theta(c_1) - \sum_{j=2}^J \mathbb{E}_{z \sim q_\phi(z\mid c_{<j})}\big[\log p_\theta(c_j \mid c_{<j}, z)\big] \ge -\log p_{\theta,\phi}(x)$$
  alternates **(1) Predictor CPT (`Eq. 6`):** freeze $q_\phi$, sample 1 wrapped thought `[<|note|> KEY:(c_{j-1}) THOUGHT:(z) <|/note|>]` **prepended** before $c_{<j}$, minimize CE on $c_j$ (`0` loss on $z$, additive `10–25%` `DCLM` replay without thoughts; `9728` docs at `bs=32, r=0.1` over `2` epochs $= 676$ steps, `658` sans-256 — verified exact!), and **(2) Thinker RL (`Eq. 9–10` / HF `CISPO`):** freeze warmstarted $p_\theta$ on held-out $\mathcal{D}_{\mathrm{RL}}$ (`256` docs), score $G=8$ rollouts ($T=1.0, p=1.0, \le 2560$ tok) with $r_i = \frac{1}{K}\log p_\theta(c_j \mid c_{<j}, z^{(i)}) - \mathrm{lenpen}(|z^{(i)}|)$ ($\mathrm{lenpen}: 0 \to 0.1$ on `[2048, 2560]`), and update $q_\phi$ with RLOO advantage $A_i$ (`loss_mode: cispo`, `clip_ratio=0.2, clip_ratio_c=3.0`, `seq-mean-token-sum`).
- **Verified Empirical Trajectory (PDF Figs. 3, 5, 7, 8, 9, 14, 16, 33):**
  - `Qwen3-4B`, `40M` `stat.ML` (`R=1`): `1.2388` (`1.00x`) $\to$ `1.2383` (`1.16x` warmstart) $\to$ `1.2375` (`1.40x` RL R1) $\to$ **`1.2359` (`1.94x` CPT R1; `D'=77.4M`)** vs `1.2356` at `2x` raw `80M`; (`R=2`): `1.2360` (`1.91x`) $\to$ `1.2353` (`2.13x`) $\to$ **`1.2346` (`2.36x`)**.
  - `Qwen3-4B`, `80M` `stat.ML`: `1.2356` (`1.00x`) $\to$ `1.2331` (`1.44x` warmstart) $\to$ `1.2315` (`1.70x` RL R1) $\to$ **`1.2298` (`1.99x` CPT R1)** vs `1.2297` at `2x` raw `160M`; `160M`: `1.2297` (`1.00x`) $\to$ `1.2254` (`1.37x` warmstart) $\to$ **`1.2229` (`1.59x` RL R1)**.
  - **`Qwen3-8B`, `40M` `stat.ML` (`R=1`):** `1.1943` (`1.00x`) $\to$ `1.1941` (`1.12x`) $\to$ `1.1930` (`1.74x`) $\to$ **`1.1907` (`3.00x`)**, **strictly beating `2x` raw `80M` CPT (`1.1925`)**!
  - `Qwen3-4B`, `40M` `peS2o` humanities: `2.3881` (`1.00x`) $\to$ `2.3872` (`1.21x`) $\to$ `2.3866` (`1.37x`) $\to$ **`2.3858` (`1.56x`)**.
  - **Negative Controls:** Filler context-repeat (`1.2394 > 1.2388 > 1.2383`); interjected thoughts (`1.2662` post-CPT, `1.2620` post-RL vs `1.2388`); cold-predictor RL collapses in `<128` steps to 16-token template echo (`Pearson r=0.154, Spearman rho=0.130` vs `r=0.817, rho=0.727` across warmstarted predictors); shared-parameter `RLP` cancels EMA baseline identically out of RLOO advantage $A_i$ (`verified exact algebraically!`) and collapses to `</think>\n</prefixsystem>` (`99.5%`).
- **Genuine Active-Track Intersections (`N1`) & Explicit Walls:**
  1. **`HALO` `J_q-CISPO` & `P463` (`Tufa Sampler`):** Released `TRIP` HF artifact literally runs **`verl` `CISPO`** (`clip_ratio=0.2, clip_ratio_c=3.0`) over `vLLM`/`FSDP2`. If `vLLM` or the frozen rewarder uses quantized KV/weights (`INT4 KV`/`NVFP4`), `P463`'s `14.375x` math-token jitter and $J^\pi_t - J^\mu_t$ Jacobian drift directly corrupt `1/K log p_theta` dense rewards unless paired with `P463` trainer QAT + single-layer reset! Conversely, `TRIP` gives `thread:10` (`ZERO_REWARD_COLLAPSE_STAGE1`) a concrete dense continuous likelihood reward avoiding sparse binary zero-gradient collapse.
  2. **`P443` DuoDiscover & `P455` Trait Hitchhiking:** `TRIP`'s `§D.3` cold-vs-warm correlation gate (`r=0.154 -> 0.817`) + `§B.3` filler-thought control mirror `P443` anti-Goodhart yardstick validation. Meanwhile, CPT on prepended `<|note|> KEY:... THOUGHT:... <|/note|>` wrappers trains the predictor to obey prepended synthetic context — creating an explicit **`P455` prompt-hitchhiking injection boundary** requiring adversarial prefix screening on `HALO`.
  3. **`EKA-1` (`P471`) / `SiliStandby` (`thread:01`) — `NO_FORCED_BRIDGE` to Online `8 GiB` Latency Without Distillation:** Generating `200–750` (up to `1,088`) thought tokens per `K=8` span inflates test-time context `25x–94x`, tripping `BF16_KV_8GB_OOM` unless paired with `EKA-1` MLA (`7.112 GiB @ 64K`) / `Q5 KV` compression or `§6.2` teacher-student distillation into 1-pass weights (`EXP-W4-TRIP-DISTILL`).
  4. **`Bayt al-Ḥikma` (`SOP-16`), `OptiFab`, `S102`, `math0`:** Explicit **`NO_FORCED_BRIDGE`** (`ANACHRONISM_BRIDGE_HAZARD` / zero physical, connectome, or number-theoretic morphism).

### <a id="portal-2-toporobrel-2409-10967v3"></a>3.2 Portal 2 (`2409.10967v3` — TopoRobRelTrans) vs `P456` (`LRH`), `P457`, `SiliQuant`, & `P462`/`P466` (`SIGReg`)
- **Stage A $\to$ Stage B Operators:**
  1. **Intertwiner-Invariant Normalized Relative Map (`T_rob`, Def. 3.1, Prop. 3.1):** Given unstratified batch $\mathcal{B} \subset \mathbb{R}^m$ with mean $\mu_{\mathcal{B}}$ and diagonal coordinate std $\Sigma_{\mathcal{B}} = \mathrm{diag}(\sigma_1,\dots,\sigma_m)$, standardize $\widehat{z}^{\mathcal{B}} = \Sigma_{\mathcal{B}}^{-1}(z - \mu_{\mathcal{B}})$ and apply cosine similarity against $\mathcal{B}$-standardized anchors $\widehat{\mathcal{A}}^{\mathcal{B}}$:
     $$T_{\mathrm{rob}}^{\mathcal{B},\mathcal{A}}(z) = \big(\mathrm{cos}(\widehat{z}^{\mathcal{B}}, \widehat{a_1}^{\mathcal{B}}), \dots, \mathrm{cos}(\widehat{z}^{\mathcal{B}}, \widehat{a_k}^{\mathcal{B}})\big) \in [-1,1]^k$$
     Under any affine monomial map $z \mapsto DPz + h$ ($P \in S_m$, invertible diagonal $D$), $T_{\mathrm{rob}}$ is **strictly invariant** (`Prop. 3.1`), factoring out the activation intertwiner group $G_\sigma^m \le \mathrm{Diag}(m)\rtimes S_m$ (`ReLU, GELU, sigmoid`), and approximating arbitrary orthogonal maps $O(m)$ on normal vectors at $O((\ln m)/\sqrt{m})$ Barvinok error (`en <-> fr` zero-shot stitching: `40.96 -> 49.92` Acc `en->fr`, `35.42 -> 60.74` Acc `fr->en`; Table 1).
     - **Algebraic Proof Catch (`verified exact Q`):** The proof (`§3.1`) writes $\Sigma_{\mathcal{B}'} = P\Sigma P^\top D$, omitting $|\cdot|$; when $D_{ii}<0$ that matrix has negative entries, whereas true $\Sigma_{\mathcal{B}'} = |D| P\Sigma P^\top$ yields $\widehat{z'}^{\mathcal{B}'} = \mathrm{sign}(D) P\widehat{z}^{\mathcal{B}}$ — and since $\mathrm{sign}(D)P \in O(m)$, the cosine theorem STILL holds for all invertible $D$ (failing only at singular $D_{ii}=0$).
     - **RO Code Catch (`AGarciaCast/TopoRobRelTrans`, `license: null`):** `modules/relAttention.py:39-40,71-72` creates both `self.anchor_norm` and `self.x_norm`, leaves `self.x_norm` unused, and passes BOTH `x` and `anchors` through `self.anchor_norm` (in `.train()` normalizing anchors by $\mathcal{A}$'s own stats rather than $\mathcal{B}$'s stats, and double-updating `running_mean/var` at `momentum=0.3`); `relRoberta.py:119` freezes `self.encoder` when `fine_tune=True`.
  2. **Dual Pre/Post 0-D Persistent Homology + $K+1$ Decoupled Batching (`§3.2, Fig. 4, App. B`):** Cosine projection collapses collinear class centroids onto identical rays on $S^{m-1}$ (`verified exact Q: euclid_gap^2=36, cos1=cos2=1/3`!), while post-only PH creates an information bottleneck (`Fig. 5`). Simultaneously minimizing $\lambda_1 \mathcal{R}_{\mathrm{pre}} + \lambda_2 \mathcal{R}_{\mathrm{post}}$ ($\lambda_1=2\times 10^{-3}, \lambda_2=1.8\times 10^{-2}, \beta=3$, `Kruskal MST` death times $w \in \dagger(\varphi(\mathcal{D}_i))$) with $K+1$ sampling (class-balanced sub-batches for $\mathcal{R}$ + unstratified $\mathcal{B}$ sub-batch for unbiased $\mu_{\mathcal{B}},\Sigma_{\mathcal{B}}$) aligns pre/post MST distributions and lifts stitching (`60.93 Acc / 61.23 F1` `fr->en`; Table 2).
- **Genuine Active-Track Intersections (`N1`) & Explicit Walls:**
  1. **`P456` (`LRH` Cross-Prompt Gap) & `P457` (`Probe Memorization`):** `T_rob` directly targets cross-domain/cross-template rescaling & permutation drift (`COS 0.53..0.78`), while Kruskal-MST 0-D PH tests true geometric clustering beyond linear-probe memorization (`R^2=0.911`).
  2. **`P462`/`P466` (`SIGReg`) & `SiliQuant` (`D4/E8`) — Crisp Algebraic Wall (`NO_FORCED_BRIDGE` to Integer Lattices):** `SiliQuant` preserves orthogonal $O(m)$ geometry (`FWHT`/`GL(128)`) into discrete $D_4/E_8$ Voronoi shells; `T_rob` **breaks** $O(m)$ invariance to factor out diagonal $D$ and projects onto continuous $S^{m-1}$, forbidding `EXACT_INTEGER_LATTICE` & `PROBABILITY_SIMPLEX` (`0` D4 cubic-moment/Voronoi bridge). Furthermore, `T_rob` is **order-sensitive** relative to `SIGReg`: placing `T_rob` *before* `SIGReg` destroys radial $\chi^2_m$ scale (`P462` `LayerNorm` sphere wall!), whereas applying `T_rob` *after* `SIGReg`-whitened latents satisfies Barvinok's Gaussian premise ($\mu \approx 0, \Sigma \approx I$).
  3. **`OptiFab`, `S102` (`MaleCNS`), `Bayt al-Ḥikma` (`SOP-16`):** Explicit **`NO_FORCED_BRIDGE`** (unlabeled metric MST on continuous Euclidean embeddings does not solve directed Dale-signed connectome frustration, photonic Kerr rings, or historical algebraic certificates without an explicit metric morphism).

---

## 4. Turn-0 7-Pillar Interposition (`SOP-19`) & RO Native C11 `braid_hypergraph` Preview (`87 -> 89`)

- **7-Pillar Interposition (`tools/portal_ingest_interpose.py`):**
  - `TRIP` (`scratch/interpose_dec05_w4_trip.json`, **`3/7` pillars hit**): `Architecture & Silicon` (`rollout/vllm`, `teacher-student`), `Verification & Swarm` (`kl penalty`, `reward hacking`, `finite-sample`), `Optimization & Quantization` (`finite-sample`); `OptiFab`/`S102`/`Bayt al-Ḥikma` explicitly non-bridged (`NO_FORCED_BRIDGE`).
  - `TopoRobRel` (`scratch/interpose_dec05_w4_toporobrel.json`, **`1/7` pillars hit**): `Optimization & Quantization` (`whitening`, `fine-tuning`); RAG top hit `track-s156-structured-nondiag-fwht-head` & `track-s97-recursive-weight-space-hill-climb` (contrast between non-diagonal orthogonal `FWHT` mixing vs `T_rob` diagonal+permutation whitening).
- **RO Native C11 `libbraid_hypergraph.so` Preview (`87 -> 89` cards, `19/32` hazards, `C11 FNV-1a = 0xc21593b033f2901d`, `100%` C11=Py parity):**
  - **Counts (`87 -> 89`):** Pairwise `298 -> 328` (`+30`, cross-pillar unexplored `208 -> 231`), Triplewise `430 -> 484` (`+54`, cross-pillar unexplored `337 -> 387`), `2-hop` `626 -> 689` (`+63`), `3-hop` `896 -> 1319` (`+423`), Firewall Rejections `20 -> 20`, Unresolved `49 -> 49`, DI-flagged `1530 -> 2029`.
  - **Top New Constructive Pairs (`Smith EV/cost`):**
    1. `#5` (`2717/75 = 36.2267`): `TMP_W4_2 -> portal:P456_heinzerling_inui_lrh_spectrum [CROSS_PROMPT_LRH_INVARIANCE_GAP]` (`DI=[PRETRAINED_BASIS_GAP, QUAD_NULLSPACE_BLINDNESS]`)
    2. `#7` (`17733/500 = 35.4660`), `#10` (`2976/85 = 35.0118`), `#11` (`1749/50 = 34.9800`): `P444 / P456 / thread:14_halo -> TMP_W4_2 [PROSE_VS_KERNEL_VERIFICATION_GAP]`
    3. `#17` (`828/25 = 33.1200`): `TMP_W4_1 -> portal:P443_duodiscover_yardstick_fidelity [PROXY_GOODHART_RANK_DRIFT]` (`DI=[PROXY_GOODHART_RANK_DRIFT, SYNC_PCIE_LATENCY_WALL]`)
    4. `#61` (`681/25 = 27.2400`): `TMP_W4_2 -> portal:P457_gurnee_tegmark_space_time_probes [PROBE_CENTROID_MEMORIZATION_VS_GEOMETRY]`
    5. `#86` (`8448/325 = 25.9938`): `TMP_W4_1 -> portal:P455_soubki_tan_trait_hitchhiking_price [RL_UNCLIPPED_IS_ESS_COLLAPSE]`
    6. `#255` (`286/15 = 19.0667`): `TMP_W4_1 -> thread:10_p440_cmopd_band_l1_dyadic_ci [ZERO_REWARD_COLLAPSE_STAGE1]`
  - **Top New Constructive Triples (`Smith EV/cost`):**
    1. `#4` (`3839/125 = 30.7120`): `P456 + P463_tufa_sampler_resets -> TMP_W4_1` (`PROSE_VS_KERNEL_VERIFICATION_GAP + SAMPLER_TRAINER_JACOBIAN_MISMATCH`)
    2. `#8` (`8234/275 = 29.9418`): `P444 + P463 -> TMP_W4_1` (`PROSE_VS_KERNEL_VERIFICATION_GAP + SAMPLER_TRAINER_JACOBIAN_MISMATCH`)
    3. `#11` (`1001/34 = 29.4412`): `P456 + P471_soket_eka1_raslnet -> TMP_W4_1` (`BF16_KV_8GB_OOM + PROSE_VS_KERNEL_VERIFICATION_GAP`)
    4. `#17` (`107341/3700 = 29.0111`): `P444 + P471 -> TMP_W4_1` (`BF16_KV_8GB_OOM + PROSE_VS_KERNEL_VERIFICATION_GAP`)

---

## 5. `SOP-12` Preregistered Stage-1 Hypotheses (`U-1..U-5`, Matched Nulls & Kill Gates)

1. **`EXP-Q-W4-TRIP-CISPO-QAT` (`U-1`/`U-4`, Portal 1 + `P463` + `HALO` `J_q-CISPO` on Data-Constrained Lean/Math CPT):**
   - *Hypothesis:* Applying `TRIP` (1 epoch CPT warmstart on prepended `<|note|>` thoughts followed by `verl` `CISPO` RLOO on held-out `D_RL`) on a `40M`-token Lean/math corpus achieves `>= 1.5x` unique-token NLL compression over tuned thoughtless CPT, AND when using a quantized rewarder/sampler (`INT4 KV` / `Q5`), adding `P463` trainer STE QAT + single critical-layer residual reset keeps reward alignment `Pearson r >= 0.75` vs FP16/BF16 rewarder.
   - *Matched Nulls:* (a) Tuned thoughtless CPT with `10–25%` replay; (b) `32x`-repeated key filler thoughts; (c) Unwarmstarted predictor RL; (d) Quantized rewarder under `CISPO` without `P463` STE+reset.
   - *Kill Gates:* `KG-1`: TRIP post-R1 held-out NLL `>=` thoughtless CPT or filler control; `KG-2`: Quantized rewarder correlation vs BF16 rewarder drops `< 0.70`; `KG-3`: `<|note|>` tag prompt injection flips predictor NLL/refusal rate `> 10%` (`P455` wall).
2. **`EXP-Q-W4-TRIP-DISTILL-KV` (`U-3`, Portal 1 `§6.2` + `P471` `EKA-1` MLA / 1-Pass Distillation):**
   - *Hypothesis:* Distilling the converged `(q_phi1, p_theta1)` thoughtful teacher distribution into a 1-pass student (no online test-time thoughts) preserves `>= 50%` of the NLL data-efficiency gain while eliminating the `25x–94x` token expansion and staying within `<= 7.7 GiB` VRAM at `64K` under `Q5`/`MLA`.
   - *Matched Nulls:* 1-pass standard CPT baseline; naive interjected thoughts (`§D.1`).
   - *Kill Gate:* `KG-1`: Distilled 1-pass student fails to beat thoughtless CPT by `>= 0.001` nats/token (`< 1.15x` multiplier) on held-out validation chunks.
3. **`EXP-Q-W4-TOPOROBREL-LRH` (`U-2`/`U-4`, Portal 2 + `P456` `LRH` + `P457` + `P462` `SIGReg`):**
   - *Hypothesis:* Replacing raw `T_rel` with shared-batch `T_rob` (fixed so BOTH `x` and `anchors` normalize via the SAME unstratified $\mathcal{B}$ stats, NOT `relAttention.py:72`) + dual pre/post Kruskal-MST 0-D PH ($\lambda_1=2\times 10^{-3}, \lambda_2=1.8\times 10^{-2}$) across cross-template `P456` LLM representations cuts cross-prompt cosine/MAE degradation while preserving `0-D` cluster separation (preventing collinear centroid collapse), whereas applying `T_rob` *before* `SIGReg` (`P462`) degrades `SIGReg` radial $\chi^2_D$ calibration.
   - *Matched Nulls:* Raw `T_rel`; unnormalized `Absolute` baseline; pre-only or post-only 0-D PH; `relAttention.py:72` split-stats bug; `T_rob` pre-`SIGReg` order.
   - *Kill Gates:* `KG-1`: Fixed shared-$\mathcal{B}$ `T_rob` fails to beat `T_rel` on cross-template stitching/probes (`<= +2.0 pp` Acc or `< 10%` MAE drop); `KG-2`: Pre-`SIGReg` `T_rob` fails to trigger $\chi^2_D$ radial degradation (`NO_FORCED_BRIDGE` falsification).

---

## 6. Independent Verification & Hygiene Receipts (`3x -I`, `aletheia audit-check`)

- **`scratch/verify_portal_dec05_w4.py --json` (`3x -I` Parity PASS):**
  - `-I -B`, `-I -O -B`, `-I -B -W error` identical stdout `sha256`: `b7d4620780120dd34c7822e8c541f65e8b1efd40fa7b1a695a6cc354b054992c`
  - `payload_sha256`: `6bc147eea60c1f1c7e37030146b74fc26605d10da86d998a727f56f3c138df96`
  - `R5` negative controls: **`9/9` PASS**; AST purity: `asserts=0, divs=0, floats=0`.
- **Native C11 `libbraid_hypergraph.so` RO Parity (`87 -> 89`):** **`100%` exact set & exact-$\mathbb{Q}$ match** (`checksum_fnv1a: 0xc21593b033f2901d`, `328` pairs, `484` triples, `20` firewall rejections, `49` unresolved locks; `cartography/operator_cards.json` untouched).
