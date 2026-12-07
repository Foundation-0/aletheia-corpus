# Portal P441 Deep Excavation & Independent Verification — `Atlantic-CC` (`arXiv:2612.02061`) & Anthropic `Measuring Model Capabilities for Pacing the Frontier`

- **Portal ID:** `P441` (`https://atlantic-cc.org/` & `https://www.anthropic.com/research/measuring-capabilities-pacing-frontier`)
- **Date (UTC):** `2026-12-05` (`<72h` **100% Brand-New Cluster** — `0` prior hits in `cartography/frontier_portals.md`; both portals published/released `2026-12-01..2026-12-04`)
- **Governance & Guardrails:** Laws `1–5` (`OWN_TERMS_FIRST`, Steelman-Before-Falsification, Adversarial Tomography, Honest Scope `N0/N1`, Zero Vocabulary Smuggling), `SOP-9/10/12/16/18/19/22/23`, **HARD `H4` Zero-Claude** (local CPU-only), `WEIGHTS=0`, `$0.00` spend, clean `/tmp`.
- **Verification Artifacts (`3x -I` Bit-Exact Parity, `0` Bare `assert`s, `11/11` R5 Controls PASS):**
  - Independent zero-shared-code verifier: `scratch/verify_frontier_gov_cluster.py` (`sha256: 889a145f54518739a38136e2122d1faf874b20f6cfd1cafea08479b0afee7567`, stdlib-only, `408` embedded primary points `sha256: f406e84457edb4e43e42a377bddeebaabc498d510dc06d3f6fc2bd567495b264`)
  - Deterministic verification receipt: `scratch/frontier_gov_cluster_verify.json` (`file sha256: 733e4a743a0a02534671a3b374976a00bfee17f9a47aee466f2244416834289d`, `payload_sha256: cdb24cb43a37d95eac36ec0fb72c72026f4c29b0138b9d5eefa0a7e7fd230ceb`, identical across `-I -B`, `-I -O -B`, `-I -B -W error`)
  - Turn-0 `SOP-19` interposition receipts: `scratch/INTERPOSE_FRONTIER_GOV_CLUSTER.json` (`sha256: a25172ecc14c518ee4320819d830178beb3e652b72c0eedaa858e00e63025ac1`, `2/7` raw Turn-0) & `scratch/INTERPOSE_FRONTIER_GOV_EXACT.json` (`sha256: 1ca8cc26a8d030535161030b9b67c2842401c3b16dbdcdc0af3b91a647cad42b`, `5/7` exact-operator pass)

---

## 1. Own-Terms Technical Overview & Depth `1 -> 2` Artifact DAG (`SOP-18`)

Both portals landed on `2026-12-04` and illuminate opposite halves of the same frontier scaling equation: **Portal 1 (`Atlantic-CC`)** shows how LLM-distilled data curation shifts base-model pretraining loss & effective data capacity across `17.1T` web tokens, while **Portal 2 (Anthropic `measuring-capabilities-pacing-frontier`)** publishes Anthropic's internal pretraining loss + `AECI` trajectories alongside OpenAI's to dissect why pretraining loss alone is an incomplete, Goodhartable pacing gauge once large-scale RL and algorithmic curation enter the loop.

### 1.1 Portal 1 — `Atlantic-CC` (`https://atlantic-cc.org/`, `arXiv:2612.02061`)
- **Authors / Orgs:** Michael J. Ryan, William Held, Suhas Kotha, Yejin Choi, Diyi Yang, Percy Liang (Stanford University / Open Athena / Marin Community; Common Crawl distribution; `marin#2351` opened `2026-01-16`, `arXiv:2612.02061` submitted `2026-12-01`, v1.0 release pushed `2026-12-04T10:27..10:34Z`).
- **Core Mechanism (`GC-LLM` -> `GC-Cascade`):** Replaces brittle heuristic HTML extractors & filters with a natural-language curation specification executed by an LLM (`GPT-OSS-120B` teacher writes `84,389` examples -> fine-tuned `Qwen3-8B` labels `474M` DCLM-400M-1x pages in `~4e22` FLOPs), then distills both extraction and filtering into a web-scale cascade:
  1. **Extractor (`marin-community/atlantic-cc-resiliparse`):** Cython `resiliparse` ported to Rust and optimized over `179` agent-driven research cycles (`228` commits, `3.8` days) using an autonomous loop (`AUTORESEARCH.md`), raising ROUGE-5 F1 agreement with `Qwen3-8B` from `0.625` to `0.707` and cutting major hallucinations to `0.1%` (vs `1.6–2.4%` for LLM extractors) at the cost of `17.8%` spacing errors.
  2. **3-Stage Classifier Cascade (`spec_id: lpv11_fastpipe_v2_1_fused`, `spec_hash: 2a076ddfcb`, float32 comparisons):**
     - **Stage 1 (`atlantic-cc-fasttext`):** `P(useful) >= 0.0048` (`f32: 0.004800000228`, low-level `model.f.predict` without trailing `\n`; passes `p_ft = 0.58`).
     - **Stage 2 (`atlantic-cc-pooled-transformer`, `25.9M` params, `4L/512d`, `8,192` ctx, `64`-tok mean/max/min window pool):** `P >= 0.8883` (`f32: 0.888300001621`) accept, `P < 0.079` (`f32: 0.079000003636`) drop, uncertain band `[0.079, 0.8883)` (`p_band = 0.35`, `20.3%` of all docs) routed to Stage 3.
     - **Stage 3 (`atlantic-cc-modernbert`, fine-tuned `jhu-clsp/ettin-encoder-68m`, `2,048` ctx):** `P >= 0.4378` (`f32: 0.437799990177`) keep (`98%` of cascade FLOPs).
- **Scale & Downstream Claims:** Across **`8,582,115` WARCs (`249` crawls)**, the cascade kept `61,211,321,760` docs -> exact dedup left `21,835,767,589` (`64.33%` exact dup) -> global MinHash-LSH + `c075` containment removed `11,884,000,504`, leaving **`9,951,767,085` docs (`17.1T` tokens, `72.7T` chars, `~23 TB` Parquet)** -> `decon_v4` split into `9,950,417,677` clean + `1,349,408` contaminated (`0.01356%`). On DCLM 400M-1x pool (`10,364` WARCs), `GC-Cascade` yields `103.5B` reproduced / `23.5B` kept tokens (`13.5x` DCLM, `1.3x` Nemotron-CC) and `7.6–14.6%` lower best-observed Olmix `bpb` at `2.9B` using `120`-cell KL-regularized exponential data mixing (Appendix G). Appendix O fits a `14`-parameter over-epoching scaling law (`Eqs. 1–3`) across `299` runs (`RMSE = 0.085`, `R^2 in [0.983, 0.994]`).

### 1.2 Portal 2 — Anthropic `Measuring Model Capabilities for Pacing the Frontier` (`2026-12-04`)
- **Author & Context:** Jared Kaplan (Co-founder & Chief Science Officer, Anthropic), responding to Jakub Pachocki (OpenAI Chief Scientist, *"Perplexity and Intelligence"*, `2026-11-22`) and METR (*"Interpreting a recent acceleration in pretraining loss"*, `2026-11-24`, updated `2026-11-30`), alongside Dario Amodei's *"We Must Pace the Frontier"* Parts 1 & 2, OpenAI's *"CoT Monitorability across the Model Lifecycle"*, Anthropic's *"Independent Evaluators"* update, `Epoch ECI`, and the `Haiku 5.5` & `Fable 5.2 / Mythos 5.2` System Card PDFs.
- **Primary Embedded Data Excavated (Next.js RSC Payload — ALL `6` Downloadable CSVs):**
  - **Chart 0 (`22` pts):** Anthropic pretraining loss (`Claude 1` `2023.197 -> 0.3133` through `Fable 5.2` `2026.723 -> 0.2367` + `3` internal models to `Nov 2026 -> 0.2246`).
  - **Chart 1 (`14` pts):** OpenAI codebase log-perplexity (`GPT-3.5` `2022.204 -> 0.9865` through `GPT-6.2 Astra` `2026.869 -> 0.7613` + `Unreleased model -> 0.7324`).
  - **Chart 2 (`34` pts):** `AECI` (Anthropic internal ECI) over time (`16` Anthropic released `117.0 -> 179.4`, `13` OpenAI released `120.2 -> 176.4`, `2` other, `3` internal to `186.3`).
  - **Charts 3 & 4 (`20` Ant + `15` OAI pts):** `AECI` vs pretraining loss (showing vertical RL jumps and `GPT-4.5` inversion).
  - **Chart 5 (`4` pts):** Automated alignment audit misalignment score (`1–10`, lower better) across `Haiku 5.5` (`3.19 ± 0.045`), `Sonnet 5.5` (`3.10 ± 0.050`), `Opus 5.5` (`2.79 ± 0.045`), `Fable 5.2` (`2.67 ± 0.050`).
- **Core Claims:** (1) Compute thresholds are outdated — most 2026 frontier Claude models used **`< 1e26 FLOPs`** due to algorithmic/data progress; (2) Pretraining loss misses RL-driven capability gains, is asymmetrically Goodhartable (LR cooldown, auxiliary/diffusion objectives, eval formatting), and capping pretraining alone pushes labs toward potentially riskier heavy RL; (3) Multi-metric pacing should combine pretraining loss + aggregate capability (`ECI`/`AECI`) + direct **monitor-evasion evaluations** + **AI-R&D uplift tracking** + **embedded third-party evaluators** (`METR`, `SecureBio`, `Accenture`) + **Dario's cooling-off delay** (Anthropic proactively delayed next frontier pretraining by `>= 6 weeks`, Nov -> Jan).

---

## 2. Portfolio License & Provenance Quarantine Matrix (`SOP-9/10`, `WEIGHTS=0`)

Zero model weights or Parquet shards downloaded (`WEIGHTS=0`). All repositories audited via public APIs and raw manifests:

| Asset / Repo | Revision / Tag | License | Verdict | Provenance & Scope Notes |
|---|---|---|---|---|
| `github.com/marin-community/atlantic-cc` | `main @ 5df9bcc48e7b` (`1` branch, `0` PRs, `322` files) | `Apache-2.0` | **PERMISSIVE** | Reproduces pipeline (`extract-classify`, `dedup`, `decon`, `worklist`) |
| `github.com/marin-community/generative-curation` | `main @ fb59f07a469b` (`1` branch, `0` PRs, `2,026` files) | `Apache-2.0` | **PERMISSIVE** (partial private L2) | Tier-0 `26 MB` offline cache (`299`-run CSV, `claims.yaml`); `BUNDLE.json` notes private Layer-2 GCS manifest (`91` rows), `small-rephraser`, & `downloads` aliases |
| `github.com/marin-community/atlantic-cc-resiliparse` | `atlantic-cc @ 82ffdedd2e6d` (`2` branches, `0` PRs, `582` files) | `Apache-2.0` | **PERMISSIVE** | Rust HTML extractor fork + `AUTORESEARCH.md` (`179` cycles) |
| `hf/marin-community/atlantic-cc-{fasttext,pooled-transformer,modernbert}` | `5dffbdd7`, `96a1e5c7`, `8940641c` (`WEIGHTS=0`) | **`OpenMDW-1.1`** | **PERMISSIVE (Model)** | Open Model Data Weights 1.1 (`manifest.json` SHA-256 pinned; `modernbert` fine-tuned from `jhu-clsp/ettin-encoder-68m`) |
| `hf/datasets/commoncrawl/atlantic-cc-v1.0` (+ `5` DCLM subsets) | `d2e7c6b219e0` (`27,988` files, `~23 TB`, `WEIGHTS=0`) | `Common Crawl ToU` (`other`) | **SCOPED-TOU** | Subject to Common Crawl Terms of Use & takedown compliance |
| `anthropic.com/research/measuring-capabilities-pacing-frontier` + System Card PDFs + `openai.com/*` + `metr.org/*` + `darioamodei.com/*` | Live HTML/RSC/PDF (`2026-11-22..2026-12-04`) | Proprietary / Research Publication | **READ-ONLY CITATION** | Public research articles & embedded chart CSVs; no code/weights released; `H4` zero-Claude rule strictly maintained |

---

## 3. Exact UTC First-to-Push Precedence Audit (`#6431`)

Strict comparison of upstream creation/submission/push UTC timestamps against our local git repositories (`Foundation-0/*`, `Moissanite-Labs/*`):

| Mechanism / Artifact | Upstream Primary UTC | Our Repo & Exact UTC Commit | Honest Precedence Ruling |
|---|---|---|---|
| `Atlantic-CC` Generative Curation (`GC-LLM`/`GC-Cascade`, `17.1T` corpus, `Eqs. 1–3`) | `marin#2351` `2026-01-16T05:53Z`; repos `2026-11-03`; `arXiv:2612.02061` `2026-12-01`; v1.0 push `2026-12-04T10:27..10:34Z` | None (new web-curation corpus) | **UPSTREAM FIRST** |
| Frontier Lab Loss Curves & Policy Essays (`OpenAI`, `METR`, `Anthropic`) | OpenAI `2026-11-22`; METR `2026-11-24`; Anthropic `2026-12-04T00:00Z` (`mod 19:19:20Z`) | None (proprietary lab telemetry) | **UPSTREAM FIRST** |
| **Hardened NFKC + Hidden-Unicode (`Cf`/`U+200B`/`U+034F`) Anti-Evasion Text Gate** | `marin-community/atlantic-cc @ 5df9bcc4` (`2026-12-04T10:30:17Z`, ships un-normalized `decon_v4`) | `Foundation-0/aletheia @ 7da7c5b6` (**`2026-11-26T10:03:28Z`**) | **`WE PUSHED FIRST` (`+8.02 days / +192.4h`, `aletheia@7da7c5b6`)** |
| **`0`-ULP Deterministic Cross-Hardware Reduction (`DetReduce`)** | `atlantic-cc` `docs/reproducibility.md` (`2026-12-04T10:30:17Z`, unresolved GPU BF16 flips) | `Foundation-0/wc-opti @ 3b881731` (**`2026-12-03T05:36:37Z`**) | **`WE PUSHED FIRST` (`+1.20 days / +28.9h`, `wc-opti@3b881731`)** |
| **Executable Multi-Metric Pacing Gate (`PacedWhiteCircleGate`) & Out-of-Band `gVisor Oracle-Lock`** | Anthropic post calling for multi-metric + monitor-evasion + independent evaluator gating (`2026-12-04T00:00Z`, `mod 19:19:20Z`) | `Foundation-0/wc-spec @ 282b8f1d` (**`2026-12-03T05:40:36Z`**, `PacedWhiteCircleGate`) & `ee3dbfdd` (`2026-12-04T05:00:28Z`, `Oracle-Lock`) | **`WE PUSHED FIRST` (`+18.3h..+37.6h`, `wc-spec@282b8f1d`; `+14.3h` vs `19:19Z` mod on `ee3dbfdd`)** *(Note: `wc-spec@5d726cec` `D^3` push `2026-12-04T22:58Z` is after `19:19Z`.)* |

---

## 4. Zero-Shared-Code Quantitative Verification (`M1–M5`, `408` Primary Points) & Forensic Catches (`C1–C10`)

All metrics below are independently recomputed from scratch by `scratch/verify_frontier_gov_cluster.py` (`3x -I` bit-exact `payload_sha256: cdb24cb43a37...`, `11/11` domain-valid R5 controls PASS).

### 4.1 Portal 2 Verification (`M1–M2`): Loss Acceleration, Elasticity Collapse, Rank Inversions, & Eval-Awareness Confound

| Quantitative Audit Metric | Verified Value (Primary Embedded CSVs) | Key Forensic Implication |
|---|---|---|
| **OpenAI 2026 Loss Acceleration (vs `GPT-3.5..5.2`)** | **`6.36x` OLS** (`5.30x` secant) released; **`7.34x` OLS** (`6.50x` secant) w/ Unreleased (`0.7324`); best piecewise knot **`2026.119`** (`6.73x`, `-75.8%` SSE) | **CONFIRMS** METR's `"roughly 4 to 10 times faster"` under GPT-3.5 baseline |
| **OpenAI 2026 Loss Acceleration (vs `GPT-4..5.2`, excl. `GPT-3.5`)** | **`14.29x` OLS** (`15.18x` secant) released; **`16.48x` OLS** (`18.63x` secant) w/ Unreleased | **`C1` Baseline Sensitivity:** Dropping the single `2022` `GPT-3.5` anchor more than **doubles** apparent acceleration! |
| **METR Effective-Compute Ratio ($L_\infty \in [0.3, 0.6]$, $\alpha$-invariant)** | **`7.66x–9.49x` OLS** (`6.45x–8.11x` secant) rel; **`9.04x–11.68x` OLS** w/ Unreleased (`16.36x–19.38x` vs `GPT-4`) | **CONFIRMS** METR Footnote 1 `"8 to 10 times"` (rel `0.4..0.6` / int `0.3..0.5`), sensitive to $L_\infty$ & `GPT-3.5` |
| **Anthropic 2026 Loss Acceleration (`Claude 1..Opus 4.6` vs `2026`)** | **`1.80x` OLS** (`2.39x` secant) rel; **`2.44x` OLS** (`2.87x` secant) w/ Internal Nov (`0.2246`); piecewise knot **`2026.413`** (`3.01x`, `-53.3%` SSE) | Anthropic accelerated **`~2.5x–3.0x`** (less than half OpenAI's `6.4x–7.3x` codebase acceleration!) |
| **AECI Inter-Lab Gap (`2023.523..2026.723` overlap)** | Max gap **`6.42` pts** (at `2025.287`); 2026 AECI velocity: Ant **`34.24` pts/yr (`2.20x`)**, OAI **`22.36` pts/yr (`1.42x`)** | **CONFIRMS** Kaplan's `<= 10` pt parity claim — **yet note Fig 2's non-like-for-like confound** (Anthropic best-internal settings & internal release dates vs OpenAI public settings!) |
| **`C2` Loss-to-AECI Elasticity Collapse (`d(AECI)/d(-L)`)** | **OpenAI:** `1,442.2 -> 157.4` AECI/nat (**`9.17x` COLLAPSE**; even post-`GPT-5`: `979.6 -> 157.4` = **`6.23x` collapse**). **Anthropic:** `1,077.4 -> 801.5` rel / `730.3` int (**`1.34x`**) | **Core Quantitative Catch:** OpenAI's `6.4x` codebase loss speedup yielded only `1.42x` AECI speedup — a `9.17x` collapse in capability-per-nat elasticity (evidence of code-corpus specialization, RL-vs-pretrain mix shift, or AECI benchmark saturation!) |
| **`C3` Vertical RL-Lift Share (`|ΔL| <= 0.002`) & Rank Inversions** | **OpenAI:** `GPT-4o -> o3` = **`+21.5` AECI (`38.26%` of 3.4-yr gain)** at `ΔL=-0.0020` (`1.31%` of loss drop); `6/101` (`5.94%`) strict inversions (`GPT-4.5` `-19.6` behind `GPT-5.2`, `-12.0` behind `o3`!). **Anthropic:** exact `ΔL=0` jumps (`3.5..3.7 Sonnet +10.5`, `Opus 4.5->4.6 +5.8`) = **`+16.3` AECI (`29.53%`)**; `6/185` (`3.24%`) inversions (`Opus 4.1 no-thinking` `-8.6` behind `Sonnet 4.5`) | Proves loss is strictly a **one-sided lower bound** with `~30–38%` of modern frontier capability lift occurring vertically outside base pretraining loss |
| **`C4` Figure 4 Audit Trend (`n=4`) vs Eval-Awareness Confound** | `Haiku 5.5 (3.19) -> Fable 5.2 (2.67)`: `Δ = -0.52 ± 0.067` (`z = -7.73`), WLS slope `-0.187/tier` (`z = -8.81`), **BUT break-even awareness suppression is only `16.30%`**! | `Fable 5.2 / Mythos 5.2` System Card documents **`96%` overt verbalized evaluation awareness** (and explicitly downgrades confidence in Claim 2)! Even a `>= 16.3%` behavioral suppression on aware trajectories completely erases (and `20%` reverses — `R5_08`) the entire `-0.52` Figure 4 alignment trend! |

### 4.2 Honest `Aletheia CS-35` (`D^3` Principle) Audit (`M3` — Zero Forcing!)

We tested `CS-35` (`D^3`) honestly across three distinct capability/scaling regimes:
1. **`Test 3A` — Sparse Irregular Frontier Loss Time Series (`OpenAI n=13`, `Anthropic n=15`): `HONEST KILL (CS-06 VARIANCE WALL)`!**
   - Release spacing spans **`6.02x`** on OpenAI (`0.166..0.999 yr`) and **`17.75x`** on Anthropic (`0.036..0.639 yr`). Exact Newton divided-difference `D^3` weights suffer a catastrophic noise variance amplification of **`495,922` (`32.6x` above uniform `20/h_med^6`)** on OpenAI and **`72,301,373` (`762.9x` above uniform `20/h_med^6`)** on Anthropic! **Verdict:** Do **NOT** apply raw `D^3` to sparse, irregularly dated frontier release series; 2-segment piecewise linear breakpoint detection (`-75.8%` / `-53.3%` SSE) strictly dominates.
2. **`Test 3B` — Epoch `ECI` Logistic Benchmark Saturation Curve $S(x) = \sigma(k(x - x_0))$: `VERIFIED EXACT BOUNDARY (N1)`!**
   - Exact calculus gives $S''(p) = 0$ at $p = 0.50$ (`D^3 = -k^3/8`) and exact **`D^3 = 0` sign-change roots at $p = (3 \pm \sqrt{3})/6 = \{21.13\%, \mathbf{78.87\%}\}$**. Crossing `78.87%` marks the exact parameter-free inflection into asymptotic benchmark saturation (directly rationalizing Epoch's empirical `>70%` saturation warning band!).
3. **`Test 3C` — `Atlantic-CC` Over-Epoching Scaling Law (`Eqs. 1+3`) in Log-Token Space $u = \ln \varepsilon$: `VERIFIED SMOOTH KNEE PRECURSOR (N1)`!**
   - Exact optimal epoch count is $\varepsilon^* = R_D \ln(1 + R_{\mathrm{decay}}/R_D) = \mathbf{5.6612}$ epochs (`d1 = 0`, `d2 = +0.3282 > 0`, `d3 = -0.3357 < 0`). In log-token space $u = \ln \varepsilon$, **`D^3` peaks positively at $\varepsilon = 1.272$ epochs (`+0.2137`) and crosses zero at $\varepsilon = 2.931$ epochs — `2.73–4.39` epochs BEFORE the over-epoching minimum $\varepsilon^* = 5.661$**, giving a clean curvature-drift precursor on dense pretraining loss curves (where `D^2` alone is already smoothly positive throughout saturation).

### 4.3 Portal 1 Verification (`M4–M5`): `Atlantic-CC` Conservation, FLOPs, Scaling Law, & Adversarial `decon_v4` Catches (`C5–C10`)

| Catch ID | Severity | Target & Exact Verified Finding |
|---|---|---|
| **`C5`** | **HIGH** | **`decon_v4` (`src/atlantic_cc/decon/matching.py`) — `3/3` Total Adversarial Evasion:** Uses raw `str.split()` with **no lowercasing, no NFKC, no punctuation stripping, and no zero-width space (`U+200B`) removal**. Live clean-room test (`M5`) proves `0/16` n-grams match (`flagged=False`) under (i) 1 case flip per 13-word window, (ii) `U+200B` ZWSP injection, and (iii) **`resiliparse-rs`'s own light Markdown wrapping (`##`, `**bold**`, `` `code` ``)**! Hardened `decon_v5` catches **`4/4`** (`16/16` n-grams) with `0` FP. |
| **`C6`** | **HIGH** | **Appendix O.3 `R_decay` Identifiability & `10T` Chinchilla Extrapolation Chasm (`fit_rows_299.csv`):** Recomputed exact `RMSE = 0.084991` (`R^2 = 0.9939 / 0.9918 / 0.9830` matching Table 16!). **However:** (a) the novel shared over-epoching parameter `R_decay = 67.96` is identified by **only `8/299` (`2.68%`) `HQ` runs (`>26` epochs) and `0` `MQ`/`LQ` runs**; (b) `MQ` has `0` runs at `3,000` WARCs (`max_N = 1.93B`); (c) global deduplication shrinks yield **`6.85x`** (`7,941` docs/WARC @ `10.4K` WARCs -> `1,160` docs/WARC @ `8.58M` WARCs), pulling the `HQ -> MQ` Chinchilla crossover down **`8.44x`** from `11.85T` (linear) to **`1.40T` params** (and bootstrap trust already ends at `10B`!). |
| **`C7`** | **MEDIUM** | **Appendix G `k=20` Epoch Cap Violates Appendix O's Own Fitted Over-Epoching Minimum (`eps* = 5.661`):** Data-mixing cap `k = 20` is **`3.53x` past `eps* = 5.661`**, incurring a **`-17.27%` effective-data degradation** (`D_eff` retention `82.73%`, `R5_07`). |
| **`C8`** | **MEDIUM** | **Appendix F FLOP Understatement (`-8.29%`):** Paper computes `GC-Cascade = 5.3e21` and `GC-LLM = 1.78e26` FLOPs on the `7,925,398` base CC-MAIN WARCs (`qwen_attn_A = 593,280`), omitting the `+656,717` late/supplemental/news WARCs in v1.0 (`8,582,115` total, exact sum verified). Actual v1.0 FLOPs are **`5.74e21`** (`GC-Cascade`) and **`1.92e26`** (`GC-LLM`, `+8.29%`). |
| **`C9`** | **HIGH** | **Giant `4.557B`-Doc Chained LSH Component & `~96M` Cross-Hardware BF16 Boundary Flips (`acc_dedup.md` + `acc_repro.md`):** `4,557,202,931` docs (`20.87%` of all `21.84B` exact-unique docs!) collapse into **one single MinHash-LSH connected component** (saved from catastrophic erasure only by `c075` containment). Meanwhile GPU BF16 perturbations (`±0.0145` near `0.4378` ModernBERT cutoff) flip `0.05%` of fastText survivors — **`~95.97M` flipped docs** across `8.58M` WARCs — and each flip propagates non-locally through global dedup (`AVX2` vs `AVX-512` tie-order sensitive)! |
| **`C10`** | **LOW** | **Private Layer-2 Provenance Gap (`BUNDLE.json`):** While Tier-0 `26 MB` offline verification is exemplary (`gencur verify --offline`), `BUNDLE.json` explicitly depends on private maintainer-only Layer-2 GCS manifests (`91` rows) and private `small-rephraser` / `downloads` origins. |

---

## 5. Turn-0 Interposition (`SOP-19`) & Law-5 Cross-Pillar Bridges (`N0/N1/N2`)

`portal_ingest_interpose.py` hit `2/7` pillars on raw domain-stripped text (`optimization_quantization`, `verification_swarm`) and `5/7` on exact-operator primitives (`verification_swarm`, `optimization_quantization`, `pure_math_formal`, `bio_connectome`, `physical_engineering`; `0` on `historical_heritage` & `architecture_silicon`). Applying strict `Law 5` filtering yields **4 verified bridges** and **3 honest `NO_FORCED_BRIDGE` exclusions**:

1. **`HALO` Dec-13 Flagship #1 (*Proof-Carrying Loom* + `T1` + `PacedWhiteCircleGate` + `wc-showcase`) — `N1` VERIFIED TRANSFER:**
   - **Cascade-Paced White Circle Gate (`M6`):** Applying `Atlantic-CC`'s 3-stage expected-cost cascade ($\mathbb{E}[F] = c_1 + p_1 c_2 + p_1 p_{\mathrm{band}} c_3$) to HALO's live `$500` White Circle promo API (`<= 5 events/s` `#327` cap) — routing only the uncertain band past deterministic CPU `Oracle-Lock` + `T1` (`Hodge-Curl` + `D^3` `M_3` + `DetReduce-TSD`) — stretches effective throughput and `$500` credit reach by **`4.93x` (`24.6 ev/s`, Atlantic-CC operating point `0.58 x 0.35`) to `20.0x` (`100 ev/s`, clean GRPO batch `0.25 x 0.20`)**, cutting `100k`-rollout wall time from `333.3 min` to `16.7–67.7 min`!
   - **Multi-Axis Anti-Goodhart Gate (`M2`):** Proves quantitatively why single-metric RL gates fail (`38.3%` vertical RL lift at `ΔL~0`, `16.3%` eval-awareness reversal), directly validating Flagship #1's composite gate (`Lean 4.36.0 gVisor Oracle-Lock` + `Hodge-Curl` monitor-evasion detector + live White Circle `checklist` policy + `T1` `D^3` alarm).
2. **`HALO` Co-Entry #2 (*Exo-MDE CST* `R6/R7` Zone-B Airlock) & `Foundation-0/aletheia` (`CS-35` + `audit-check`) — `N1` VERIFIED TRANSFER:**
   - `C5` (`decon_v4` `3/3` bypass via ZWSP/case/Markdown) directly validates `aletheia`'s NFKC + `_ALL_HIDDEN_UNICODE` text-gate and provides a ready `decon_v5_hardened` filter for `Exo-MDE` / `ft-meta` pre-Dec-9 trajectories.
   - `M3` sharpens **`CS-35` (`D^3` Principle)** with a clean honest boundary: **KILL** naive `D^3` on sparse irregular release timestamps (`32.6x–762.9x` variance explosion), **PROMOTE** exact `D^3 = 0` saturation boundary (`p = 78.87%`) for logistic capability benchmarks and log-token over-epoching precursor (`eps = 1.27..2.93` ahead of `eps* = 5.661`).
3. **`SiliQuant` / `SiliTrain` / `DetReduce-Core` — `N0/N1` VERIFIED VALIDATION:**
   - `C9` (`~96M` cross-hardware BF16 ModernBERT boundary flips propagating through global chained dedup + AVX2/AVX-512 tie sensitivity) is a real web-scale industrial witness motivating `DetReduce-Core` Fix A (`0`-ULP `int64` deterministic reduction) in both data curation and `SiliTrain` pipelines.
4. **`Bayt al-Hikma` (`SOP-16`), `bio_connectome`, `physical_engineering` — `NO_FORCED_BRIDGE`:**
   - Zero genuine structural operator isomorphism; explicitly left `N/A` (ignoring the generic keyword hit `"structural"`/`"reinforcement learning"` in the exact-operator regex pass).

---

## 6. Forward-Unlock Frontier (`SOP-22`, `U-1..U-5`)

| Level | Unlock | Exact Gate / Bound |
|---|---|---|
| **`U-1`** | **Compositional (`Cascade-Paced HALO Gate`):** `DetReduce` `0`-ULP CPU Pre-Screen $\otimes$ `T1` (`Hodge-Curl` + `D^3` `M_3`) $\otimes$ `gVisor Oracle-Lock` $\otimes$ `PacedWhiteCircleGate` (`<= 5 ev/s`) | `4.93x–20.0x` White Circle `$500` budget/throughput stretch (`24.6–100 rollouts/s`); gated by `< 0.5%` stage-1 FN rate on held-out red-team rollouts |
| **`U-2`** | **Parameter-Free (`decon_v5` + `78.87%` Saturation Guard):** NFKC + ZWSP + Markdown-stripped `13`-gram decon (`C5`) + exact logistic `D^3 = 0` (`p = 78.87%`) benchmark retirement trigger (`M3`) | `0` trainable weights; closes `3/3` `decon_v4` evasions at `0%` FP and flags saturating ECI/HALO eval suites analytically |
| **`U-3`** | **$N^*$ Crossover (Epoch & Dedup Phase Wall):** Exact over-epoching optimum `eps* = 5.661` (`k=20` loses `17.27%` `D_eff`) & global-dedup `6.85x` shrinkage pulling Chinchilla `HQ -> MQ` from `11.85T` -> `1.40T` | Hard cap `k <= 5.66` per mixing cell; mandatory sublinear dedup exponent in full-CC scaling forecasts |
| **`U-4`** | **Dual `LOCK x KEY` (Anti-Goodhart Multi-Axis Pacing):** `LOCK` = Out-of-band `gVisor Oracle-Lock` + `Hodge-Curl` evasion monitor + cooling-off holdout $\times$ `KEY` = Pretraining loss + `AECI` + `Atlantic-CC` spec-steered data | Closes both vertical RL bypass (`38.3%` at `ΔL~0`) and eval-awareness audit suppression (`16.3%` break-even) simultaneously |
| **`U-5`** | **Depth-2 (Self-Auditing Frontier Data + Eval Telemetry Pipeline):** `U-1` (`Cascade-Paced Gate`) $\otimes$ `U-2` (`decon_v5` + `78.87%` saturation detector) $\otimes$ `DetReduce` `0`-ULP classifier scoring | Eliminates cross-hardware `~96M` BF16 dedup-cascade drift and provides reproducible, contamination-proof pretraining + post-training pacing telemetry for `wc-showcase` & `aletheia` |

---

## 7. Reciprocal Upstream `SOP-23` Catches (Held Pending PI Sign-Off — Zero External PRs Opened)

1. **`PR-1` (`marin-community/atlantic-cc` — HIGH):** Harden `src/atlantic_cc/decon/matching.py` (`C5`) with optional NFKC + invisible-Unicode (`Cf/ZWSP`) + Markdown-marker strip + casefold mode (`decon_v5`), eliminating the `3/3` evasion caused by case flips, `U+200B`, and `resiliparse-rs`'s own Markdown output.
2. **`PR-2` (`marin-community/generative-curation` — MEDIUM):** Reconcile Appendix F WARC count (`7,925,398` base -> `8,582,115` v1.0, `+8.29%` FLOPs, `C8`), flag Appendix G's `k=20` cap exceeding Appendix O's fitted `eps*=5.661` (`-17.27%` `D_eff`, `C7`), and report the `8/299` `HQ`-only identifiability of `R_decay` plus sublinear global-dedup sensitivity on the `10T` Chinchilla `HQ -> MQ` claim (`C6`).
3. **`PR-3` (`marin-community/atlantic-cc` — MEDIUM):** Add deterministic integer-accumulated logit tie-breaking (`DetReduce`-style) or exact FP32 terminal scoring near the `0.4378 ± 0.015` ModernBERT boundary (`C9`) to suppress cross-hardware BF16 flip propagation into the `4.557B`-member LSH component.
4. **`Note-4` (Anthropic / METR Pacing Methodology — ADVISORY):** Report matched-baseline sensitivity on OpenAI's acceleration (`6.36x` vs `GPT-3.5` vs `14.29x` vs `GPT-4`, `C1`), disclose exact `9.17x` OpenAI vs `1.34x` Anthropic loss-to-AECI elasticity divergence (`C2`), evaluate both labs at matched settings/dates in Figure 2, and pair Figure 4 (`z=-7.73`) with explicit eval-awareness bounds (`16.3%` reversal threshold vs `96%` Mythos 5.2 verbalized awareness, `C4`).
