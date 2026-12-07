# Portal 354 Excavation Report — `Einsia/InsightPro` (`arXiv:2611.40962v1`)

- **Date (UTC):** `2026-12-02`
- **Novelty & Scope Accounting:** `Law-4: N0` | Oracle: `anchor` + `exact` (live API / code-line verification; zero bulk dataset download; zero model weight loading)
- **Interposition Artifact:** `scratch/INTERPOSE_PORTAL354.json`
- **Staged Upstream Draft (NOT posted):** `scratch/plans/UPSTREAM_DRAFTS/EINSIA_INSIGHTPRO_UPSTREAM_CANDIDATES.md`

---

## 1. Public Verification & Artifact Inventory (`SOP-9`, `SOP-18`)

| Surface | Identifier / URL | Public / Access | Commit / Version | License | Scale / Stats |
|---|---|---|---|---|---|
| **Paper** | `https://arxiv.org/html/2611.40962v1` (2026-11-30) | Public (`HTTP 200`, `466,735 B`) | `arXiv:2611.40962v1 [cs.AI]` | `CC BY 4.0` (paper HTML) | 18 authors (Navers Lab, Einsia.AI, Tsinghua Univ.) |
| **GitHub Repo** | `https://github.com/Einsia/InsightPro` | `private: false`, `visibility: public` | `main` @ `4dd79077d5bd` (only 1 branch; 0 PRs; 5 open issues) | **`null` (missing root `LICENSE`)**; third-party baselines have own licenses | 47 stars, 1 fork, Python, 1,669 tree entries |
| **HF Dataset** | `https://huggingface.co/datasets/Einsia/InsightPro` | `private: false`, `gated: false` | `66e1382506c4` (`insightpro-20261112-en`; Chinese orig @ tag `insightpro-20261112-zh`) | **Unspecified** (README: *"not yet been specified"*) | 221 downloads, 34 likes, 20 files (~4.27 GB total across Parquet + SQLite; zero downloaded locally) |
| **Live Public API** | `https://insightpro-api.einsia.ai` | Public read-only (`HTTP 200`, no auth key) | Snapshot matches `insightpro-20261112-en` | Unspecified | `856` domains, `105,159` entries, `256,227` papers, `256,129` cards |
| **Project / Demo** | `https://lab.einsia.ai/insightpro/` · `https://insightpro-demo.einsia.ai/` | Public (`HTTP 200`) | Live | — | Showcases Model Efficiency Idea Cards |

### HF Dataset Table Breakdown (`datasets-server` + `statistics.json`, Verified Small-File SHA-256 9/9 Match)

| Config / Table | Rows | Parquet Bytes | Columns / Structure |
|---|---:|---:|---|
| `domains` | `856` | `889,457` | `id`, `name`, `paper_count`, `domain_json` |
| `insights` | `53,301` (`13,924` domain + `39,377` case) | `94,553,974` | `id`, `domain_id`, `kind`, `tier`, `statement`, `supporting_paper_ids`, `entry_json` |
| `problems` | `51,858` (`14,264` domain + `37,594` case) | `72,238,687` | `id`, `domain_id`, `kind`, `tier`, `statement`, `supporting_paper_ids`, `entry_json` |
| `papers` | `256,227` (`256,129` cards + `98` metadata-only) | `754,744,968` | `paper_id`, `title`, `year`, `venue`, `arxiv`, `abstract`, `source_card_available`, `domain_ids`, `metadata_json`, `card_json` |
| `domain_papers` | `256,361` | `1,103,057` | `domain_id`, `paper_id` |

- **Source-Card Basis (`statistics.json`):** `abstract = 116,660` (`45.55%`), `unspecified = 110,330` (`43.08%`), **`fulltext = 29,139` (`11.38%`)**.
- **Release History (`CHANGELOG.md`):** Formerly `LitGraph` (renamed `InsightPro` on 2026-11-30). Original structured entries were authored in Chinese (`insightpro-20261112-zh`) and machine-translated to English via `GPT-6 Astra` on 2026-12-01 (`insightpro-20261112-en`).
- **Open GitHub Issues (#1–#5, all opened 2026-12-01/02 by `rpinho`):**
  - `#1`: 304 malformed `arxiv` values in `papers.parquet` (300 are IEEE/CVF DOI page suffixes like `2021.00454`).
  - `#2`: Paper rows pairing one paper's title/venue with another paper's arXiv ID and abstract (`3` found in `300`-item sample).
  - `#3`: Truncated titles in `papers.parquet` (`4/300` sample; one is just `"Gaussian"`).
  - `#4`: Problems describing gaps already solved by their linked papers (`19/200` sampled problems confirmed by 2 reviewers — ~9.5% stale-problem rate!).
  - `#5`: Spaces inserted inside words in `papers.parquet` titles (`B it N et`, `E nglish`, `C antonese`, `C hina`).

---

## 2. Author-Graph Portfolio & Outbound Link DAG (`SOP-10`, `SOP-18`)

### `Einsia` Public Portfolios (`isPrivate == false` Verified)

- **GitHub (`Einsia`, 17 public repos):** `OpenChronicle` (2,787 stars, MIT), `Browser-BC` (563 stars, no license), `agent-git` (414 stars, Rust, MIT — *"version control for agent sessions"*), `Frontier-Engineering` (120 stars, no license), `RoboUniverse-10K` (109 stars, Apache-2.0), `EmbodiedEvo` (102 stars, no license), `SWE-Refactor-Bench` (61 stars, Apache-2.0), `InsightPro` (47 stars, no license), `Frontier3D` (46 stars, Apache-2.0), `AI4AI-Bench` (45 stars, Apache-2.0), `WorkflowArena` (18 stars, no license), `phys-last-exam` (8 stars, no license), `PPTBench` (7 stars, MIT), `Visual-Cipher-Bench` (4 stars, Apache-2.0), `ProgramBench-Pro` (0 stars, Apache-2.0), `Einsia-lab` (0 stars), `Einsia-Overleaf-Agent` (0 stars).
- **Hugging Face (`Einsia`, 3 datasets / 1 model / 0 spaces):**
  - Datasets: `Einsia/InsightPro`, `Einsia/RoboUniverse-10K` (`12,060` dl, `arXiv:2611.31002`), `Einsia/Frontier3DBench` (`1,687` dl, `arXiv:2611.09017`).
  - Model: `Einsia/RoboUniverse-35B-A3B` (`244` dl, Apache-2.0, finetune of `Qwen/Qwen3.6-35B-A3B`).

### Outbound Link DAG (Depth 1 → Depth 2)

```text
Portal 354 Root:
├── arXiv:2611.40962v1
│   ├── D1: https://github.com/Einsia/InsightPro
│   │   ├── D2: DAMO-NLP-SG/CoI-Agent @ ac94317 (Apache-2.0)
│   │   ├── D2: jiarui-liu/IdeaScientist @ 82a98a0 (CC-BY-NC-4.0) -> HF: Jerry999/SvalbardIdeaVault
│   │   ├── D2: aiming-lab/AutoResearchClaw @ be4ba47
│   │   ├── D2: OpenLAIR/dr-claw @ 37493cd
│   │   ├── D2: ResearAI/DeepScientist @ b366244
│   │   ├── D2: JinheonBaek/ResearchAgent @ babb49b
│   │   ├── D2: lamm-mit/SciAgentsDiscovery @ c5c3045
│   │   ├── D2: zhu-minjun/Researcher @ 8c1b253 (CycleResearcher)
│   │   └── D2: SakanaAI/AI-Scientist-v3 @ c95861e
│   ├── D1: https://huggingface.co/datasets/Einsia/InsightPro (tag insightpro-20261112-zh)
│   ├── D1: https://insightpro-api.einsia.ai (/api/v1/stats, /llms.txt, /openapi.json)
│   ├── D1: https://insightpro-demo.einsia.ai
│   └── D1: https://lab.einsia.ai/insightpro/
│       └── D2: https://lab.einsia.ai/research/ -> 11 sibling Einsia arXiv papers (2604.12290 .. 2611.40962) & 12 GitHub repos
```

---

## 3. Paper Analysis (`arXiv:2611.40962v1`)

- **Title:** *InsightPro: Condensed Domain Knowledge as a First Step toward Autonomous Research*
- **Authors:** Hanzuo Liu*, Kaicheng Yang*, Junfeng Tian*, Defeng Zhou*, Zhihan Shan, Xianglong Yan, Yibai Chen, Xin Yan, Wenyi Li, Chunyu Liu, Yizhe Chi, Yong Yan, Youjie Zheng, Zheng Jiang, Calvin Xiao, Kaisen Yang†, Huan-ang Gao‡ (Navers Lab, Einsia.AI, Tsinghua University).
- **Core Method & Architecture:**
  1. **Attributed Literature Graph ($\mathcal{G}_L = (V_L, E_L, \tau_V, \tau_E, \phi_V, \phi_E)$, $V_L = \mathcal{D} \cup \mathcal{P} \cup \mathcal{I} \cup \mathcal{Q}$):** Organizes 256,227 AI papers (2016–2026, 38 venues) into 856 domains via `Qwen3-Embedding-0.6B` neighborhood graphs + LLM consolidation. Extracts structured paper cards (`thesis`, `claim_type`, `problem`, `insight`, `observations`, `assumptions`, `evaluation`, `boundaries`, `evidence`, `technique`, `relations`), then merges chronologically within each domain into deduplicated **Insight Families** ($\mathcal{I}$, 53,301) and **Problem Families** ($\mathcal{Q}$, 51,858), split into `domain` vs. `case` support tiers, partitioning apparent conflicts by applicability conditions. Compresses ~4.2B estimated full-text tokens (16.3k mean tokens/PDF across 180 sampled PDFs) into ~51.3k median tokens per domain export (range 4.8k–246.5k). Served via read-only SQLite FTS5 lexical BM25 HTTP API (no vector search).
  2. **Problem–Insight–Mechanism Ideation Workflows (`Single` & `Multi`) + `Idea Card → Research Blueprint`:**
     - Agents read condensed domain entries, verify whether recorded problems were solved later, pick a core problem, combine/transfer insights via 6 exploration perspectives, run ≥3 distinct prior-art overlap queries, and emit **Idea Cards** (problem, mechanism, ≥3 prior works, contribution check, validation sketch, failure conditions).
     - `Single`: 5 isolated sessions/domain, keeping top-1 card each. `Multi`: 6 authors × 5 cards = 30 candidates → 1 discussion/response/revision round → independent selector picks 5 (or 10 in Reconstruction).
     - **Research Blueprint** elaborates a selected Card while holding the core problem/claim/mechanism fixed and explicitly labeling added design choices and unverified assumptions.
- **Evaluation Protocol & Key Quantitative Claims (2 Independent Judges: `GPT-6 Astra / xhigh` and `Claude Opus 5.5 / xhigh`):**
  1. **Generation (38 domains, 5 models, vs. 9 adapted baselines):** Dimensions: `Contribution (1–5)`, `Importance (1–5)`, `Soundness (1–5)`, `Novelty (0–5)`, plus external IdeaScientist `Lit. Novelty (0–100)` and `Quality (0–100)`.
     - Under `GPT-6 Astra` generator (Astra / Opus judges): `Multi` = `C 3.41/3.02`, `I 4.18/3.26`, `S 3.93/3.65`, `N 4.00/3.55`, `Lit.N 59.89/57.37`, `Q 82.10/76.70`; `Single` = `3.35/3.02`, `4.12/3.24`, `3.58/3.47`, `3.92/3.48`, `57.74/55.26`, `81.40/75.00`; strongest baselines `ResearchAgent` (`3.02/2.83`, `3.61/2.97`, `4.01/3.48`, `3.76/3.17`, `58.50/55.30`, `81.20/76.30`) and `CoI` (`3.06/2.83`, `3.46/3.11`, `3.82/3.48`, `3.84/3.11`, `52.80/50.40`, `80.00/70.40`).
     - Averaged across 5 generators & 2 judges: `Multi` leads strongest baseline by `+10.7%` in Importance (`3.42 vs. 3.09`) and `+9.0%` in Novelty (`3.38 vs. 3.10`), and `+2.3%..+4.9%` in IS Literature Novelty.
     - Generator ordering: `GPT-6 Astra >> GLM-5.3-Flash ≈ DeepSeek-V4.1-Flash-1017 >= Qwen3.8-Flash-Next >> Qwen3.8-27B` (`3.28 -> 2.63` mean Generation score).
  2. **Historical Reconstruction (69 target papers, 58 tasks, 37 domains, Opus 4.6/4.8 generators, date-cutoff offline inputs, best-of-10 on 0–3 grade):**
     - `Single`: Grade `0.94 / 0.73`, Dir hit `75% / 66%`, Mech hit `19% / 7%`.
     - `Multi`: Grade `0.93 / 0.75`, Dir hit `79% / 68%`, Mech hit `21% / 11%`.
     - Best baselines: `SciAgents` (`0.77 / 0.49`, Dir `70% / 45%`, Mech `10% / 5%`), `AutoResearchClaw` (`0.73 / 0.51`, Mech `10% / 3%`), `DeepScientist` (`0.64 / 0.47`, Mech `11% / 6%`), `Raw-paper RAG` (`0.62 / 0.44`, Mech `11% / 8%`).
  3. **Paired Card → Blueprint Ablation (Table 3, Astra generator):** Elaborating the *same fixed core idea* raises `Multi` Soundness (`3.93/3.65 -> 4.28/3.88`, avg `3.79 -> 4.08`), Lit. Novelty (`59.89/57.37 -> 63.11/59.47`), and Quality (`82.10/76.70 -> 85.23/79.26`, paper text cites `79.4 -> 82.2` avg), while Contribution drops slightly (`3.41 -> 3.27` Astra) and Importance drops (`4.18/3.26 -> 3.95/3.09`).
  4. **Raw-Paper RAG Ablation (Table 4, 4 models avg):** `Multi` beats `Raw-paper RAG` across all 6 metrics (`Lit.N 50.27/52.69` vs `43.23/43.55`; `I 3.74/3.01` vs `2.96/2.59`).
  5. **Human Expert Agreement (§4.4, 3 experts × 72 blinded ideas across 12 held-out domains):** Inter-human Pearson `r = 0.57`; `GPT-6 Astra` judge vs. human `r = 0.59` (vs. `0.43` for `Qwen3.8-27B`); Soundness has lowest agreement for both humans and LLM judges.
- **Methodological Limitations (Self-Disclosed + Audited):**
  - Zero ideas are implemented or empirically tested; evaluation is 100% LLM-rubric / historical-recovery (and generators may have seen Reconstruction targets in pretraining).
  - Prompt development included 3 domains (`efficiency`, `latent-reasoning`, `distillation`) retained in the 38 evaluation domains.
  - Native failures are excluded from Table 1 averages (up to `155/190` for `CycleResearcher` and `106/190` for `IdeaScientist` under `GLM-5.3-Flash`); `Multi` enjoys a 30-draft budget vs. 5–10 baseline slots; human-eval texts were not normalized to a common format.

---

## 4. Turn-0 Domain-Stripped Interposition (`SOP-19` & `SOP-16`)

Running `portal_ingest_interpose.py` on domain-stripped primitives (`scratch/INTERPOSE_PORTAL354.json`) hit **1 / 7 pillars** (`verification_swarm`, `score=1`, `multi_agent_collective_ladder`, matching `Foundation-0/aletheia`, `track-s168-aletheia-velocity-engine`, `track-s201-research-dag`, `track-s160-wave21-exact-operators`).

| Pillar | `SOP-19` | Exact-Operator Synergy or Law-5 Obstruction |
|---|---|---|
| **1. Verification & Swarm (`Aletheia`, `M1`–`M6`, `SOP-12`)** | **HIT (`1`)** | **3 clean-room exact-operator synergies** (below) + 3 Law-5 obstructions (LLM-judge only, 11.4% fulltext ceiling, missing reuse license). |
| **2. Optimization & Quant (`SiliQuant`/`Weft`)** | `0` (`N0`) | **Obstruction:** §4.6 model-efficiency cases (FP4 replay, rollback-aware MoE residency) are unexecuted ideation prose on the demo site, not algorithms or benchmarks. |
| **3. Architecture & Silicon (`HoloSphere`/`SiliKernels`)** | `0` (`N0`) | **Obstruction:** No kernel, hardware, or circuit primitives. |
| **4. Pure Math & Formal (`math0`/`quotient-lp`)** | `0` (`N0`) | **Obstruction:** Attributed graph $\mathcal{G}_L$ is a database schema, not a theorem or solver. |
| **5. Bio & Connectome (`S102` Fly Brain)** | `0` (`N0`) | **Obstruction:** No biological or connectome operator. |
| **6. Physical / EDA (`OptiFab`)** | `0` (`N0`) | **Obstruction:** No physical/PDK operator. |
| **7. Historical Heritage (`Bayt al-Ḥikma`, `SOP-16`)** | `0` (`N0`) | **Law-5 `OWN_TERMS_FIRST` Rejection:** Reject any vocabulary analogy between InsightPro's bipartite `p -> source_for -> u` provenance links and classical *isnād* transmission chains or *ṭabaqāt*/*fihrist* catalogs; InsightPro explicitly lacks a resolved directed citation/transmission DAG (App. C.1.1 L1717–1718). Honest `SOP-16 = N0`. |

### Top Clean-Room Exact-Operator Synergies with Aletheia (ZERO Code/Data Copying — License-Respecting)

1. **`M3` (`aletheia-operator-fingerprint`) × Object-Based Family Merging & Applicability-Condition Conflict Partitioning:**
   - InsightPro explicitly exposes its own bottleneck: retrieval is **lexical BM25 only** (`api/library_api.py:249-250`) and `q <- p -> i` is provenance-only (App. C.1.1), so cross-domain transfer relies on ad-hoc LLM prompting.
   - **Clean-room fold into `Track S201` (`epistemic_rag.sqlite`) + `M3`:** Organize Aletheia's verified findings/obstructions into InsightPro's typed 4-partition schema ($\mathcal{D}, \mathcal{P}, \mathcal{I}, \mathcal{Q}$) with explicit **conflict-by-applicability-condition partitioning**, replacing lexical BM25 with `M3`'s domain-stripped contrastive operator embeddings to retrieve genuine structural isomorphisms while rejecting lexical smuggles.
   - **Read-Only Live Prior-Art Scout (`Law 4`):** Query public `https://insightpro-api.einsia.ai/api/v1/search` as an auxiliary non-authoritative prior-art scout (never authoritative due to 11.4% fulltext / 9.5% stale-problem rate / malformed arXiv IDs; always verify primary PDFs).
2. **`M4` (`aletheia-steelman-lens`) & `SOP-12` × Fixed-Core `Card → Blueprint` Invariant & Empirical Soundness-Inflation Witness:**
   - InsightPro's Table 3 empirically proves that elaborating a fixed Idea Card into a detailed Blueprint inflates LLM-judge **Soundness** (`3.79 -> 4.08`) and **Quality** (`79.4 -> 82.2`) while Contribution/Importance stay flat or decline—directly validating Aletheia's `M4` `SCOPE_INFLATION` head and Law-3 insistence on **executable zero-shared-code oracles** over LLM-as-a-judge.
   - **Clean-room fold into `SOP-12`:** Require every preregistration amendment to separate `(core_mechanism, applicability_conditions, failure_conditions, added_design_choices, unverified_assumptions)` and enforce the invariant that modifying the core mechanism invalidates the amendment and triggers re-preregistration.
3. **`aletheia` Evaluation & Sandboxing (`audit-check` / `gate-v2` / `ext_worker_run.py`):**
   - Clean-room adoption of: (a) **grounded verbatim quote + 5-field structural-transfer gate** (from `ideascientist/rescore.py:124-131` design pattern: quote must occur verbatim in normalized mechanism + all 5 structural transfer slots non-empty) into `aletheia gate-v2`; (b) **`mean_with_weakest_plus_one_cap`** facet-capping rule (`core.py:171`) for non-binary diagnostic rubrics; and (c) **credential-free `bwrap` + host Unix-socket egress gate** (`isolate.py`/`api_gate.py` architectural pattern) for untrusted agent execution.

---

## 5. Adversarial Code & Benchmark Audit Summary (`SOP-23` — Staged Only)

Full details & concrete patches are staged (NOT posted) in `scratch/plans/UPSTREAM_DRAFTS/EINSIA_INSIGHTPRO_UPSTREAM_CANDIDATES.md`:

1. **[HIGH, Live-Verified]** `api/library_api_index.py:23-25` (HF): `arxiv_id()` regex `\d{4}\.\d{4,5}` lacks `YYMM` calendar validation and DOI boundaries; live public API serves `HTTP 200` for impossible arXiv IDs `2021.00454` and `2020.00645` (code-level root cause of Issue #1's live propagation).
2. **[HIGH]** `benchmarks/shared/paper_report.py:29-59, 108-136` + `benchmarks/evaluate.py:82-92, 151-155`: `generation()` and `is_benchmark()` pool items globally instead of equal-weighting domain means (contradicting Paper §3.1/§3.3 when native failures vary across domains); `is_benchmark()` omits the `0–100` rescaling reported in Table 1 / App. C.5; `REPORT.md` prints `full_mean` rather than Table 1's `successful_mean`.
3. **[MEDIUM]** `scripts/check_release.py:28-47`, `tools/web_search.py:89`, `system/runtime/multi.py:144,146`: 12 integrity/SHA-256/session-binding guards use bare `assert` and silently disappear under `python3 -O` / `PYTHONOPTIMIZE=1`.
4. **[MEDIUM]** `tools/web_search.py:45-58`: Standalone fetch tool allows `https://127.0.0.1` / `localhost` / private IPs and follows unvalidated HTTP redirects via `urlopen()` (SSRF to loopback/metadata endpoints).
5. **[LOW]** GitHub `Einsia/InsightPro` lacks a root `LICENSE` (`license: null`) for Einsia's original code, and Paper Tables 4 & 8 omit `DeepSeek-V4.1-Flash-1017` despite its presence in Table 1.
