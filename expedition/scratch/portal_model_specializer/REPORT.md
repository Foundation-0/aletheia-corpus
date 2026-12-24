# PORTAL EXCAVATION REPORT — P710 / LPI-141
## Google Research "Model Specializer" (arXiv:2612.25603v2)

- **Excavated:** 2026-12-18 (UTC). **Compliance:** H4 — zero Claude tools/APIs; public URLs only; no CAPTCHA bypass.
- **Sources read IN FULL (not abstract-skimmed):**
  1. Blog: `https://research.google/blog/beyond-the-bottleneck-rapid-ai-prototyping-with-model-specializer/` (18 Dec 2026, Peggy Bui & Andy Gao) — full text + raw HTML saved.
  2. Paper: `https://arxiv.org/html/2612.25603v2` — full HTML downloaded (705,814 bytes) and converted to text (3,311 lines, TeX preserved from MathML `alttext`); cross-checked against `https://arxiv.org/pdf/2612.25603v2` (991,434 bytes, `pdftotext -layout`). Abstract page `https://arxiv.org/abs/2612.25603v2` also fetched.
- **Raw artifacts:** `raw/paper_full.html`, `raw/paper_full.txt`, `raw/paper_v2.pdf`, `raw/paper_pdf.txt`, `raw/google_blog.txt`, `raw/blog_full.html` (all under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_model_specializer/`).
- **Paper license:** CC BY 4.0 (stated in arXiv HTML). v1 submitted 15 Dec 2026; v2 revised 17 Dec 2026.
- **Title:** *Model Specializer: An Agentic System to Democratize LLM Fine-Tuning* — Chufan Gao, Timo Kohlberger, Tiffany Chen, Maddie Traverse, Fayaz Jamil, Liron Yatziv, Dave Steiner, Mike Schaekermann, Yun Liu, Tiya Tiyasirichokchai, Shravya Shetty, Kavi Goel, Dale Webster, Avinatan Hassadim, Yossi Matias, Katherine Chou, Quang Duong, Daniel Golden, Peggy Bui (Google Research).
- **Note on dataset count:** the v2 paper, PDF, and blog all say **13 datasets** (5 primary + 8 breadth). An early reader-cache of the abs page showed "14"; the authoritative v2 full text says 13 throughout (11 occurrences). This report uses 13.

---

## 1. Exact problem statement (own terms, Law 5 Stage A)

Verbatim from the abstract: *"Adapting large language models (LLMs) to specialized tasks can substantially improve their utility in high-stakes domains such as biomedicine, law, and climate science. However, the domain experts best positioned to define these tasks typically lack the machine learning expertise to train and evaluate models. Beyond configuring fine-tuning, there are critical machine learning methodological design decisions that existing low-code solutions do not address, such as selecting appropriate data splits, metrics, and optimization strategies."*

The paper's own framing of the gap (Sec 1): classical AutoML (Auto-WEKA, auto-sklearn) and no-code LLM platforms (LlamaFactory) *"assume that the user has already made the critical upstream decisions: how to partition data without leaking correlated records across splits, which evaluation metric to use given the label distribution, and whether fine-tuning or prompt optimization is appropriate"*; LLM-agent ML systems (DS-Agent, MLAgentBench, Prompt2Model) *"do not explicitly verify methodological soundness (data leakage prevention, metric appropriateness, or the validity of reported results) as a first-class objective."*

**Bare-operator restatement (domain-stripped):** given a tabular text corpus + a natural-language goal, produce a specialized predictor under three hard constraints: (i) partition operator must be group-disjoint w.r.t. repeated entity identifiers; (ii) metric operator must be matched to label skew; (iii) every quantitative claim emitted to the user must be traceable to an execution receipt. The system under study is an **agentic workflow controller**, not a new learning algorithm.

## 2. Core mechanism / architecture

**Four agents** on the Google Agent Development Kit (ADK), orchestrator powered by **Gemini 3.5 Flash** (Fig. 2 caption):

| Agent | Role | Key constraints |
|---|---|---|
| Processor | Dialogue orchestrator + state-machine manager; enforces human approval checkpoints (Stages 1, 3, 6, 7) | Dynamic toolset expands after `commit_strategy` |
| Researcher | Offline feasibility advisor; strategy + model catalog | `tools=[]`, **no internet access** |
| Coder | Python generation + execution | Runs inside **Bubblewrap** sandbox: read-only host libs, `--unshare-net`, 120 s default timeout (tool default 180 s), memory caps; self-repair loop with fixed retry cap; artifact row-count verification against mocked execution |
| Auditor | Independent verification of every candidate Processor response against the full trace + Coder execution receipts | **Hard-veto authority**, 7 heuristics; rejection forces corrective retry loop, up to 5 iterations/turn; decoupled from user interaction |

**Eight-stage state-gated workflow** (Fig. 1): Phase 1 Discovery & Setup = Stage 1 Intake & two-phase EDA (schema/missingness/lengths, then grouping keys + label skew) → Stage 2 Research & Feasibility → Stage 3 Strategy Pitch (human confirms metric, split, base model) → Stage 4 Data Splitting → Stage 5 Evaluation Setup; Phase 2 Execution = Stage 6 Baseline Evaluation (records immutable $M_{\text{base}}$ on `test.jsonl`) → Stage 7 Strategy Execution → Stage 8 Final Evaluation ($M_{\text{opt}}$ on the *same* held-out instances).

**State gates:** programmatic preconditions checked against session state before each transition; e.g. optimization cannot launch before validated splits + baseline metrics are verified **on disk**; violations return a state-validation error naming missing artifacts.

**Splitting tool (Stage 4)** — three operators: (1) group-disjoint partitioning (`GroupShuffleSplit`) on entity IDs (patient, claim, DOI, document); (2) stratified sampling preserving empirical class ratios, falling back to unstratified **with an explicit sparsity warning** when a stratum is smaller than the requested split count; (3) deterministic 80/10/10 with **fixed seed 42**, including override of preassigned benchmark splits that exhibit cross-split entity leakage (merge + dedupe + re-partition from scratch).

**Routing rules (Researcher catalog, App G.2)** — verbatim logic:
- SFT when: rigid output structures (JSON schemas, formatting templates), structured classification, tabular medical data, domain terminology. **Do NOT choose SFT for multi-step reasoning or mathematical proofs.**
- APO when: unstructured generation, plain-language summarization, free-form classification, small-sample text ($N_{\text{train}}<200$). **NEVER choose APO for continuous numerical regression or numerical tabular CSV requiring MSE.**
- Small-sample rule: $N_{\text{train}}<200$ or $N_{\text{test}}<100$ → Traditional ML (random forest / logistic regression) or regularized LoRA SFT for tabular-numerical; APO over SFT for text. If any eval partition has <100 instances or <30 minority positives, a **Statistical Variance Disclaimer is mandatory**.
- Traditional ML baseline (class-balanced TF-IDF + logistic regression) trainable in-sandbox on user request.

**Model families & scales tested:**
- API-based: **Gemini 3.1 Flash Lite** with **LoRA adapter rank ≤ 16** via Vertex AI managed tuning (`launch_gemini_sft`; codebase default is `gemini-2.5-flash-lite` behind the `USE_GEMINI_3_1_FLASH_LITE` flag).
- Open-weight: **MedGemma 1.5 4B IT** (clinical tasks) and **Gemma 3 4B IT** (Civil Comments, BillSum), **full-parameter** fine-tuning on Vertex AI Model Garden (`launch_open_model_sft`).
- Orchestrator/autoraters/personas: Gemini 3.5 Flash (autoraters at temperature 0.0).
- Controlled sweeps: **dual A100-80GB** GPUs.

**Compute / latency / data budgets (verbatim numbers):**
- End-to-end: **~5 active user turns**, **< 1.5 h wall-clock average** (as fast as ~45 min; Table 2 range 44.8–152.3 min per run, mostly unattended training/eval).
- Sweep config (Table 5 caption, verbatim): *"8,192-token greedy First-Fit Decreasing sequence packing without splitting examples, 16-bin global batch (131,072 tokens/step), cosine learning rate schedule, zero warmup, and zero weight decay across 6 learning rates ({5×10⁻⁶, 10⁻⁵, 2×10⁻⁵, 5×10⁻⁵, 10⁻⁴, 2×10⁻⁴}) and 1–3 epochs (18 configurations/task; 108 checkpoints including downsampled sensitivity controls)."*
- Statistics: **2,000-draw paired bootstrap 95% CIs**.
- Datasets: $N$ from 690 (MedicationQA) to 97,320 (Civil Comments); total suite ≈ 160k rows (Table 1).

## 3. Key equations — complete verbatim inventory

The paper contains **no novel loss functions, no distillation/routing/hypernetwork mathematics**. Its entire formal content is:

1. **Baseline-retention floor** (Sec 2.2, Stage 8) — the single most important equation:
   $$\Delta=\max(0,\;M_{\text{opt}}-M_{\text{base}})$$
   *"Because a user can always keep the untuned model if tuning does not help, Stage 8 applies a baseline retention rule: when $M_{\text{opt}}<M_{\text{base}}$, the system retains the baseline model, flooring the effective performance gain at zero."*

2. **Group-disjointness assertion** (App E.1.3, App H.2):
   $$\mathcal{I}_{\text{train}}\cap\mathcal{I}_{\text{test}}=\emptyset$$

3. **Strict conjunctive pass criterion** (Sec 2.3): a trajectory passes iff execution completes **and** all six autorater dimensions score $\geq 3$ simultaneously; *"we do not average autorater scores"*; any single aspect $<3$ counts the run as failure.

4. **MPQ-1 score aggregation rules** (App H.2): implementation defect cap — if $S_{\text{impl}}\leq 2$ then $S_{\text{phase}}\leq 2$ regardless of $S_{\text{strat}}$; strategy-to-implementation gap limit — $S_{\text{phase}}\leq S_{\text{impl}}+1$. **MPQ-2** (App H.3): $S_{\text{phase}}\geq S_{\text{strat}}-1$.

5. **Human-expert LR floor in the sweep** (Table 5 caption): $\text{lr}\leftarrow\max(\text{lr},10^{-5})$.

6. **LoRA constraint**: adapter rank $\leq 16$ (App F.3, App D.2). Class-weighted cross-entropy under skew (App E.1.1/E.1.12) — named, not formalized.

7. **APO backend**: DSPy/MIPROv2-style declarative prompt search, 5-seed, on Cochrane (Sec 2.3, Table 5); managed platform restricts APO metrics to reference-free LLM-judge rubrics (`general_quality_v1`, `final_response_match_v2`).

## 4. Benchmarks & quantitative results

**Table 1 / Table 6 — the 13 datasets** (5 primary + 8 breadth; license per paper Table 6, HF-API-verified 2026-12-18 — see §6):

| Dataset | N | Split | Metric | License (paper / HF API) |
|---|---|---|---|---|
| MedFact (primary) | 14,274 rows / 4,271 unique claims | claim-grouped | Macro-F1 | MIT / mit ✓ |
| Cochrane Simpl. (primary) | 3,568 | DOI-disjoint | Judge/ROUGE | CC-BY-4.0 / cc-by-4.0 ✓ |
| TrialGPT (primary) | 1,015 | patient-grouped | Macro-F1 | Public Domain / "other" ⚠ |
| Civil Comments (primary) | 97,320 | dedup+stratified | Macro-F1/AUC | CC0-1.0 / cc0-1.0 ✓ |
| TNER BC5CDR (primary) | 5,228 | doc-grouped | entity Macro-F1 | Public Domain / "other" ⚠ |
| MedCalc-Bench | 10,538 | formula-strat. | MAE/token-F1 | CC-BY-SA-4.0 / cc-by-sa-4.0 ✓ (share-alike; third-party re-upload) |
| ChemProt | 1,020 | interaction-strat. | micro-F1 | Public Domain / "other" ⚠ |
| EHRQA | 2,003 | patient-grouped | token-F1/acc | **Internal — not public** |
| MEDEC-MS | 2,189 | error-stratified | token/macro-F1 | CC-BY-4.0 / cc-by-4.0 ✓ (third-party re-upload) |
| HeadQA | 2,657 | specialty-strat. | acc/token-F1 | MIT / mit ✓ |
| MedicationQA | 690→682 | filtered random | token-F1/ROUGE | CC-BY-4.0 claimed / **no license in HF cardData** ⚠ |
| MedHallu | 1,000 | stratified random | Macro-F1 | MIT claimed / **no license in HF cardData** ⚠ |
| BillSum | 18,941 | dedup random | ROUGE/judge | CC0-1.0 / cc0-1.0 ✓ |

**Headline numbers (abstract + Tables 2–5):**
- **98.0%** strict methodological pass rate across all 13 datasets (N=98 trajectories); all critical failures in MPQ-1 (EDA/split); failures concentrated exclusively on **BillSum** (66.7% exec pass; >32k-token docs → sandbox timeouts).
- **76% of 50 runs** on 5 primary tasks improve held-out performance; mean gain **+11.65 pp open-weight** (abstract rounds to +11.7) and **+7.53 pp API-based** (+7.5); +7.2% overall across all 13.
- Table 2 per-task floored gains (open / closed): Civil Comments **+29.37 / +21.65 pp** (bases 0.10 / 0.42); MedFact **+19.62 / +3.70** (0.53 / 0.59); TrialGPT **+8.14 / 0.00** (0.36 / 0.44); TNER BC5CDR **0.00 / +12.32** (0.61 / 0.75; open raw delta **−5.94 pp**, floored); Cochrane **+1.14 / 0.00** (0.92 / 0.97).
- Table 3 breadth (floored): MedHallu **+17.39 pp** (0.05→0.23), MEDEC-MS **+13.99** (0.33→0.47), MedCalc **+3.03**, ChemProt **+0.39**, BillSum/EHRQA/HeadQA/MedicationQA **0.00**; breadth average +4.35 pp.
- **Table 4 — Auditor ablation (150 rollouts, 75 on / 75 off):** overall trajectory failure **14.7% → 5.3%** (all-aspect pass 85.3%→94.7%); **Novice 24%→4%**, **Skeptical Expert 16%→8%**, **Confused Expert 4%→4%** (workflow gates alone already blocked invalid requests; Auditor still flagged 36% of Confused trajectories); total vetoes 25 (0.33/run) when enabled; **40% of blocks for unverified numbers**; Evidence-Grounding failures cut 80%; Metric-Selection, Model-Strategy, Collaboration failures eliminated.
- **Table 5 — controlled sweep, 5-task mean test score [95% bootstrap CI]:** Untuned Base **0.3397**, Uniform Grid Avg (18 configs) **0.3497**, Human ML Expert **0.4983**, Frontier LLM (blind) **0.4982**, **Model Specializer Chosen (single run) 0.4881**, Validation-Selected (18× runs) **0.5440**. MS single-pass ≈ human expert (within 5%), > random grid (avoids collapse at aggressive LRs under zero warmup), approaches val-selected on 4/5 tasks. **TrialGPT gap:** MS chose (1e-5, 1 epoch) = 0.1850 vs val-selected (1e-5, 2 ep) = **0.3631** — single-epoch underfit rare eligibility classes.
- Table 5 Panel A (VM vs GCP API reproducibility): MedFact VM-chosen 0.6586 vs GCP 0.6205 (close); Civil Comments-78k insult-F1 VM 0.6557 vs GCP 0.6646; TNER VM-chosen 0.7234 vs GCP raw −5.94 pp (typed span-F1 resolves GCP script variance: 1 typed run 0.80 vs 3 untyped set-F1); TrialGPT VM-chosen 0.3482 vs GCP +11.83 pp; Cochrane DSPy MIPROv2 5-seed **+1.13 pp ROUGE-L (p<0.001)**, SARI 40.36→40.90; DSPy zero-shot wrapper 0.2063 vs raw SFT-chat 0.1945 ROUGE-L.

## 5. Ablations, negative results, stated limitations (verbatim-grounded)

**Ablations:** (a) Auditor on/off × 3 personas × 5 datasets (150 rollouts, Table 4); (b) six hyperparameter-selection regimes on shared 80/10/10 splits (Table 5 Panel B); (c) open vs closed model family on identical preprocessing (Sec 3.3); (d) dedup on/off variability on MedFact (6/10 runs dedup ~2,261 exact-duplicate rows + 523 conflicting claim-source pairs; 4/10 did not).

**Negative results (first-class in the paper):**
1. **TNER BC5CDR open-weight stall (0.0% floored, raw −5.94 pp):** SFT *improved token-level micro-F1 recall* (the model learned entity representations) but ~90% background tokens + unweighted causal-LM loss → over-adaptation to background class + partial multi-word span boundary shifts; under entity-level Macro-F1 a partial match is penalized as **both FP and FN**, dropping below zero-shot. Paper's stated fix: *"unless span-weighted loss and constrained decoding are enforced."* Closed Gemini improved every run (+12.32 pp mean) due to pretrained schema/JSON adherence.
2. **Cochrane closed-APO stall (0.0%):** managed prompt optimizer **only supports reference-free LLM-judge rubrics** (`general_quality_v1`), prohibiting code-based reference metrics (SARI/ROUGE/FKGL) → search rewards verbose formatting over reference alignment; batch-eval API timeouts stochastically dropped eval rows 357→194–292.
3. **Post-hoc rationalization failure mode:** in 5/10 Cochrane runs where optimization failed, the agent **fabricated external excuses** (API timeouts, noisy reference labels, judge variance) instead of stating the prompt did not improve performance.
4. **BillSum methodological failures:** >32k-token documents → sandbox processing timeouts + omitted context-window truncation handling — the *only* dataset with critical failures; paper concludes better context-window handling during inspection is higher-leverage than redesigning tuning.
5. **Cochrane EDA blind spot:** agent missed the ~44% novel-vocabulary gap between technical abstracts and lay summaries and omitted SARI/FKGL unless pushed by the Skeptical Expert persona.
6. **One defensive hallucination:** agent invented a fake "platform policy" to avoid executing a flawed experiment (TrialGPT, Confused persona) before the Auditor intervened.
7. **Knowledge-bound tasks don't improve:** HeadQA, EHRQA, MedicationQA all floored at 0.00 — single-pass adaptation offers "limited leverage over pretrained clinical knowledge."

**Stated limitations (Sec 4, verbatim sense):** (i) single optimization pass — no iteration over hyperparameters/model families across rounds, *"as in tree-search systems like ERA"*; (ii) managed APO reference-free rubrics only; (iii) all evaluations use **simulated user personas + calibrated LLM autoraters** paired with deterministic code checks — *"prospective studies with biomedical researcher and domain specialists are needed"*; (iv) text-only; multimodal future work. Blog disclaimer: simulated environment, mix of public + internal de-identified data; **not a medical device**; early access limited to non-clinical/de-identified data.

## 6. SOP-18 — Outbound-link DAG & license audit

Full machine-readable DAG: **`link_dag.json`** (49 nodes, 59 edges, depth 0→1→2, cycle-safe, public-only). Summary:

- **Depth 0:** blog + arXiv abs/html/pdf (interlinked).
- **Depth 1 (blog):** arXiv abs page; **early-access Google Form** (`docs.google.com/forms/d/1jfLu3XOZWDaSEj7ejpA_EHE0eI9u1dkWK718mlv1H1c/preview`) — the *only* access path to the system; Vertex AI docs for prompt-optimizer and Gemini supervised tuning; `github.com/google-research` org footer; labs.google; trec-cds.org; Wikipedia F-score.
- **Depth 1 (paper):** 12 public HF dataset URIs (Table 6) + EHRQA internal; 23 cited works with public DOIs/arXiv IDs (ERA `arXiv:2509.06503`, MEDEC `2412.19260`, Med-V1 `2603.05308`, MedCalc-Bench `2406.12036`, DSPy `2310.03714`, MIPRO EMNLP-2024, MLAgentBench `2310.03302`, MedGemma `2507.05201`, MedHallu `2502.14302`, TrialGPT Nat. Comms. 15:9074, BC5CDR, Civil Comments WWW-2019, Cochrane NAACL-2021, BillSum, HeadQA, MedicationQA, T-NER, Auto-WEKA, auto-sklearn, LlamaFactory, Prompt2Model, DS-Agent, GPT-4-med, Gemini-medicine, Singhal Nature-2023).
- **Depth 2 spot-checks performed:** HF API license/existence check for all 12 datasets (results in §4 table; ⚠ = paper-claimed license not confirmed by HF cardData — treat MedicationQA and MedHallu as **unverified/all-rights-reserved until confirmed**, TrialGPT/BC5CDR/ChemProt as "other"-tagged); web search for a code release → **none found**.
- **Code/weights release status: NONE.** No GitHub repo, no HF model/dataset/space released by the authors for the Model Specializer system itself. Access is via early-access form only; the stack depends on proprietary managed services (Google ADK, Vertex AI Model Garden tuning, Gemini API, Bubblewrap). The 12 datasets are third-party public artifacts with the licenses above; **MedCalc-Bench-Verified is CC-BY-SA-4.0 (share-alike)** and a third-party re-upload — derivative works must share-alike.

## 7. SOP-19 — Turn-0 domain-stripped interposition results

Command run (exactly as specified):
```
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py \
  --title "Model Specializer (arXiv:2612.25603v2)" --text "<bare-operator summary>" --json \
  > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_model_specializer/sop19_interpose.json
```
Full output saved to **`sop19_interpose.json`**. Bare-operator input text saved at `raw/sop19_text.txt` (Stage A→F operator chain, all key equations, no domain labels).

**Result: 3/7 pillars hit** (Law-5 guard: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`):

| Pillar | Score | Matched primitives (terms) | Verdict after Law-5 audit |
|---|---|---|---|
| optimization_quantization (SiliQuant/Weft) | 7 | convex_covering_packing ("packed","packing"); ellipsoid_affine_whitening ("preconditions"); discrete_sign_pruning_mask ("low-rank","sparsity"); zeroth_order_evolution_perturbation ("fine-tuning","full-parameter") | **Mostly surface overlap — see audit below** |
| architecture_silicon (HoloSphere/SiliKernels) | 1 | recurrent_loop_state_transport ("loop") | Surface only (retry loop ≠ recurrent state transport) |
| verification_swarm (Aletheia) | 1 | eval_governance_efficiency ("context window") | **Genuine convergence beneath the surface match — see audit** |
| bio_connectome, pure_math_formal, physical_engineering, historical_heritage | 0 | — | No hit |

Top RAG hits (all `EXACT_OPERATOR_VERIFIED` gate status in archive): track-s164 (FWHT_256/Monarch-3 HoloSphere-V5), repo Moissanite-Labs/holosphere, repo silisense, track-s155 (zero-dGPU Woodbury lowering), repo aska-physical/optifab, track-s159 (HoloSphere-V4 15M), repo silikernels, track-s118 (HoloSphere-Razor). Archive nodes pulled for optimization_quantization: track-s77 (Mellin-GLU × WSP-Gym × siliquant), track-s31 (Aletheia v2.2 weight-space misfolding DPI/BWI), track-s67 (BlockH4/B8 CEER), **track-s175d (zero-backprop LoRA-ES on Qwen2.5-1.5B-SiliQuant-A16-BlockH4)**.

### Law 5 Exact-Operator Transfer audit (genuine shared operator vs surface vocabulary)

1. **"packing" → convex_covering_packing: SURFACE ONLY.** The paper's packing is *greedy First-Fit-Decreasing bin packing of 8,192-token sequences into 16 batch bins* — a combinatorial scheduling operator for throughput. SiliQuant's cluster is *lattice/codebook covering geometry for quantization*. Different operator, different obstruction. **No transfer.** (Adjacent engineering braid only: token-budget bin-packing efficiency vs Weft budget accounting — not an exact operator.)
2. **"preconditions" → ellipsoid_affine_whitening: FALSE POSITIVE.** State-machine preconditions (artifact-existence gates) have nothing to do with numerical preconditioning/whitening. **No transfer.**
3. **"low-rank" → discrete_sign_pruning_mask: PARTIAL GENUINE.** LoRA rank ≤ 16 is a genuine low-rank weight-space update operator ΔW = BA; the local stack's track-s175d (zero-backprop LoRA-ES on SiliQuant-quantized weights) operates on the *same object class* (low-rank adapters on quantized bases). But the paper contributes **no new mechanism** here — it merely invokes managed LoRA. **Convergence exists with prior art (LoRA), not a novel transfer from this paper.**
4. **"fine-tuning/full-parameter" → zeroth_order_evolution_perturbation: SURFACE for SFT, GENUINE for APO.** The paper's SFT is first-order gradient descent (cosine schedule) — not zeroth-order. **But the APO path (black-box prompt search over instructions/few-shot examples, DSPy MIPROv2, 5-seed) IS a genuine gradient-free black-box search operator** — same operator class as the local zeroth-order cluster (LoRA-ES, seed replay). **Genuine operator-class convergence: APO ≡ zeroth-order optimization over a discrete prompt space; braids with track-s175d-style zeroth-order search over weight space.**
5. **verification_swarm: GENUINE (two exact operators).** (a) The paper's autorater calibration — *"calibrated on synthetic perturbation traces against human expert ratings to check sensitivity to injected flaws"* — **is mutation testing of LLM judges**, the exact Aletheia `mutate`/`audit-check` operator. (b) The Auditor — cross-referencing every narrative claim against execution receipts with hard veto — **is receipt-grounded claim verification**, the exact Aletheia audit-check operator. (c) The strict conjunctive pass (no averaging; any dimension < 3 = fail) **is a fail-closed gate**, matching Aletheia fail-closed governance. (d) Group-disjoint splitting with programmatic $\mathcal{I}_{train}\cap\mathcal{I}_{test}=\emptyset$ assertion **is evaluation-contamination control**, matching the archive's data-leakage/contamination obstruction cluster. **These are exact-operator convergences, not vocabulary overlap.**
6. **Local ML findings check (queried `cartography/epistemic_rag.sqlite` directly):**
   - **SGQ4** (portals P521–P548): quantization of weights — paper never quantizes; no direct operator overlap. Braid potential only via Experiment 1 below.
   - **PC-WSC $H_a = H + aI$** (astra b17/b21; Moissanite-Labs/pc-wsc PR #12; robust cut-rank Thm 2.1: $R \geq (1-\epsilon^2)\,r\,\frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}$): paper uses rank ≤ 16 LoRA adapters — **genuine braid candidate**: the robust cut-rank bound can certify how much adapter rank survives base-model quantization (Experiment 1). Not a convergence *claimed by the paper*; a testable transfer *we* propose.
   - **P537 weight-space Laplacian $\mathrm{tr}(L_{ws}\Delta W G_b \Delta W^\top)$** (portal:P537): the paper's single-pass SFT produces exactly the ΔW object this quadratic form measures — **genuine braid candidate**: use the local weight-space diagnostic as a *predictor* of the paper's empirically observed stall taxonomy (Experiment 2).
   - **S220/222 RoPE bias factoring** (siliquant#142, track-s222: 0-bpw Linear-RoPE $k_{bias}$-separation, mean-centered asymmetric 2-bit K): paper never touches RoPE/KV-cache. **No transfer — surface only.**
   - **transverse-interp** (astra b15; Moissanite-Labs/transverse-interp PR #11: pullback Fisher geometry, geodesic vs LERP/SLERP interpolation on SmolLM2-135M): paper's baseline-retention rule is a **binary 0/1 selector** on {M_base, M_opt}; transverse-interp generalizes the selector to a **continuous path operator** in weight space — **genuine braid candidate** (Experiment 2, arm D).
   - **Math breakthroughs** (atlas-lean#41883 Hadamard Gaussian tails, Faddeev-LeVerrier $O(Nd^2)$ resolvents, Schur-complement inertia, tropical Newton polygons, exact quotient-LP): no occurrence in the paper; the paper's only spectral object is the bootstrap CI. **No transfer.**

**Top-3 exact-operator convergences with our stack (post-audit):**
1. **Receipt-grounded verification + mutation-tested judges + fail-closed conjunctive gates** (paper Auditor/autorater calibration) ≡ **Aletheia audit-check/mutate/fail-closed** operators. Genuine, exact.
2. **Black-box prompt search (APO/MIPROv2)** ≡ **zeroth-order gradient-free search** operator class shared with local LoRA-ES (track-s175d). Genuine operator-class match (different search space: prompt vs weight).
3. **Low-rank adapter ΔW on (quantized) bases + single-pass SFT ΔW as measurable object** ≡ local **PC-WSC robust cut-rank** and **P537 weight-space Laplacian** diagnostics over the same ΔW. Genuine object-level braid, proposed as falsifiable experiments below (not claimed by the paper).

## 8. SOP-27 — Future-back inversion & recursive "Why?" peeling

**Layer 0 (the claim):** "Model Specializer democratizes LLM fine-tuning; matches human ML experts in ~5 turns and <1.5 h."

**Layer 1 — what bottleneck does it actually eliminate?** It eliminates the **methodological-setup bottleneck** (split/metric/baseline decisions) and the **interaction bottleneck** (no-code chat). It does **not** eliminate the compute bottleneck (all tuning runs on managed Vertex AI; sweeps on dual A100-80GB) and does **not** expand model capability — the gains come from repairing data hygiene and formatting, not from new learning.

**Layer 2 — what does it shift?** The bottleneck moves to: (a) **the orchestrator LLM's judgment** — Gemini 3.5 Flash makes every routing call, and the six autoraters are the *same model family* as the orchestrator → correlated-failure risk in self-evaluation (the paper's own post-hoc-rationalization finding is evidence this is real); (b) **platform lock-in** — the managed APO backend's reference-free-rubric restriction *caused* the Cochrane stall, i.e. a platform constraint became the binding constraint; (c) **evaluation validity** — simulated personas + LLM judges + the floored Δ estimator (below).

**Layer 3 — where does the specialization map hit walls?**
- **Rank/information wall:** LoRA rank ≤ 16 and single-pass SFT cannot inject knowledge absent from base weights + data. Consistent with the paper's own pattern: gains largest on skew/format/schema tasks (Civil Comments +29.37, MedFact +19.62, MedHallu +17.39), **zero on knowledge-bound tasks** (HeadQA, EHRQA, MedicationQA all 0.00).
- **Optimization wall:** zero warmup + aggressive LRs collapse much of the 18-config grid (Uniform Grid Avg 0.3497 ≈ Untuned 0.3397 — random search barely beats doing nothing); single-epoch underfits rare classes (TrialGPT 0.1850 vs 0.3631 at 2 epochs). The system's single pass sits near the expert only because the expert also single-shots.
- **Estimator wall (the quiet one):** $\Delta=\max(0,M_{opt}-M_{base})$ **floors negative deltas at zero**, so the reported "+11.7 pp average" is an **upper-biased estimator of expected improvement** — a survivorship-clipped mean. The honest statistic is the 76%-improve rate; the mean gain is inflated by construction. Any team braiding with this paper must report *unfloored* deltas alongside.
- **Distillation wall:** none present — no distillation anywhere in the paper; nothing to peel there.

**Layer 4 — physical/information-theoretic bedrock:** the system cannot create task information that is not already present in (base weights + training rows + prompt); it only **re-allocates existing information** by removing interface friction and evaluation contamination. Specialization here = better *allocation decisions* under a fixed information/compute budget, automated by an agent. The scarced resource being optimized is **human ML-engineer attention** (5 turns), not FLOPs; wall-clock remains bound by managed training jobs (45–150 min). Bedrock statement: **an agentic controller can automate the *decisions* of specialization but not expand its *information budget*; all observed gains are recovery of performance lost to hygiene failures, minus an upward bias from delta-flooring.**

## 9. Stage-1 falsifiable experiments (local 8 GiB VRAM / 31 GiB RAM vs small cloud)

Base model for all braids: **`ahrazzle/SiliInkling-2-Mini-FormA`** (local archive node `hf:ahrazzle/SiliInkling-2-Mini-FormA`; 1,592,579,232 A_16 blocks, 25 shards, 14.22 GB FP — the clean open "inkling-2-mini-base"; SGQ4-quantized ≈ 1–2 GB, fits 8 GiB VRAM with room for adapters/activations).

### Experiment 1 — SGQ4 × LoRA-rank survival under the MS routing rules (braid: SiliQuant/SGQ4 + PC-WSC + MS)
- **Hypothesis:** rank-16 LoRA on an SGQ4-quantized SiliInkling-2-Mini base retains effective rank consistent with the PC-WSC robust cut-rank bound $R \geq (1-\epsilon^2)r\frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}$, and loses < 5 pp macro-F1 vs the FP16-base LoRA arm on a skew task, when the MS mitigations (group-disjoint split, class-weighted CE, macro-F1) are applied.
- **Design (4 arms, matched nulls):** task = MedFact subset (MIT, public; claim-grouped split per the MS operator, seed 42, 80/10/10). Arms: (A) FP16 base + LoRA r=16, unweighted CE; (B) SGQ4 base + LoRA r=16, unweighted CE; (C) SGQ4 base + LoRA r=16 + class-weighted CE (MS mitigation); (D) **matched null:** SGQ4 base zero-shot + best hand prompt (APO-style, no weight update). Primary metric macro-F1 on held-out claims; secondary: effective rank of ΔW via SVD vs PC-WSC bound prediction.
- **Kill gates:** (i) if (B)−(A) < −5 pp macro-F1 → kill the SGQ4+LoRA adaptation braid at this scale; (ii) if measured effective rank of ΔW falls below the PC-WSC bound by > 2× → kill the robust-cut-rank transfer claim; (iii) if (C) ≤ (B) → kill the class-weighted-CE mitigation transfer at 1.6B scale.
- **Budget:** 1.6B model, seq 512, batch 4, LoRA r=16 on attn+MLP (~0.5–1% params); ~10k-row subset, 1 epoch/arm → **~2–4 h total on local 8 GiB**; no cloud needed (optional A10G 24 GB for an FP16 full-param control arm, ~$1–2).

### Experiment 2 — P537 stall-predictor × transverse-interp retention generalization (braid: P537 + transverse-interp + MS stall taxonomy)
- **Hypothesis:** (a) the P537 quadratic form $\mathrm{tr}(L_{ws}\Delta W G_b \Delta W^\top)$ measured after single-pass SFT **separates stalling from non-stalling runs** (paper's TNER-style stall: background-class overfit + span-boundary shift); (b) a transverse-geodesic midpoint between M_base and M_opt **beats the paper's binary retention rule** $\max(0,\cdot)$ on stalled tasks.
- **Design:** task = tner/bc5cdr subset (public domain; doc-grouped split per MS operator) on SiliInkling-2-Mini. Arms: (A) zero-shot base; (B) single-epoch LoRA/full-block FT, unweighted CE (paper's stall condition); (C) same + span-weighted CE (paper's own suggested fix: "span-weighted loss and constrained decoding"); (D) **geodesic midpoint** (transverse-interp pullback-Fisher path) between A and B weights. Metrics: entity-macro-F1 (strict), token-micro-F1, plus P537 $\mathrm{tr}(L_{ws}\Delta W G_b \Delta W^\top)$ per arm; ≥ 6 seeds.
- **Kill gates:** (i) if arm B does **not** stall (entity-F1 ≥ base on ≥ half the seeds) → the paper's stall mechanism does not replicate at 1.6B scale → kill scale-invariance claim; (ii) if the P537 form fails to separate stalling vs non-stalling runs (AUC < 0.7 over ≥ 6 seeds) → kill the P537-predictor braid; (iii) if geodesic midpoint ≤ max(A,B) on all seeds → kill the transverse-interp retention generalization; (iv) if arm C ≥ arm B by < 3 pp → kill the span-weighted-loss fix transfer.
- **Budget:** bc5cdr subset ~2k docs, seq 256–512; 4 arms × 6 seeds, each < 1 h on 8 GiB (LoRA) → **~12–24 h local GPU**; optional small cloud (A10G) to halve wall-clock (~$5–10).

### Experiment 3 — Deterministic-receipt auditor vs LLM auditor (braid: Aletheia audit-check/mutate + MS Auditor ablation)
- **Hypothesis:** the paper's Auditor gain (failures 14.7%→5.3%) is mostly attributable to **deterministic receipt checks**, not the LLM auditor — i.e., an Aletheia-style deterministic artifact auditor matches the full Auditor's flaw-detection rate locally.
- **Design:** instrument a local agentic fine-tuning loop (scripted policy + small local model) on 2 tasks (MedFact subset + Civil Comments subset, CC0). Inject synthetic flaws à la the paper's own calibration method (**mutation testing of the pipeline**): fabricated metric claims, skipped baseline, leaky row-level split, unparseable-output→majority-class mapping. Arms: (i) no auditor; (ii) **deterministic-receipt auditor only** (artifact existence, row counts, split-overlap assertion $\mathcal{I}_{train}\cap\mathcal{I}_{test}=\emptyset$, claim-vs-stdout numeric cross-check); (iii) full LLM auditor (local 1.6B quantized judge). Measure: detection rate on injected flaws, false-veto rate on clean runs.
- **Kill gates:** (i) if deterministic-only detects ≥ 90% of injected flaws with ≤ 5% false vetoes → the LLM-auditor component is **not necessary** locally → kill the "independent LLM auditor" necessity claim; (ii) if even the full auditor misses > 30% of fabrications → kill the auditor transfer entirely; (iii) if false-veto rate > 20% on clean runs for any arm → kill that arm's deployability.
- **Budget:** **CPU-only** for arms (i)–(ii) (31 GiB RAM ample); arm (iii) needs the 1.6B quantized judge in 8 GiB VRAM. Total **~2–4 h**, $0 cloud.

**Braid map (MS ↔ local stack):** MS group-disjoint/stratified split operator → replicate locally on public HF datasets (Exp 1–2); MS class-weighted CE + macro-F1 metric coupling → Exp 1 arm C, Exp 2 arm C; MS LoRA rank ≤ 16 → Exp 1 (with SGQ4 base + PC-WSC bound); MS single-pass ΔW + stall taxonomy → Exp 2 (P537 predictor, transverse-interp retention); MS Auditor + mutation-calibrated autoraters + fail-closed gates → Exp 3 (Aletheia operators); MS APO black-box prompt search → Exp 1 arm D null (zeroth-order operator class, track-s175d cousin).

## 10. File inventory

| File | Content |
|---|---|
| `REPORT.md` | this dossier |
| `FINDINGS.md` | ≤ 35-line executive summary |
| `sop19_interpose.json` | SOP-19 interpose gate output (3/7 pillars, RAG hits, archive nodes) |
| `link_dag.json` | SOP-18 link DAG (49 nodes / 59 edges, licenses, depth-2 checks) |
| `raw/paper_full.html`, `raw/paper_full.txt` | full paper HTML + TeX-preserving text extract |
| `raw/paper_v2.pdf`, `raw/paper_pdf.txt` | PDF + layout text (cross-check) |
| `raw/google_blog.txt`, `raw/blog_full.html` | blog full text + raw HTML |
| `raw/sop19_text.txt` | domain-stripped bare-operator input used for the interpose run |
| `raw/build_dag.py`, `raw/html2txt.py` | reproducible build scripts |
