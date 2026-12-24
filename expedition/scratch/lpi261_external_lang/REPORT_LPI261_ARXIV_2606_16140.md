# REPORT LPI-261: Zero-Skim Full Portal Excavation of arXiv:2606.16140v1 and Exact Operator Diff Against LPI-239 Tidepool

Date: 2026-12-21 (UTC). Analyst: Mistral Vibe agent session. Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi261_external_lang/`.
Privacy air-gap: `[REDACTED_SECRET:private_org_ref]/` and `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` were never accessed at any point in this session.

## 0. Verdict Up Front

The PI flagged `https://arxiv.org/html/2606.16140v1` as closely converging with LPI-239's proposal of performing language conversion externally to the core model. **The full zero-skim read does not support that convergence.** arXiv:2606.16140v1 is *VibeThinker-3B: Exploring the Frontier of Verifiable Reasoning in Small Language Models*, a post-training technical report for a standard autoregressive 3B transformer. It contains **no external language conversion, no external codec, no transducer boundary, and no byte-level interface outside the core model**. Its tokenizer, embedding, transformer trunk, and LM readout head all live INSIDE the model. The only external boundary in the paper is the **non-differentiable verifier oracle** (math answer checker, code sandbox executor) that emits scalar binary rewards, across which gradients never flow; supervision crosses as a 1-bit scalar per trajectory and the gradient direction is estimated AROUND the boundary by a score-function policy-gradient estimator.

Consequences recorded in this report:

1. Law 4 novelty accounting: the paper and Tidepool share only generic boundary-coupling patterns (N0); the paper's specific operators are post-training RL operators absent from Tidepool (N1); Tidepool's bare-metal spherical diffusion engine, fixed GF(16) codec with exact Eq. 10 retention analysis, Engram, onona, and Sigsoftmax are entirely orthogonal to the paper (N2).
2. The critical G2 question: the paper offers **no direct drop-in C++20 upgrade** for the fixed-readout gradient annihilation (R_ret = 0.38110531800333658, 61.89% of CE gradient squared norm lost), because it has no external codec at all. What it does offer is (a) a design lesson, (b) three exact transferable operators, and (c) an implicit warning that our verifier confirms with an explicit counterexample: adding heads does not guarantee rank escape.
3. The single cleanest concrete upgrade for Tidepool v2.6 and Paper 3 v2 is derived in Section 10: a trainable low-rank bypass head initialized exactly on ker(W^T), which the Stage-1 verifier proves is the precise complement of the annihilated subspace.

## 1. Primary Source: Full Zero-Skim Extraction (K-11)

Source fetched in full: `https://arxiv.org/html/2606.16140v1` (242,645 bytes HTML, converted to 429 lines of plain text, both saved as `p1_full.html` / `p1_full.txt`; abstract page saved as `p1_abs.html`). Every section, equation, table, and reference list entry was read. No skimming.

### 1.1 Bibliographic record

| Field | Value |
|---|---|
| Title | VibeThinker-3B: Exploring the Frontier of Verifiable Reasoning in Small Language Models |
| arXiv ID | 2606.16140v1 [cs.AI] |
| Date | 15 Jun 2026 (citation_date 2026/06/15) |
| Authors | Sen Xu, Shixi Liu, Wei Wang, Jixin Min, Yingwei Dai, Zhibin Yin, Yirong Chen, Xin Zhou, Junlin Zhang |
| Affiliation | Sina Weibo Inc. (GitHub org `WeiboAI`; contact emails on the companion CLR paper: {xusen1,junlin6}@staff.weibo.com) |
| License | CC Zero |
| Base model | Qwen2.5-Coder-3B (dense 3B) |
| Code / models | github.com/WeiboAI/VibeThinker; huggingface.co/WeiboAI (VibeThinker-3B, VibeThinker-1.5B); modelscope.cn/organization/WeiboAI |

### 1.2 Abstract and claims (read in full)

The report introduces a 3B dense model post-trained via curriculum SFT, multi-domain RL, and offline self-distillation under the Spectrum-to-Signal Principle (SSP) inherited from VibeThinker-1.5B. Headline claims: 94.3 on AIME26 (97.1 with claim-level test-time scaling), 80.2 Pass@1 on LiveCodeBench v6, 96.1% acceptance on recent unseen LeetCode contests, 93.4 on IFEval. It proposes the **Parametric Compression-Coverage Hypothesis** (verifiable reasoning compresses into compact reasoning cores; open-domain knowledge requires broad parameter coverage) and the **Reasoning-Knowledge Decoupling Paradigm**. It explicitly acknowledges a persistent gap on knowledge-heavy GPQA-Diamond (70.2, 72.9 with CLR), consistent with its own hypothesis.

### 1.3 Section-by-section content (all read)

- **Sec. 1 Introduction**: RL post-training motivation; capability-boundary question for 3B models; benchmark summary; the Compression-Coverage Hypothesis; the Reasoning-Knowledge Decoupling Paradigm.
- **Sec. 2 Methods, overall pipeline**: staged post-training on Qwen2.5-Coder-3B: (1) curriculum two-stage SFT with Diversity-Exploring Distillation; (2) multi-domain MGPO RL (Math, then Code, then STEM) at a single 64K context; (3) Long2Short Math RL; (4) Offline Self-Distillation; (5) Instruct RL. Figure 3 (pipeline diagram) is referenced; the HTML rendering shows only "[Refer to caption]" placeholders for figures, so diagram content is described from the text: a sequential stage diagram of the five stages above.
- **Sec. 2.1.1 Data construction**: seed queries with reliable supervision (explicit answers, unit tests); query expansion across concept composition, skeletons, constraints, objectives; multi-sampling with strong teachers and majority-vote pseudo-labels; multi-path reasoning distillation preserving complete intermediate steps; three-level quality control (n-gram repetition and contamination filtering, LLM query-quality filtering, trace correctness filtering via answer verification, sandbox execution, majority voting); stratification by chain length and difficulty.
- **Sec. 2.1.2 Training process**: stage 1 broad coverage, global batch 128, initial LR 5e-5, cosine decay to 8e-8, 5 epochs, 5% warmup, sequence packing; stage 2 hard subset (traces shorter than 5K tokens discarded; 8 rollouts per query with VibeThinker-1.5B as reference, error rate below 0.75 filtered out), 2 additional epochs, same hyperparameters. Diversity-Exploring Distillation: periodic checkpoints evaluated by Pass@K on domain probing sets, per-domain specialist checkpoint selected by Pass@K (not by loss), specialists merged at parameter level.
- **Sec. 2.2.1 RL backbone**: MGPO reused unchanged in formulation; on-policy only, citing train-inference probability mismatch work (refs [14], [15]) as destabilizing.
- **Sec. 2.2.2 Multi-domain RL**: math (final-answer verification), code (sandbox execution), STEM (answer matching plus option verification); pre-filtering of samples with starting-checkpoint accuracy exactly 0.0 or 1.0; **single 64K long-context window** with an explicit reversal of the 1.5B progressive-expansion finding (high-truncation warm-up hypothesized to disrupt high-quality long-horizon behavior given the stronger SFT initialization); sequential Math, then Code, then STEM; **Long2Short Math RL** with zero-sum brevity reward redistribution (lambda = 0.2).
- **Sec. 2.3 Offline self-distillation**: rejection sampling with domain verifiers; learning-potential score S_LP; ranking within domain-specific length buckets; extremely short traces excluded; extreme high-score outliers filtered; middle-to-high band prioritized; mixed across Math, Code, STEM.
- **Sec. 2.4 Instruct RL**: rule-based validators (format, ordering, item count, keywords) plus rubric-based reward models, same on-policy framework.
- **Sec. 3.1 Evaluation setup**: vLLM backend; temperature 1.0, top-p 0.95, top-k -1; no output length cap; math verified jointly by math-verify and LLM-as-judge; code by execution; math benchmarks mean Pass@1 over 64 generations (IMO-AnswerBench 16), knowledge 16, code 8; comparison scores from released reports and leaderboards; **CLR test-time scaling**: K = 32 trajectories, M = 5 claims per trajectory, self-verification verdicts, nonlinear reliability score, equivalence-class aggregation, whole flow repeated 8 times and averaged.
- **Sec. 3.2 Results**: Tables 1, 2, 3 (full transcription in Section 1.5); GPQA-Diamond gap interpreted conservatively; LeetCode OOD generalization argument.
- **Sec. 4 Conclusion**: restates frontier-band claim and the Compression-Coverage Hypothesis.
- **References**: 47 entries, all read (listed in `p1_full.txt` lines 362 to 429).

### 1.4 Every equation in the primary paper (exact transcription)

1. **Eq. (1), group accuracy**: `p(q) = (1/G) * sum_{i=1}^{G} I(r_i = 1)`.
2. **Eq. (2), MaxEnt prompt weight**: `w(q) = exp(-gamma * D_ME(p(q) || p_0))`, with `p_0 = 0.5`, `gamma > 0`. The primary paper does not expand D_ME; the companion 1.5B paper (Section 2.2 below) defines it as the binary KL divergence.
3. **Eq. (3), MGPO objective**: `J_MGPO(theta) = E_{q,{y_i}} [ (1/G) sum_i (1/|y_i|) sum_t min( rho_{i,t}(theta) * w(q) * A_i, clip(rho_{i,t}(theta), 1-eps, 1+eps) * w(q) * A_i ) ]`, where A_i is the group-relative advantage and rho the token-level probability ratio.
4. **Long2Short reward shift** (displayed, unnumbered): for the correct set `C = {i | r_i = 1}`, brevity `s_i = 1/L_i`, and `r'_i = r_i + lambda * (s_i - sbar) / max_{j in C} |s_j - sbar|` for `i in C`, with `lambda = 0.2`; incorrect trajectories unchanged; equal-length case leaves rewards unchanged.
5. **Zero-sum identity** (displayed): `sum_{i in C} (r'_i - r_i) = 0`, so the group mean reward is invariant.
6. **Eq. (4), learning potential**: `S_LP(q,y) = -(1/|y|) * sum_{t=1}^{|y|} log pi_{theta_stu}(y_t | q, y_{<t})`.
7. **Eq. (5), CLR reliability**: `r_k = ( (1/M) * sum_{m=1}^{M} v_{k,m} )^M`, verdicts `v_{k,m} in {0,1}`.
8. **Eq. (6), CLR aggregation**: `Score(G) = sum_{k | y_k in G} r_k` over answer-equivalence clusters; the argmax cluster's canonical answer is selected.

### 1.5 Empirical benchmark tables (full transcription)

**Table 1 (small and mid-sized plus large open models).** Columns: Params, AIME25, AIME26, HMMT25, BruMO25, IMO-Ans, LCBv6, OJBench, GPQA-D, IFEval, IFBench. NA = not reported in the paper.

| Model | Params | AIME25 | AIME26 | HMMT25 | BruMO25 | IMO-Ans | LCBv6 | OJBench | GPQA-D | IFEval | IFBench |
|---|---|---|---|---|---|---|---|---|---|---|---|
| SmolLM3 | 3B | 36.7 | 41.0 | 26.0 | 49.2 | 28.7 | 29.1 | 5.2 | 41.7 | 71.2 | 27.6 |
| Hunyuan-4B-Instruct | 4B | 66.5 | 57.7 | 35.2 | 62.7 | 39.6 | 46.8 | 12.1 | 61.1 | 76.6 | 26.5 |
| Qwen3-4B-Thinking-2507 | 4B | 81.3 | 79.0 | 55.5 | 77.7 | 51.6 | 55.2 | 17.9 | 65.8 | 87.4 | 52.9 |
| Qwen3.5-4B | 4B | 79.8 | 84.0 | 73.8 | 83.5 | 48.7 | 62.0 | 23.5 | 76.2 | 89.8 | 59.2 |
| Olmo-3-Think | 7B | 67.9 | 69.1 | 43.8 | 69.0 | 49.4 | 52.6 | 15.6 | 46.2 | 77.9 | 30.0 |
| Mimo7B-RL-0530 | 7B | 70.2 | 76.0 | 48.5 | 79.8 | 53.9 | 52.2 | 20.2 | 60.6 | 59.7 | 31.6 |
| OpenReasoning-Nemotron | 7B | 78.2 | 80.2 | 63.5 | 78.8 | 60.6 | 64.9 | 25.9 | 61.1 | 44.0 | 31.3 |
| Gemma-4-it | 12B | 72.9 | 77.5 | 63.3 | 80.4 | 54.9 | 72.0 | NA | 78.8 | 88.4 | 45.2 |
| Phi4-Reasoning-Plus | 14B | 68.4 | 73.6 | 50.3 | 66.5 | 46.2 | 56.8 | 14.4 | 81.9 | 84.9 | 51.7 |
| Ministral-3-Reasoning-2512 | 14B | 82.9 | 85.0 | 67.1 | 86.7 | 63.4 | 66.0 | 15.1 | 71.2 | 73.9 | 32.3 |
| GPT-OSS-20B (high) | 20B | 91.7 | 90.2 | 76.7 | 86.7 | 61.9 | 61.0 | NA | 71.5 | 92.8 | 65.0 |
| Nemotron-3-Nano | 30B | 89.1 | 90.1 | NA | NA | 70.4 | 68.3 | NA | 73.0 | 92.8 | 71.5 |
| GLM-4.5-Air | 106B | 83.3 | NA | 69.2 | 90.0 | NA | 70.7 | NA | 75.0 | 86.3 | 37.6 |
| Qwen3-235B-A22B-Thinking | 235B | 92.3 | NA | 83.9 | NA | 70.5 | 74.1 | 32.5 | 81.1 | 87.8 | 51.2 |
| LongCat Flash | 560B | 90.6 | NA | 83.7 | NA | NA | 79.4 | 40.7 | 81.5 | 86.9 | NA |
| GPT-5 Nano (high) | NA | 85.2 | NA | 75.6 | 80.8 | NA | NA | NA | 71.2 | NA | NA |
| **VibeThinker-3B** | **3B** | **91.4** | **94.3** | **89.3** | **93.8** | **76.4** | **80.2** | **38.6** | **70.2** | **93.4** | **74.5** |

**Table 2 (top-tier comparison).** Same columns.

| Model | Params | AIME25 | AIME26 | HMMT25 | BruMO25 | IMO-Ans | LCBv6 | OJBench | GPQA-D | IFEval | IFBench |
|---|---|---|---|---|---|---|---|---|---|---|---|
| GPT-OSS (high) | 120B | 92.5 | 93.2 | 90.0 | 92.5 | 75.6 | 81.9 | 41.5 | 80.1 | 89.5 | 69.5 |
| MiMo v2 Flash | 309B | 94.1 | NA | 84.4 | NA | NA | 80.6 | NA | 83.7 | NA | 64.2 |
| MiniMax M2.7 | 229B | NA | 89.8 | NA | NA | 66.3 | NA | NA | 87.0 | NA | 76.0 |
| DeepSeek R1 0528 | 671B | 87.5 | NA | 79.4 | 92.5 | 60.8 | 68.7 | 33.6 | 81.0 | 79.1 | 39.6 |
| Qwen3.5-397B-A17B | 397B | NA | 91.3 | 94.8 | NA | 80.9 | 83.6 | NA | 88.4 | 92.6 | 76.5 |
| DeepSeek V3.2 | 671B | 93.1 | 94.2 | 90.2 | 96.7 | 78.3 | 80.8 | 48.4 | 82.4 | 92.6 | 60.7 |
| Kimi K2.5 | 1T | 96.1 | 93.3 | 95.4 | 98.3 | 81.8 | 85.0 | 54.7 | 87.6 | 93.9 | 70.0 |
| GLM-5 | 744B | 96.7 | 95.8 | 97.9 | NA | 82.5 | 85.5 | 55.0 | 86.0 | 92.6 | 76.5 |
| Gemini 2.5 Flash | NA | 72.0 | NA | 64.2 | 83.3 | NA | 61.2 | 23.5 | 82.8 | 89.8 | 36.1 |
| OpenAI o3 (high) | NA | 88.9 | NA | 77.5 | 95.8 | 61.1 | 75.8 | 25.4 | 83.3 | 92.1 | 69.3 |
| Gemini 2.5 Pro | NA | 86.7 | NA | 82.5 | 90.0 | 68.2 | 72.5 | 38.9 | 86.4 | 90.8 | 48.7 |
| Grok 4 | NA | 91.7 | NA | 90.0 | 95.0 | 73.1 | NA | NA | 87.5 | 88.0 | 53.7 |
| Claude Opus 4.5 | NA | 92.8 | 95.1 | 92.9 | NA | 78.5 | 84.8 | NA | 87.0 | NA | 58.0 |
| GPT-5 (high) | NA | 94.6 | NA | 88.3 | 91.7 | 76.0 | 84.5 | NA | 85.7 | NA | 73.1 |
| Qwen3.6 Plus | NA | 93.3 | 95.3 | 96.7 | NA | 83.8 | 87.1 | NA | 90.4 | 94.3 | 74.2 |
| Gemini 3 Pro | NA | 96.0 | 91.7 | 97.5 | 98.3 | 83.1 | 87.4 | 58.8 | 91.9 | NA | 70.4 |
| **VibeThinker-3B** | **3B** | **91.4** | **94.3** | **89.3** | **93.8** | **76.4** | **80.2** | **38.6** | **70.2** | **93.4** | **74.5** |
| **VibeThinker-3B + CLR** | **3B** | **96.7** | **97.1** | **95.4** | **99.2** | **80.6** | NA | NA | **72.9** | NA | NA |

**Table 3 (LeetCode contests, Python one-shot, 16 first-attempt submissions per contest, Apr 25 to May 31 2026).**

| Model | BW181 | BW182 | BW183 | W499 | W500 | W502 | W503 | W504 | Overall |
|---|---|---|---|---|---|---|---|---|---|
| GPT-5.3-Codex | 16/16 | 16/16 | 16/16 | 16/16 | 16/16 | 16/16 | 16/16 | 16/16 | 100.0% (128/128) |
| Gemini 3.1 Pro | 16/16 | 16/16 | 16/16 | 16/16 | 16/16 | 16/16 | 15/16 | 16/16 | 99.2% (127/128) |
| Gemini 3 Flash | 16/16 | 16/16 | 12/16 | 16/16 | 16/16 | 16/16 | 16/16 | 16/16 | 96.9% (124/128) |
| **VibeThinker-3B** | 16/16 | 16/16 | 12/16 | 16/16 | 16/16 | 16/16 | 15/16 | 16/16 | **96.1% (123/128)** |
| GPT-5.2 | 15/16 | 16/16 | 15/16 | 16/16 | 15/16 | 14/16 | 16/16 | 15/16 | 95.3% (122/128) |
| Doubao Seed 2.0 Pro | 16/16 | 16/16 | 14/16 | 16/16 | 14/16 | 15/16 | 14/16 | 16/16 | 94.5% (121/128) |
| Qwen3-Max | 16/16 | 16/16 | 12/16 | 16/16 | 10/16 | 16/16 | 15/16 | 16/16 | 91.4% (117/128) |
| Kimi K2.5 | 16/16 | 16/16 | 12/16 | 15/16 | 12/16 | 16/16 | 15/16 | 14/16 | 90.6% (116/128) |
| Qwen3.5-397B-A17B | 16/16 | 16/16 | 12/16 | 13/16 | 15/16 | 15/16 | 15/16 | 13/16 | 89.8% (115/128) |
| GPT-5 mini | 16/16 | 16/16 | 12/16 | 14/16 | 11/16 | 16/16 | 15/16 | 13/16 | 88.3% (113/128) |
| Claude Opus 4.6 | 15/16 | 16/16 | 12/16 | 16/16 | 12/16 | 16/16 | 15/16 | 9/16 | 86.7% (111/128) |
| Claude Sonnet 4.6 | 16/16 | 15/16 | 11/16 | 16/16 | 10/16 | 14/16 | 11/16 | 9/16 | 79.7% (102/128) |
| Grok 4.1 Fast | 15/16 | 15/16 | 11/16 | 13/16 | 13/16 | 12/16 | 9/16 | 11/16 | 77.3% (99/128) |
| GLM-5 | 15/16 | 14/16 | 12/16 | 14/16 | 8/16 | 16/16 | 12/16 | 7/16 | 76.6% (98/128) |

(W501 omitted by the authors for lack of public LLM ranking data.)

### 1.6 Ablations and negative results in the primary paper

- **Progressive context expansion reversed**: 1.5B benefited from 16K then 32K expansion; 3B does not, single 64K used instead, with an explicit hypothesis about stronger SFT initialization.
- **Long2Short**: accuracy-first then efficiency second stage; zero-sum redesign keeps group baseline invariant (verified exactly in the Stage-1 verifier, section S3).
- **Pre-filtering** of accuracy-0.0 and accuracy-1.0 samples before each RL phase.
- **On-policy only**: train-inference mismatch cited as a collapse risk.
- **GPQA-Diamond gap** acknowledged as the boundary of the compression claim.
- Companion CLR paper ablations (read in full, Section 2.3): M in {1, 3, 5} claim-count ablation; Stage-1-only vs full CLR decomposition (claim prompting alone HURTS Pass@1 by 0.65 to 4.56 points; the gain comes from Stage-2 falsification weighting, +4.48 to +7.01 points); rescue rates 16 to 48 percent, average about 37 percent; cross-budget scaling curves can cross (CLR not uniformly dominant).

## 2. Nested Link DAG (SOP-9/10/18), Depth 1 to 2, Cycle-Safe, Public-Only

### 2.1 Link graph

| Depth | Node | Type | Status |
|---|---|---|---|
| 0 | arXiv:2606.16140v1 (VibeThinker-3B) | primary paper | read in full |
| 1 | arXiv:2511.06221 (VibeThinker-1.5B, SSP and MGPO source) | companion paper | abstract + full HTML fetched; MGPO/SFT sections read in full (`p2_vibethinker15b_full.txt`) |
| 1 | github.com/WeiboAI/VibeThinker | official repo | inspected (Section 2.2) |
| 1 | huggingface.co/WeiboAI | model org | 2 public models listed via HF API |
| 1 | modelscope.cn/organization/WeiboAI | model org | linked from README, not crawled further (mirror) |
| 1 | llmdata.com/blog/mismatch-praxis and fengyao.notion.site/off-policy-rl (refs [14], [15]) | blogs | noted; train-inference mismatch references |
| 1 | benchmark and model-card links (AoPS, HMMT, BruMO, MAA, OpenAI/Google/xAI/Anthropic cards, Qwen blogs, HF blogs) | third-party references | noted; not paper code |
| 2 | github.com/WeiboAI/CLR | CLR code repo | inspected (Section 2.2) |
| 2 | arXiv:2608.11994v1 (CLR paper, released 2026-08-12 per repo README news) | companion paper | read in full (`p3_clr_full.txt`) |
| 2 | github.com/huggingface/Math-Verify | dependency linked from CLR README | noted as equivalence-criterion dependency; crawl boundary (depth 3 not required) |
| cycle | CLR paper cites back to arXiv:2606.16140 | back-edge | cycle closed, primary already read |

### 2.2 SOP-9 findings: branches and pull requests on every linked repo

| Repo | Public | Default branch | Non-main branches | Open PRs | All PRs |
|---|---|---|---|---|---|
| WeiboAI/VibeThinker | yes (1597 stars, 113 forks, 17 open issues, created 2025-11-04, Python) | `main` @ 5158cc982d1d8dbe68f2447c95aa4b32c7769d21 | **none** (branch list = exactly [main]) | **0** | 2 total, both closed: #16 and #17 "docs/add vibethinker notebooks" by OMCHOKSI108, 2026-06-23 |
| WeiboAI/CLR | yes (4 stars) | `main` @ 3020881d665dee2d6b9c9d7f65adff06c5f7c90d | **none** | **0** | 0 total |

Repo contents (VibeThinker root): `.gitignore`, `LICENSE`, `README.md`, `README_old.md`, `VibeThinker-1.5B.pdf`, `VibeThinker-3B.pdf`, `eval/`, `figures/`. No training code for MGPO is present in the repo tree at this commit; the repo distributes reports, evaluation code, and figures. CLR repo contains `demo.py`, `clr/` package (`pipeline.py`, `llm.py`, `prompt.py`, `evaluation.py`), README; README documents `run()` with parameters K, N, num_claims, beta (weight `(valid/num_claims)**beta`, default beta = num_claims, matching Eq. 5 with M = 5), and math_verify-based answer equivalence.

### 2.3 SOP-10 findings: author public-repo scan

- GitHub user searches for the author names (Sen Xu, Junlin Zhang, and the WeiboAI org) return only ambiguous common-name accounts (for example xuansen41319, XuSen-Proto, Genening, zhang754040842); **no account is verifiably attributable to the author team**, and no adjacent private or public repo outside the WeiboAI org was found that claims authorship.
- The WeiboAI org itself exposes exactly **2 public repositories** (VibeThinker, CLR) and the HF org exactly **2 public models** (VibeThinker-3B, VibeThinker-1.5B); `private: false` on all listed items. No private repo was accessed or attempted.
- Conclusion: author-graph surface is minimal and fully accounted for; nothing hidden in branches or PRs.

### 2.4 Companion paper extracts (depth 1 and 2)

**VibeThinker-1.5B (arXiv:2511.06221, 2025-11-09, Sen Xu, Yi Zhou, Wei Wang, Jixin Min, Zhibin Yin, Yingwei Dai, Shixi Liu, Lianyu Pang, Yirong Chen, Junlin Zhang; Sina Weibo Inc.).** Defines the operators the 3B report reuses:
- `D_ME(p_c(q) || p_0) = p_c log(p_c/p_0) + (1-p_c) log((1-p_c)/(1-p_0))` with `p_0 = 0.5` (binary KL divergence from the max-entropy point).
- `w_ME(p_c(q)) = exp(-lambda * D_ME)`, `lambda >= 0`; `lambda = 0` degrades exactly to GRPO.
- Modified advantage `A'_j(q) = w_ME(p_c(q)) * A_j(q)` inside the GRPO clipped objective.
- Specialist selection `M_i* = argmax_t P_i(t)` by Pass@K on subdomain probes; expert fusion `M_merge = sum_i w_i M_i*` with `w_i >= 0`, `sum_i w_i = 1` (unweighted `w_i = 1/N`).
- Training cost table: 3.9K H800 GPU hours, $7.8K total, vs DeepSeek-R1 $294K and MiniMax-M1 $535K.
- Base model Qwen2.5-Math-1.5B; AIME24 80.3, AIME25 74.4, HMMT25 50.4, LCB v6 51.1.

**CLR paper (arXiv:2608.11994v1, 12 Aug 2026, Sen Xu, Wei Wang, Shixi Liu, Jixin Min, Yingwei Dai, Zhibin Yin, Yirong Chen, Junlin Zhang; Sina Weibo Inc.).** Read in full. Key exact content beyond the 3B summary:
- Eq. (1): verdict encoding `v_{k,m} = 0` if refuted, `1` if not refuted; VALID means not-refuted, not proven.
- Eq. (2): `r_k = s_k^M` with `s_k = (1/M) sum_m v_{k,m}`; the exponent M is the claim count; described as a monotone heuristic, not a joint correctness probability, no independence assumption.
- Eq. (3): `R(G) = sum_{k: y_k in G} r_k`, `y_hat = canon(argmax_G R(G))`; reduces to ordinary self-consistency when all traces share the same positive score; ties including the all-zero case resolved by the earliest equivalence group in sampling order; CLR cannot recover answers absent from Stage-1 samples.
- Eq. (4): RescueRate@K = fraction of recoverable consensus failures (correct candidate present, Cons@K wrong) that CLR overturns.
- M = 1 degenerates to binary filtering `r_k = v_{k,1}`; missing or unparseable verdicts default to not-refuted; unparsed claims padded empty.
- Request parity: CLR@K = K generation + K assessment calls, matching Cons@2K in request count but not tokens.
- Main results (Table 1 of that paper): e.g., Gemma-4-12B-it HMMT25 Cons@64 76.67% to CLR@32 88.75% (+12.08 pp, +33.4% tokens); GPT-OSS-20B CMIMC25 77.50% to 82.19% (+4.69 pp, -37.0% tokens); GPT-OSS-20B HMMT25 slightly negative (-0.42 pp, -36.3% tokens), an honest negative cell.
- Falsification asymmetry principle: constructing a correct solution requires a flawless path; refuting an incorrect claim requires one decisive flaw.

## 3. The External Boundary Question, Answered Exactly

The task asked: what lives OUTSIDE the core model vs INSIDE, how discrete tokens are converted, and how gradients or decoupled supervision flow across the boundary.

**INSIDE the core model (paper):** BPE tokenizer, token embedding, the full Qwen2.5-Coder-3B transformer trunk, the LM readout head, and all post-training parameters. Language conversion (text to tokens to vectors to logits to tokens) is entirely internal and fully trainable. There is no external codec, no external transducer, no byte-level interface, no frozen projection at the boundary.

**OUTSIDE the core model (paper):** only the verifier oracles: final-answer checkers (math-verify plus LLM-as-judge), code sandbox execution with test cases, option verification for STEM, rule-based instruction validators, and rubric reward models. These are non-differentiable discrete programs.

**Boundary crossing (paper):** each sampled trajectory y_i receives a scalar binary reward r_i in {0,1} from the external oracle. No gradient flows through the oracle. The training signal crosses the boundary as 1 bit per trajectory, and the gradient direction is estimated AROUND the boundary by the score-function (likelihood-ratio) estimator embedded in the GRPO-style objective: group-relative advantages A_i weight the log-probability gradients of sampled trajectories. MGPO additionally reweights prompts by w(q) (Eq. 2), which modulates how much each prompt's around-boundary estimate contributes.

**Contrast with Tidepool (LPI-239):** Tidepool externalizes the codec/readout itself: a FIXED GF(16) byte-level codec with a fixed linear readout W in R^(256x64). There the boundary is a fixed rank-64 linear map, gradients DO attempt to flow through it, and the orthogonal projector P = W(W^T W)^+ W^T exactly annihilates the component of the CE gradient in ker(W^T) (dimension 192 of 256). Measured on 8 hidden suffix sites: ||g||^2 = 11.5950320885684, ||P g||^2 = 4.4189283913727522, R_ret = 0.38110531800333658, annihilated fraction 0.61889468199666342.

**The two boundaries are different objects:** the paper's boundary is non-differentiable and discrete (coupled around, by sampling); Tidepool's boundary is linear and fixed (coupled through, by projection, with exact nullspace annihilation). The PI's flagged convergence conflates these. The paper externalizes VERIFICATION, not LANGUAGE CONVERSION.

## 4. Stage A to Stage B Bare-Operator Extraction and Turn-0 Interposition (SOP-19)

The domain-stripped Stage-B operator summary is saved at `stage_b_operators.txt` (bare operators only: scalar-reward oracle boundary, score-function coupling, group-relative advantage, binary-KL MaxEnt deviation weight, clipped importance-ratio objective, zero-sum centered redistribution, length-normalized NLL potential ranking, survival-fraction power scoring, reliability-weighted equivalence-class aggregation, convex parameter fusion, fixed rank-r readout projector with retention R_ret, ker(W^T) annihilation, two-head mixture rank-escape claim, geometric gate update).

Turn-0 interposition command run exactly as specified:

`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-261: arXiv:2606.16140v1 External Language Conversion" --text "<stage_b_operators.txt content>" --json`

Output saved to `turn0_interpose.json` (schema `aletheia.turn0_interpose.v1`). Results:

- Pillars hit: **5 of 7**. verification_swarm score 3 (reward_hacking_robustness_stability, multi_agent_collective_ladder); physical_engineering score 2 (physical_mechanics_field, stochastic_diffusion_landscape_control); pure_math_formal score 2 (collective_sheaf_game_topology); bio_connectome score 1 (signed_connectome_topology); optimization_quantization score 1 (zeroth_order_evolution_perturbation). architecture_silicon and historical_heritage: no hit.
- RAG interpose hits (top 8): track-s220-kv2bit-ropebias-had16, track-s223-kv-full128-had16, track-s219-kv2bit-had16-rht, track-s84-higher-order-k16-mesh, repo Foundation-0/hawking, repo Foundation-0/quantum, repo Foundation-0/cave-expedition, track-s179-lora-a16-tomography.
- Interpretation: the hits are dominated by the Tidepool-side vocabulary in the Stage-B text (zeroth-order perturbation matching the score-function estimator; collective/majority-vote matching CLR aggregation; diffusion-landscape matching the spherical diffusion engine). No hit indicates prior art for external language conversion, consistent with the negative finding in Section 3.

## 5. Exact Side-by-Side Operator Diff: arXiv:2606.16140v1 vs LPI-239 Tidepool

| Operator axis | arXiv:2606.16140v1 (VibeThinker-3B + companions) | LPI-239 Tidepool (v2.4/v2.5) |
|---|---|---|
| Core model | Standard AR transformer, Qwen2.5-Coder-3B base, GPU training | Pure C++20 AVX-512 bare-metal spherical diffusion engine, no transformer |
| Language conversion location | INSIDE (tokenizer, embedding, head all trainable) | OUTSIDE partially: fixed external GF(16) byte codec + fixed readout W in R^(256x64) |
| External boundary object | Non-differentiable verifier oracles (answer check, sandbox) | Fixed linear codec/readout map |
| Boundary coupling | Scalar binary reward r_i in {0,1} per trajectory; gradient estimated AROUND boundary via score-function policy gradient | Gradient flows THROUGH boundary; projector P = W(W^T W)^+ W^T retains R_ret = 0.38110531800333658 of squared norm, annihilates ker(W^T) (dim 192) exactly |
| Boundary information per use | 1 bit per trajectory (G bits per prompt, 2^G reward vectors) | rank-64 real subspace of a 256-dim gradient (dimension fraction 3/4 annihilated) |
| Prompt/sample selection | MGPO w(q) = exp(-gamma D_ME(p||0.5)), binary-KL deviation from max-entropy point | G5 adaptive certificates with early exits; learned gate |
| Reward/loss reshaping | Long2Short zero-sum centered shift, lambda = 1/5, group mean invariant | V4-3/V4-5 loss-weighting interventions (v2.4 factorial showed V4-3 regression) |
| Test-time aggregation | CLR r_k = s_k^M reliability-weighted equivalence-class vote, earliest-group tie-break | G3 generation metrics; no test-time vote operator |
| Memory | None (pure parameter storage) | Engram hashed n-gram memory tables (v2.5 candidate) |
| Readout rank escape | Not applicable (head internal and trainable) | onona two-head probability mixture (proposed, not guaranteed); Sigsoftmax generalized score |
| Training vs inference separation | On-policy only; explicit train-inference mismatch warning | Training-time vs inference-time W4 quantization parity gates (G4) |
| Speed/quality evidence | Benchmark scores (Tables 1 to 3) | G1 1.276x throughput vs AR (33683.178456 vs 26398.321352 sites/s); G2 BPB FAIL isolated to readout; G3 to G6 PASS; 1.7 us certified G5 stability microbenchmark (V4-2: 1697.4609375 ns per call) |
| Evaluation protocol | vLLM sampling, Pass@1 means over 8 to 64 generations | Deterministic FP32 BPB, fixed seeds, matched-update factorials |

## 6. Law 4 Novelty Accounting (N0 / N1 / N2)

- **N0 (shared structure, convergent, not novel to either side):** (a) an autoregressive discrete core whose readout is a linear map from hidden state to vocabulary logits; (b) an external non-differentiable or fixed boundary across which full gradient flow is impossible or lossy, coupled by sampling-based or projected estimates rather than exact through-boundary backprop; (c) baseline-preserving centered operators (paper: Long2Short zero-sum shift; expedition: LPI-260A alpha* mixing law with matched nulls and the geometric gate update); (d) capability-boundary-focused training signal (paper: MGPO weight peaked at p = 1/2; Tidepool: G5 adaptive certificates and learned gates targeting the uncertainty frontier); (e) reliability-weighted consensus aggregation (paper: CLR; expedition: majority-vote and Shapley-style credit operators in the collective-ladder pillar).
- **N1 (present in the paper, absent from Tidepool; potential imports):** MGPO binary-KL MaxEnt deviation weight w(q) on the exact rational grid p = k/G; Long2Short zero-sum brevity redistribution with lambda = 1/5; learning-potential S_LP within-length-bucket filtering; offline self-distillation stage; CLR claim-level falsification with nonlinear r = s^M scoring and earliest-group tie-break; the single-64K-context reversal finding; the Parametric Compression-Coverage Hypothesis as a framing device.
- **N2 (genuinely new and orthogonal in Tidepool, absent from the paper):** pure C++20 AVX-512 bare-metal spherical-resolvent relaminarization engine; 1.7 us certified G5 stability certificates with zero flips and zero bound violations; byte-level fixed GF(16) external codec with the exact Eq. 10 projection-retention analysis (R_ret, ker(W^T) annihilation, rank-64 first-order logit-direction bound); Engram hashed n-gram context-gated memory; onona two-head mixture; CHORUS-GRAD generalized Sigsoftmax head; W4 quantization parity gates with native parity self-tests; deterministic FP32 BPB evaluation with matched-update factorials.

**Verdict:** the flagged convergence is N0-only at the generic boundary-coupling level and fails at the operator level. Nothing in the paper is an external language-conversion mechanism.

## 7. The Critical G2 Question

**Q: How does arXiv:2606.16140v1 handle the external-codec readout gradient bottleneck (Eq. 10 R_ret = 0.3811, 61.89% annihilation in the fixed GF(16) readout)? Does it reveal a direct drop-in C++20 upgrade for Tidepool v2.6 and Paper 3 v2?**

**A: It does not handle it, because the paper has no external codec.** Its readout head is internal, trainable, and full-rank by construction; its external boundary (the verifier) is handled by scalar-reward policy gradients around the boundary, which is a different coupling regime from Tidepool's through-boundary projection. Therefore **no direct drop-in C++20 upgrade for the G2 readout bottleneck exists in this paper**.

What the paper does provide for G2:

1. **A design lesson with teeth:** every parametric component that must receive gradient should live on the trainable side of the boundary; components that cannot be trained should be pushed outside and coupled with scalar rewards plus on-policy sampling. Tidepool's fixed GF(16) readout is the anomaly under this lesson: it is a trainable-shaped component (a linear head) frozen on the wrong side of the boundary. The paper-consistent fixes are exactly the ones already queued in the v2.5 spec (make the readout path trainable or add trainable bypass capacity), not any new operator from the paper.
2. **Three exact transferable operators** (all verified in the Stage-1 verifier): (a) the zero-sum centered reshape (Long2Short) as a baseline-preserving fixed-point module; (b) the MaxEnt deviation weight evaluated on the exact rational grid p = k/G (w = 1 at k = G/2, w = 2^(-gamma) at k in {0, G}) as a site/prompt selection weight for certificate scans; (c) CLR-style nonlinear survival scoring s^M as a reliability weight for certificate early-exit or consolidation decisions.
3. **An implicit warning our verifier makes explicit:** the paper keeps everything trainable and still relies on sampling-based estimates across its non-differentiable boundary, accepting variance in exchange for unbiasedness (score zero-mean identity verified exactly). For Tidepool, the analogous temptation is to add heads and hope rank escapes; the verifier proves this is not guaranteed (Section 8, S11): with identical column spaces the annihilated subspace is unchanged for every mixing weight alpha, and only genuinely distinct column spaces shrink it.

## 8. Stage-1 Exact Rational Verifier (Summary)

File: `verify_lpi261_external_lang.py`. Constraints honored: exact `int`/`fractions.Fraction` arithmetic only; zero float literals in executable code (reported decimals enter only as exact `Fraction("...")` string parses); zero complex literals; zero bare asserts (a single `raise ValueError` inside the `check` helper); deterministic stdout.

**Result: 174 checks PASS.** Sections: S1 group accuracy and advantage identities plus saturation null; S2 MGPO exact weight points (w = 1 at p = 1/2, w = 2^(-gamma) at p in {0,1}, gamma = 0 degeneration, clipped-objective term values); S3 Long2Short zero-sum (shifts 1/5, -1/25, -4/25 summing to exactly 0, bound |shift| <= lambda, mean invariance, equal-length and single-correct nulls); S4 within-bucket vs global ranking counterexample; S5 expert-fusion convexity and Pass@K argmax; S6 CLR operators (r = (4/5)^5 = 1024/3125, M = 1 degeneration, monotonicity, convex suppression, reliable-minority-overturns-majority 2 > 729/3125, equal-score majority reduction, all-zero earliest-group tie-break, not-refuted fallback default, rescue-rate reductions, request parity 32 + 32 = 64); S7 benchmark identities (LeetCode columns sum to 123 of 128, rounding bound, exact decimal deltas 12.08, 4.69, 2.8, 5.4); S8 Tidepool Eq. 10 number identities (R_ret + loss = 1 exactly, computed ratio within 1e-16 of stated, G1 ratio strictly inside (1.275, 1.276), 192/256 = 3/4 dimension fraction distinct from measured R_ret as a conflation guard); S9 miniature exact projector (P idempotent, symmetric, trace = rank = 2, P W = W, det P = 0, W^T (I - P) = 0, full retention R = 1 for g in col(W), total annihilation R = 0 for g in ker(W^T) as matched null, orthogonality col(W) perp ker(W^T), mixed gradient R = 14/25, invertibility identity: identity on col(W) yet singular globally); S10 GF(16) field axioms over all elements and triples (closure, associativity, commutativity, distributivity, identities, 15 inverses, 15 multiplication bijections, irreducibility of x^4 + x + 1 over GF(2) via no GF(2) root and non-divisibility by x^2 + x + 1, modulus vanishing at x = 2, x primitive of order 15) plus the discrete-invertible vs continuous-singular contrast; S11 two-head mixture adversarial counterexamples (identical heads: annihilated dimension stays 2 and trunk gradient zero for alpha = 1/3; distinct column spaces: stacked rank 4, annihilated dimension 0, escape gradient exactly (-4/3, 2/3)); S12 boundary-coupling comparison (1 bit per trajectory, 2^8 = 256 reward vectors, score zero-mean unbiasedness identity, advantage sum-zero, both matched nulls typed as distinct operators).

**R4 verification (all three modes, byte-identical stdout via cmp):**

| Mode | rc | SHA-256 of stdout |
|---|---|---|
| `python3 -I -B` | 0 | 1f48ec96deaf61f48a1ccbb8964886bbecf650cf4efb54c9079d486a9a2286fd |
| `python3 -I -O -B` | 0 | 1f48ec96deaf61f48a1ccbb8964886bbecf650cf4efb54c9079d486a9a2286fd |
| `python3 -I -B -W error` | 0 | 1f48ec96deaf61f48a1ccbb8964886bbecf650cf4efb54c9079d486a9a2286fd |

Runtime approximately 28 ms per mode (limit 10 s). Evidence files: `out_mode1.txt`, `out_mode2.txt`, `out_mode3.txt` (byte-identical), empty stderr in all modes.

One mathematical correction recorded during development: x^4 + x + 1 does have roots inside GF(16) by construction (the element x = 2 is a root and is primitive of order 15); its irreducibility holds over GF(2), which is what the verifier checks (no GF(2) root, not divisible by the unique irreducible quadratic x^2 + x + 1).

## 9. SOP-22b Braiding Check

- **LPI-260A (OBD saliency, MemoryMosaics NW/Sigsoftmax, Sleep alpha* consolidation):** (a) The paper's Long2Short zero-sum shift and LPI-260A's alpha* = (Var_r + d^2)/(Var_t + Var_r + d^2) mixing law are both baseline-preserving centered operators; the verifier checks the null structures of both types (zero-sum sum and matched nulls), so they braid as one operator family with exact fixed-point implementations. (b) CLR's nonlinear survival score s^M can weight Sleep-style consolidation decisions and G5 certificate early exits, replacing flat count-based aggregation. (c) MGPO's w(q) on the grid p = k/G can prioritize which prompts or sites receive expensive certificate scans. (d) The LPI-260A gate update K <- (1-a) K_new + a K with geometric retention a^m remains the primary R_ret upgrade path and braids with the bypass-head proposal in Section 10.
- **LPI-258 (Nemotron-Cascade-3):** the paper's on-policy-only decision, driven by documented train-inference probability mismatch (refs [14], [15]), independently supports the LPI-258 caution that hybrid Mamba-2/RoPE layers are inconsistent inner learners: both are obstructions where the training signal and the execution path disagree. The paper's single-64K reversal relative to its own 1.5B predecessor is a direct warning that post-training recipes do not transfer across scale or architecture without re-validation, which applies to any Nemotron-hybrid transfer plan.

## 10. SOP-27 Recursive Why-Peel (T1 to T4) and the Cleanest Concrete Upgrade

- **T1 (observation):** the PI flagged convergence on "external language conversion". The full read shows the paper externalizes VERIFICATION (reward oracles), not language conversion; tokenization, embedding, trunk, and readout are all internal and trainable. Tidepool externalizes a fixed codec/readout. The flagged similarity is lexical, not operational.
- **T2 (intervention/contrast):** hold the concept "external boundary" fixed and vary its type. Paper boundary: discrete non-differentiable oracle, coupled AROUND by score-function estimation (unbiased, high variance, 1 bit per trajectory). Tidepool boundary: fixed rank-64 linear map, coupled THROUGH by projection (exact, deterministic, annihilates a 192-dim subspace). The G2 loss is produced by the second type, which the paper never instantiates.
- **T3 (mechanism bedrock):** information-theoretic: a discrete non-differentiable boundary passes at most log2|R| bits per use (paper: 1 bit; verifier: 2^8 = 256 reward vectors for G = 8). Geometric/Jacobian: through a fixed rank-r linear boundary, first-order signal is confined to an r-dimensional subspace; ker(W^T) = col(W)^perp exactly (verified); retention R_ret = ||P g||^2/||g||^2 lies in [0,1], equals 1 iff g in col(W), equals 0 iff g in ker(W^T) (both verified exactly in miniature), and the annihilated dimension fraction (256 - 64)/256 = 3/4 is a different quantity from the measured norm fraction 0.61889468199666342 (conflation guard verified). Around-boundary estimators trade this exactness for unbiasedness (score zero-mean identity verified).
- **T4 (false-bedrock tests and the cleanest upgrade):** reject "externalization per se is the active ingredient" (the paper externalizes verification with no quality collapse; Tidepool's loss comes from a FROZEN rank-deficient readout, not from externality). Reject "more heads guarantee rank escape" (exact counterexample verified: identical column spaces leave the annihilated subspace unchanged for every alpha). **The single cleanest concrete upgrade for Tidepool v2.6 and Paper 3 v2:** add a trainable low-rank bypass head B in R^(256 x k) (k small, e.g., 8 or 16) whose columns are initialized exactly on ker(W^T) = col(W)^perp, using the certified orthogonal-complement basis that the Eq. 10 projector identity provides; keep W frozen so W4 parity (G4) and the G1 throughput path are untouched; the union projector is then exactly additive, P_union = P_W + P_B, because the two column spaces are orthogonal by construction, so the retained squared-norm fraction becomes (||P_W g||^2 + ||P_B g||^2)/||g||^2 and directly targets the measured 61.89% annihilated fraction (a k-dim bypass captures a k/192 share of the annihilated directions under isotropic gradient assumptions, and up to all of it if trained); gate the bypass with the LPI-260A geometric law K <- (1-a) K_new + a K. Pre-registered kill gates inherited from the v2.5 spec: G2 deterministic held-out BPB improves by >= 0.05 per seed with no mixture regression, G1 median throughput >= 90% of the C3 baseline with overhead <= 5%, G4 W4 parity 16/16 with KL < 0.004727, G5 zero flips, G6 stable replay hashes. Measure per-example and aggregate R_ret against P_union, per-head Jacobian rank, and gate saturation, exactly as the v2.4 report's T4 prescribed. For Paper 3 v2, the theoretical section is already written: the Stage-1 verifier's S9 to S12 identities (projection retention, matched nulls, invertibility identity, discrete-vs-continuous invertibility contrast, rank-escape counterexample) are the exact mathematics of this upgrade.

## 11. Artifacts

| File | Content |
|---|---|
| `p1_full.html`, `p1_full.txt`, `p1_abs.html` | primary paper, full HTML, full text, abstract page |
| `p2_vibethinker15b_full.html`, `p2_vibethinker15b_full.txt`, `p2_vibethinker15b_abs.html` | companion 1.5B paper |
| `p3_clr_full.html`, `p3_clr_full.txt` | companion CLR paper, read in full |
| `hf_weiboai_models.json` | HF org model listing (2 public models) |
| `stage_b_operators.txt` | Stage-B bare-operator summary used for interposition |
| `turn0_interpose.json` | Turn-0 interposition output (SOP-19) |
| `verify_lpi261_external_lang.py` | Stage-1 exact rational verifier, 174 checks |
| `out_mode1.txt`, `out_mode2.txt`, `out_mode3.txt` | byte-identical R4 stdout evidence |
| `REPORT_LPI261_ARXIV_2606_16140.md` | this report |
| `RECEIPT_LPI261_ARXIV_2606_16140.md` | receipt (<= 25 lines) |

Em-dash (U+2014) count in this report and the receipt: 0 (verified by grep after writing).
