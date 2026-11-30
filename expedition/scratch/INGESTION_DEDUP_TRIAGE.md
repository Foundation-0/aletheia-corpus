# Ingestion Deduplication & Turn-0 EV Triage Report

> **INTERNAL ONLY:** Derived from a strictly read-only CPU sweep (`ZERO GPU`, `ZERO Claude`, zero CAPTCHA/paywall bypass, zero new tracks launched). **NEVER** cite the private source repository or its issue numbers in any public repository, PR, or Hugging Face artifact.
> **Generated (UTC):** `2026-11-30T00:49:15Z` | **SOP Compliance:** `SOP-9`, `SOP-17`, `SOP-19` (`portal_ingest_interpose.py`), `SOP-20`

---

## 1. Expedition Start Baseline & Zero-Waste Deduplication Ledger

### Expedition Start Date Anchors
- **Original Expedition Start Date:** **`2026-11-20`** (cutoff **`2026-11-20T21:58:23Z`**).
  - `cartography/frontier_portals.md` & `cartography/entry_points.json`: Session 2 consolidation folder `20261120-155823` (`15:58:23 CST` = `2026-11-20T21:58:23Z`; Cave Expedition case study dated `2026-11-20`).
  - `verification/AUDIT_LOG.md`: `AUDIT-001` at `2026-11-20 17:24 CST` (`2026-11-20T23:24:00Z`); earliest verification file mtime `2026-11-20T23:19:22Z` (`verification/PROTOCOL.md`).
  - `cartography/VALUE_CAPTURE_LEDGER.json`: ledger backfill timestamps starting `2026-11-25T16:04:45Z`.
  - Note on `2026-11-20` boundary: the only items dated `2026-11-20` (`Taco Cohen / Hutter Prize`) were created at `2026-11-20T10:57Z` (`~11h` *before* Session 2 start), so they classify cleanly as `PRE_EXPEDITION`.

### Exact Corpus & Deduplication Counts
- **Canonical Excavated Set Built Locally (No Re-Fetching):** **`3,724`** canonical keys extracted across `cartography/frontier_portals.md` (`Portals 1..315`), `cartography/VALUE_CAPTURE_LEDGER.json`, `cartography/epistemic_rag.sqlite` (`1,102` nodes), and `23` `scratch/*_DAG.json` (`*_dag.json`) files.

| Metric | Exact Count | Notes |
|---|---:|---|
| `total_items` — Issues (open / closed) | **492** (`491` / `1`) | Plus `41` issue comments |
| `total_items` — Pull Requests (open / closed) | **126** (`15` / `111`) | GitHub `/issues?state=open` combined = **`506`** (`491 + 15`) |
| `total_items` — Branches (`SOP-9`) | **160** (`77` unmerged vs `main`) | `361` blobs on `main` + `225` unique non-`main` blobs (`582` text blobs inspected) |
| `total_urls` (raw occurrences / unique canonical) | **8441** / **4803** | Normalized: lowercase host, no tracking params, arXiv IDs, GH/HF `owner/repo` |
| `already_excavated_skipped` (URL-level) | **58** | Exact match against excavated `3,724`-key index (`103` of `824` portal units dropped) |
| Internal / Own-Org skipped (URL-level) | **27** | `7` private self-refs + `20` own-org (`Foundation-0`/`Moissanite-Labs`/`ahrazzle`) |
| Boilerplate / UI asset skipped (URL-level) | **10** | PR footer icon PNGs, license/privacy/terms/pricing subpages |
| **`net_new_unique`** (all canonical URLs) | **4708** | **`791`** primary non-X URLs + **`3917`** X-bookmark/user URLs |
| **Net-New Merged Portals** (unit-deduped) | **410** | **`374`** `PRE_EXPEDITION` + **`36`** `IN_SESSION_NET_NEW` |

### Partition by Era (`PRE_EXPEDITION` vs `IN_SESSION_NET_NEW`) and Age / Week

| Bucket | All Net-New URLs | Primary Non-X URLs | Merged Portals |
|---|---:|---:|---:|
| `W1_2026-10-30_to_11-05 (>=24d)` | 2642 | 483 | 236 |
| `W2_2026-11-06_to_11-12 (17-23d)` | 768 | 109 | 64 |
| `W3_2026-11-13_to_11-19 (10-16d)` | 1051 | 132 | 73 |
| `W4a_2026-11-20_pre_exp (9d)` | 14 | 11 | 1 |
| `W4b_2026-11-21_to_11-27 (<9d, in-session)` | 233 | 56 | 36 |
| **`PRE_EXPEDITION` Subtotal (`< 2026-11-20T21:58:23Z`)** | **4475** | **735** | **374** |
| **`IN_SESSION_NET_NEW` Subtotal (`>= 2026-11-20T21:58:23Z`)** | **233** | **56** | **36** |

Age distribution across all `4,708` net-new URLs (as of `2026-11-30T00:35Z`): `1_to_2_weeks`=856, `2_to_3_weeks`=753, `<1_week`=223, `>=3_weeks`=2876.

---

## 2. 7-Pillar SOP-19 Interposition Summary (All `410` Net-New Portals)

All `410` net-new merged portals were scored locally via `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` (`410/410` OK; `229` `PRE_EXPEDITION` + `17` `IN_SESSION_NET_NEW` hit `>=1` pillar):

| Pillar | `PRE_EXPEDITION` Hits | `IN_SESSION` Hits | Top `PRE_EXPEDITION` Canonical Leads |
|---|---:|---:|---|
| SiliQuant / Weft (`optimization_quantization`) | 66 | 7 | `arxiv:2609.20412`, `web:palantir.com/assets/xrfr7uokpv1b/4mztHRLrQU3T5CoNpX7QUH/3e1ecde0ca3344937b813e55e8ea118b/Evals_as_the_Substrate_for_Sovereign_AI.pdf`, `hf_model:conceptcountry/qwen-concept-27b`, `arxiv:2504.19874` |
| HoloSphere / SiliKernels (`architecture_silicon`) | 81 | 4 | `arxiv:2610.19792`, `github:rikiyat/lm_understand-logs`, `github:rohanarun/auto-research-agent`, `web:x.com/i/article/2064380553919676416` |
| math0 / quotient-lp / incentre (`pure_math_formal`) | 12 | 3 | `github:physical-superintelligence/oqp-batch-2026`, `web:cs.ucsb.edu/happenings/announcement/open-quantum-encryption-problem-solved-twice-one-day`, `web:anthropic.com/claude-fable-and-mythos-5-2`, `arxiv:2610.37741` |
| Bio / Connectome (`bio_connectome`) | 11 | 3 | `github:arminazimi/cinegraph`, `arxiv:2101.08687`, `arxiv:2609.01481`, `arxiv:2610.42112` |
| OptiFab / Mechanics (`physical_engineering`) | 19 | 2 | `github:shaunfosmark/solvency-field-theory`, `web:1x.tech/discover/neos-hands`, `web:weaverobotics.com/isaac-1`, `web:anthropic.com/claude-fable-and-mythos-5-2` |
| Aletheia / CS-01..28 (`verification_swarm`) | 161 | 9 | `web:anthropic.com/claude-fable-and-mythos-5-2`, `github:perplexityai/numbat`, `web:arkenos.com/`, `web:anthropic.com/research/discovering-cryptographic-weaknesses` |
| Bayt al-Hikma (`historical_heritage`) | 0 | 1 | `none -> CONFIRM_NA` |

> **Bayt al-Ḥikma (`historical_heritage`) Note:** `0` `PRE_EXPEDITION` historical manuscript/treatise portals appeared in the private ingestion stream (the two Islamic-tagged X-only triage entries were non-scientific consumer/Q&A apps); `CONFIRM_NA` for direct heritage ingestion, while algebraic symmetries (weight-space operators, exact factoring) route via `math0`/`SOP-16` during deeper excavation.
> **Cross-Check Exclusion Note:** `arXiv:2611.21608` (*Latent Lattice Language Models*, `2026-11-19`) is absent from `frontier_portals.md`/`epistemic_rag.sqlite` yet was already audited in `verification/AUDIT_LOG.md` (`AUDIT-072R`, `2026-11-21`), so it is excluded from the Top 30 to preserve zero wasted effort.

---

## 3. Top 30 Highest-EV Net-New Public Portals (`PRE_EXPEDITION` Priority)

| Rank | Date | Pillar Cluster | SOP-19 | Canonical Portal & URL | High-EV Operator / Flagship Bridge |
|---:|---|---|---:|---|---|
| **1** | 2026-11-06 | Flagship Upgrades + SiliQuant/Weft | `1P/4S` | **Concept Country Qwen Concept 27B: Gradient-Free Weight Editing Reduces Overthinking in Qwen3.8-27B** — [hf_model:conceptcountry/qwen-concept-27b](https://huggingface.co/ConceptCountry/qwen-concept-27b) (+ [huggingface.co/ConceptCountry/qwen-c](https://huggingface.co/ConceptCountry/qwen-concept-27b)) | Direct Flagship #1/#2 (`Qwen3.8-27B` / `SiliQwen` / `Weft`) target: gradient-free concept-subspace weight editing reduces overthinking tokens on `Qwen3.8-27B`; testable pure-CPU spectral alignment against `Weft` Cayley edits and `Block-H4` quantization sensitivity. |
| **2** | 2026-11-01 | SiliQuant/Weft + HoloSphere/SiliKernels | `3P/5S` | **Google Research TurboQuant: Online Vector Quantization with Near-Optimal Distortion Rate** — [arxiv:2504.19874](https://arxiv.org/abs/2504.19874) (+ [github.com/RyanCodrai/turbovec/tree/](https://github.com/RyanCodrai/turbovec/tree/c3b043b)) | Foundational algorithm paper + `RyanCodrai/turbovec` implementation (PolarQuant + QJL two-stage inner-product quantization); direct rate-distortion baseline and KV-cache quantization collision for `SiliQuant` (`A_16`/`Block-H4`) and `SiliGemma`/`SiliQwen` (`Portal 47` only logged downstream nightly fork names). |
| **3** | 2026-11-03 | SiliQuant/Weft + Flagship Upgrades | `2P/7S` | **Constitutional Grafting (`wassname/constitutional_grafting`, `arXiv:2609.20412` / `2610.00767`)** — [arxiv:2609.20412](https://arxiv.org/abs/2609.20412) (+ [arxiv.org/abs/2610.00767](https://arxiv.org/abs/2610.00767)) | Highest `optimization_quantization` primitive score (`6S`, `2P/7S`); sparse weight-diff grafting (`peternutter/grafting-beliefs` + `wassname`) directly informs `Weft` Cayley/QR localized behavioral patching and rollback masks without full retraining. |
| **4** | 2026-11-03 | SiliQuant/Weft + HoloSphere/SiliKernels + Aletheia | `3P/7S` | **Sparks of Weight-Space Programming (Takehi, Teoh, Zhang, Khattab — MIT CSAIL)** — [github:rikiyat/lm_understand-logs](https://github.com/RikiyaT/lm_understand-logs) (+ [github.com/RikiyaT/lm_understand-log](https://github.com/RikiyaT/lm_understand-logs/tree/4d09ba6d6a7e891dd8063974dfe81b3d78e3494f)) | High cross-pillar score (`3P/7S`); treats neural weights as compositional programmatic objects and logs operator probes directly intersecting `Weft` weight-space algebra and `HoloSphere` parameter-manifold invariants. |
| **5** | 2026-11-12 | HoloSphere/SiliKernels + SiliQuant/Weft | `2P/4S` | **Aster: An LLM Made from Logic Gates** — [web:asterlab.ai/research/an_llm_made_from_logic_gates](https://www.asterlab.ai/research/an_llm_made_from_logic_gates) | Compiles neural transformer inference into discrete Boolean logic-gate circuits / LUTs (`2P/4S`); direct cross-bridge to `HoloEmit` compiled-in-weight execution, `SiliKernels` bit-packed/AVX-512 LUT kernels, and `SiliQuant` discrete sign codebooks. |
| **6** | 2026-11-03 | Flagship Upgrades + SiliQuant/Weft | `3P/5S` | **BottleCap AI ThinkingCap (`Gemma-4-26B-A4B` & `Qwen3.8-Flash-Next` Token-Efficient Reasoning)** — [hf_model:bottlecapai/thinkingcap-gemma-4-26b-a4b-it](https://huggingface.co/bottlecapai/ThinkingCap-gemma-4-26B-A4B-it) (+ [bottlecapai.com/post/thinkingcap-gem](https://bottlecapai.com/post/thinkingcap-gemma-4-26b/)) | High Flagship upgrade EV (`3P/5S`) directly targeting `Gemma-4-26B-A4B` and `Qwen3.8` reasoning token budgets (`~2x` shorter CoT); test compatibility with `SiliGemma` / `SiliQuant` post-quantization reasoning stability. |
| **7** | 2026-11-17 | HoloSphere/SiliKernels + OptiFab + Aletheia | `3P/3S` | **Exstill: ML and Silicon Co-Design for Inference (`arXiv:2611.18859`)** — [arxiv:2611.18859](https://arxiv.org/abs/2611.18859) | Pre-silicon ML/hardware co-design report (`3P/3S`) analyzing memory-wall and compute-density ratios; useful Law-5 roofline comparator for `SiliKernels` / `HoloSphere` `8 GiB` GDDR6 & `AVX-512` L3 hardware bounds (quarantining unverified `110x` marketing claims). |
| **8** | 2026-10-31 | HoloSphere/SiliKernels + Flagship Upgrades | `2P/8S` | **JetSpec++ (`hao-ai-lab/JetSpec`, `arXiv:2610.19792` / `2606.18394`)** — [arxiv:2610.19792](https://arxiv.org/abs/2610.19792) (+ [arxiv.org/abs/2606.18394](https://arxiv.org/abs/2606.18394)) | Highest `architecture_silicon` primitive score (`7S`, `2P/8S`); foresight parallel speculative drafting with self-refinements directly upgrades `HoloSphere` / `SiliKernels` speculative decoding & MTP draft-verification kernels. |
| **9** | 2026-11-02 | math0/quotient-lp/incentre + Aletheia | `2P/3S` | **Lean-Verified Integer Factoring Bounds (`1337isnot1337/integer-factoring`, Apache-2.0)** — [github:1337isnot1337/integer-factoring](https://github.com/1337isnot1337/integer-factoring/tree/259a891) (+ [github.com/1337isnot1337/integer-fac](https://github.com/1337isnot1337/integer-factoring/tree/259a891)) | Executable Lean 4 repository (`2P/3S`) open to formal bound proofs on integer factoring; direct `math0` / `aletheia --lean-audit` testbed and agentic formal-proof benchmark. |
| **10** | 2026-10-30 | math0/quotient-lp/incentre | `1P/3S` | **PSI Open Quantum Problems Batch (`physical-superintelligence/oqp-batch-2026`)** — [github:physical-superintelligence/oqp-batch-2026](https://github.com/physical-superintelligence/oqp-batch-2026) (+ [github.com/physical-superintelligenc](https://github.com/physical-superintelligence/oqp-batch-2026/tree/da37af2ae174687403fbd97e9673c819edee71fd)) | Top `pure_math_formal` primitive score (`3S`); five concrete mathematical/quantum open-problem notes with rigorous algebraic/spectral structure suitable for pure-`Q` / SymPy / Lean 4 `math0` attacks. |
| **11** | 2026-11-13 | math0/quotient-lp/incentre + HoloSphere/SiliKernels + Aletheia | `3P/5S` | **Google Quantum AI: Securing Elliptic Curves (`secp256k1` Shor Resource Estimates, `arXiv:2603.28846` / `2606.02235`)** — [arxiv:2603.28846](https://arxiv.org/abs/2603.28846) (+ [arxiv.org/abs/2606.02235](https://arxiv.org/abs/2606.02235)) | Cross-pillar `3P/5S` resource-estimation paper (Google Quantum AI, Stanford, Berkeley, EF) with explicit reversible circuit / qubit / T-gate bounds; tests `Aletheia` exact arithmetic certificates & finite-regime crossover laws. |
| **12** | 2026-11-05 | math0/quotient-lp/incentre + Aletheia | `2P/2S` | **Ananth & Sahai: Unconditional Unclonable Encryption (`IACR ePrint 2026/1511`)** — [web:eprint.iacr.org/2026/1511](https://eprint.iacr.org/2026/1511) | Exact information-theoretic / quantum-state unclonable cryptography proof (`2P/2S`); complements `Praxis` (`Portal 43`) in `math0` / `aletheia` cryptographic witness-gating and no-cloning bounds. |
| **13** | 2026-11-06 | math0/quotient-lp/incentre + SiliQuant/Weft | `2P/3S` | **WeightWatcher: Spectral Renormalization-Group View of Learning** — [web:weightwatcher.ai/rg_theory_webpage/rg_theory.html](https://weightwatcher.ai/rg_theory_webpage/rg_theory.html) | Heavy-tailed random-matrix / Marchenko-Pastur spectral power-law theory (`2P/3S`); directly tests whether layer spectral exponents predict quantization distortion sensitivity (`SiliQuant`) and `math0` spectral inertia bounds. |
| **14** | 2026-10-30 | HoloSphere/SiliKernels + Aletheia | `2P/5S` | **Auto-Research-Agent: Portable Kernel Genetic Optimizer (`MIT`)** — [github:rohanarun/auto-research-agent](https://github.com/rohanarun/Auto-research-agent) (+ [github.com/rohanarun/Auto-research-a](https://github.com/rohanarun/Auto-research-agent/tree/018b7a102348ea3b73701e8be52d24f82d8c91ee)) | Strong `architecture_silicon` hit (`4S`, `2P/5S`); portable evolutionary/genetic GPU & CPU kernel search harness directly applicable to `SiliKernels` micro-kernel tuning and `Aletheia` R4/R5 kernel verification. |
| **15** | 2026-11-03 | HoloSphere/SiliKernels + SiliQuant/Weft + Bio/Connectome | `3P/3S` | **Prefrontal-AI Latent Sparse Attention (`arXiv:2610.42112` / `2610.42147`, Apache-2.0)** — [arxiv:2610.42112](https://arxiv.org/abs/2610.42112) (+ [arxiv.org/abs/2610.42147](https://arxiv.org/abs/2610.42147)) | Cross-pillar `3P/3S` subquadratic sparse attention with released weights (`d-lsa-weights-v1`, `n-lsa-weights-v1`); relevant to `HoloSphere` $O(1)$/sublinear context transport and `Track S102` sparse routing topologies. |
| **16** | 2026-11-18 | Flagship Upgrades + HoloSphere/SiliKernels + Aletheia | `3P/6S` | **Hypertune: Soft Prefill Adapters (`Hyperstitioncc/Hypertune`)** — [github:hyperstitioncc/hypertune](https://github.com/Hyperstitioncc/Hypertune) | Strong `3P/6S` mechanism for soft prefill conditioning adapters; orthogonal alternative to full-weight LoRA for `HoloSphere-V3` and `SiliGemma` prompt-conditioned state initialization. |
| **17** | 2026-11-19 | HoloSphere/SiliKernels + Aletheia | `2P/2S` | **Recirculation (`arXiv:2608.17981`, Mozer, Siddiqui, Sawyer, Sanyal, Liu)** — [arxiv:2608.17981](https://arxiv.org/abs/2608.17981) | Recurrent/recirculating signal transport without full BPTT (`2P/2S`); direct theoretical bridge to `HoloSphere` contractive loop fixed points and local-learning stability bounds. |
| **18** | 2026-11-18 | Bio/Connectome + SiliQuant/Weft + HoloSphere/SiliKernels | `3P/3S` | **Goodfire & Imperial: Neuron Communities (`arXiv:2611.23112`)** — [arxiv:2611.23112](https://arxiv.org/abs/2611.23112) | Graph/community decomposition of neural activations (`3P/3S`); bridges `Track S102` connectome motif carving, `SiliQuant` block-structured Hessian clustering, and `Goodfire` mechanistic shaping (`2611.07071`). |
| **19** | 2026-11-06 | Aletheia + SiliQuant/Weft | `1P/1S` | **Goodfire: Shaping & Monitoring Models Through Internal Representations (`arXiv:2611.07071`)** — [arxiv:2611.07071](https://arxiv.org/abs/2611.07071) (+ [www.goodfire.com/research/mechanisti](https://www.goodfire.com/research/mechanistic-shaping)) | Representation-level shaping and monitoring bounds (`1P/1S`); pairs with `2611.23112` and `aletheia` Channel-2B latent-state invariants. |
| **20** | 2026-11-03 | OptiFab | `3P/3S` | **Multi-Agent-CAD: Parametric Text-to-CAD Parts & Assemblies (`MIT`)** — [github:pan-chera/multi-agent-cad](https://github.com/Pan-Chera/Multi-Agent-CAD) | Top `OptiFab` physical-manufacturing candidate (`3P/3S`, MIT); multi-agent parametric CAD assembly pipeline directly usable for `aska-physical/optifab` geometry synthesis + manufacturability checks. |
| **21** | 2026-10-31 | Aletheia + HoloSphere/SiliKernels | `3P/4S` | **Google Research Harness^2: Bounded Recursive Harness Improvement** — [github:google-research/harness2](https://github.com/google-research/harness2) (+ [github.com/google-research/harness2/](https://github.com/google-research/harness2/blob/1cfe254e8d25b15f37048c3730134686abe60335/LICENSE)) | Bounded recursive self-improvement harness (`3P/4S`); directly informs `Aletheia` Ring-0 airlocks, `CS-09` anti-gaming bounds, and bounded swarm loop architectures. |
| **22** | 2026-11-02 | Aletheia | `3P/4S` | **Agentic Backdoors via Pretraining Poisoning (`arXiv:2610.37741`, Carlini et al., `safety-research/agentic-backdoor`)** — [arxiv:2610.37741](https://arxiv.org/abs/2610.37741) (+ [github.com/safety-research/agentic-b](https://github.com/safety-research/agentic-backdoor)) | Proves 0.1% pretraining poisoning survives SFT/DPO/RLVR to trigger shell commands (`3P/4S`, Apache-2.0); supplies high-severity adversarial test cases for `Aletheia` Ring-0 command airlocks & `Weft` sign-flip sanitization. |
| **23** | 2026-11-04 | Aletheia | `2P/5S` | **Perplexity Numbat: Endpoint Agent Activity & Security Monitor (`Apache-2.0`)** — [github:perplexityai/numbat](https://github.com/perplexityai/numbat) (+ [research.perplexity.ai/articles/secu](https://research.perplexity.ai/articles/securing-agents-across-perplexity%E2%80%99s-client-endpoints-with-numbat)) | Strong `verification_swarm` score (`4S`, `2P/5S`); open-source runtime monitoring / policy enforcement across client endpoints, directly complementary to `Aletheia` sandbox & audit-check hygiene. |
| **24** | 2026-11-18 | Aletheia + SiliQuant/Weft | `2P/5S` | **Meta FAIR RAM: Self-Improvement Memory (`arXiv:2611.18856`)** — [web:facebookresearch.github.io/ram/blogs/self_improving_memory](https://facebookresearch.github.io/RAM/blogs/self_improving_memory/) (+ [arxiv.org/abs/2611.18856](https://arxiv.org/abs/2611.18856)) | Cross-task continual self-improvement memory (`2P/5S` blog + `4S` paper); high relevance to `Aletheia` / `epistemic_rag` continual knowledge retention without drift (`CS-06`/`CS-26`). |
| **25** | 2026-10-31 | Aletheia + SiliQuant/Weft | `2P/3S` | **Sakana AI MASS: Recursive Self-Improvement via Multi-Agent Self-Supervision (`arXiv:2610.12176`)** — [arxiv:2610.12176](https://arxiv.org/abs/2610.12176) (+ [github.com/SakanaAI/mass](https://github.com/SakanaAI/mass)) | Multi-agent self-supervision (`SakanaAI/mass`, Zaharia/Sojoudi/Tang, `2P/3S`); formalizes label-free multi-agent supervision loops directly comparable to `Aletheia` collective ladder bounds. |
| **26** | 2026-10-31 | Aletheia + OptiFab | `2P/2S` | **Fork-and-Flush: Escaping Idea Basins in Autoresearch Agents (`arXiv:2610.07447`)** — [arxiv:2610.07447](https://arxiv.org/abs/2610.07447) | Diagnoses premature convergence / local-basin collapse in autonomous research loops (`2P/2S`); theoretical companion to `Aletheia` `CS-28` / `SOP-22` diversity & basin-escape gates. |
| **27** | 2026-11-20 | SiliQuant/Weft + Flagship Upgrades | `3P/5S` | **Hutter Prize / Taco Cohen: Instance-Overfit Transformers with Weight-Bit Loss (`arXiv:2101.08687`)** — [arxiv:2101.08687](https://arxiv.org/pdf/2101.08687) (+ [arxiv.org/abs/2101.08687](https://arxiv.org/abs/2101.08687)) | Pre-expedition `2026-11-20T10:57Z` (`3P/5S`); connects two-part MDL + weight-container bit cost directly to `SiliQuant` rate-distortion limits (`R(D)` / `A_16`) and `SiliGemma` compression. |
| **28** | 2026-11-01 | HoloSphere/SiliKernels + Aletheia | `2P/2S` | **NVIDIA `NVlabs/SoL-Pi`: Speed-of-Light Auto-Research Loops (`arXiv:2609.20519`)** — [arxiv:2609.20519](https://arxiv.org/abs/2609.20519) (+ [github.com/NVlabs/SoL-Pi](https://github.com/NVlabs/SoL-Pi)) | NVIDIA Research roofline-bounded auto-research agent harness (`2P/2S`); bridges `SiliKernels` roofline calibration with automated kernel optimization loops. |
| **29** | 2026-11-18 | Flagship Upgrades + Aletheia | `3P/5S` | **Harness-Hub: Per-Harness LoRA Adapters for `Qwen3.8-27B`** — [hf_model:harness-hub/qwen3.8-27b-pi-adapted](https://huggingface.co/harness-hub/Qwen3.8-27B-pi-adapted) (+ [huggingface.co/harness-hub/Qwen3.8-2](https://huggingface.co/harness-hub/Qwen3.8-27B-pi-adapted)) | Empirical proof that agent-harness structure changes optimal model behavior (`3P/5S`); directly tests Flagship `SiliQwen-27B` tool-use stability across harness mutations (`CS-26`). |
| **30** | 2026-11-03 | Aletheia + SiliQuant/Weft | `3P/7S` | **Palantir: AutoResearch & Fine-Tuning Ontology + Evals as Substrate (`2` PDFs)** — [web:palantir.com/assets/xrfr7uokpv1b/4mztHRLrQU3T5CoNpX7QUH/3e1ecde0ca3344937b813e55e8ea118b/Evals_as_the_Substrate_for_Sovereign_AI.pdf](https://www.palantir.com/assets/xrfr7uokpv1b/4mztHRLrQU3T5CoNpX7QUH/3e1ecde0ca3344937b813e55e8ea118b/Evals_as_the_Substrate_for_Sovereign_AI.pdf) (+ [www.palantir.com/assets/xrfr7uokpv1b](https://www.palantir.com/assets/xrfr7uokpv1b/71GBpNOzMizxDnonP5d7ea/67a9967e58df7b8703269d0b60a33401/AutoResearch_and_the_Fine-Tuning_Ontology.pdf)) | High `3P/7S` density linking structured domain ontology to eval-driven fine-tuning loops; useful architectural comparator for `epistemic_rag` + `Aletheia` R5 falsification suites. |

---

## 4. `IN_SESSION_NET_NEW` Portals (`2026-11-21` .. `2026-11-27`, `36` Portals)

Top non-duplicate `IN_SESSION_NET_NEW` items (after cross-checking `AUDIT_LOG.md` and `Portals 1..315` for semantic overlaps):

| Date | SOP-19 | Canonical Key / URL | Title & Overlap Audit |
|---|---:|---|---|
| 2026-11-25 | `4P/7S` | [arxiv:2611.01864](https://arxiv.org/abs/2611.01864) | Defer: LoReS (arXiv 2611.01864), recurrent-LM quantization under CC-BY-NC-4.0 |
| 2026-11-21 | `3P/5S` | [web:qwen-neuron-map.pages.dev/](https://qwen-neuron-map.pages.dev/) | **OVERLAP (`AUDIT-059`):** Cross-Model Neuron Homology already audited `2026-11-21`. |
| 2026-11-25 | `3P/5S` | [web:alpo.ge/lean.tar.gz.part01](https://alpo.ge/lean.tar.gz.part01) | **ADJACENT (`riemann-rev`):** Raw Lean archive twin of already-excavated Riemann claim. |
| 2026-11-25 | `3P/4S` | [web:alignment.anthropic.com/2026/neuron-basis-applications](https://alignment.anthropic.com/2026/neuron-basis-applications/) | Track Anthropic Fellows research on the neuron basis for interpretability (two posts, 2026-11-2 |
| 2026-11-25 | `2P/6S` | [github:tristanbuckmaster/navier-stokes](https://github.com/tristanbuckmaster/navier-stokes) | Track a claimed Navier-Stokes finite-time blow-up paper with a Lean formalization |
| 2026-11-27 | `2P/4S` | [arxiv:2611.34923](https://arxiv.org/abs/2611.34923) | Daily capture 2026-11-27 :: D3.** Mixture-of-Loops Transformer (arXiv 2611.34923): looped archi |
| 2026-11-25 | `2P/3S` | [github:prismml-eng/bonsai-demo](https://github.com/PrismML-Eng/Bonsai-demo/blob/main/bonsai-2-5-27b-whitepaper.pdf) | **ADJACENT (`Portal 99` / `Track S94`):** Ternary Bonsai 2.5 27B demo repo (concept/weights excavated). |
| 2026-11-25 | `1P/2S` | [arxiv:2611.29824](https://arxiv.org/abs/2611.29824) | Track Memphis (arXiv 2611.29824, MIT): agent task seeded from a model's real-world attempt |
| 2026-11-25 | `1P/1S` | [github:anvil-verifier/verus-tla](https://github.com/anvil-verifier/verus-tla) | Track verus-tla, an MIT embedding of TLA in the Verus verifier |
| 2026-11-25 | `1P/1S` | [arxiv:2611.21885](https://arxiv.org/abs/2611.21885) | Track Language Models Can Rewrite Their Own Weights (arXiv 2611.21885) |
| 2026-11-25 | `1P/1S` | [github:tetherto/qvac-fabric-llm.cpp](https://github.com/tetherto/qvac-fabric-llm.cpp) | QVAC Fabric |
| 2026-11-25 | `1P/1S` | [github:google/agentmesh](https://github.com/google/agentmesh) | Track Google Agent Mesh (Apache-2.0, pre-1.0): private network and identity for agents (securit |
| 2026-11-27 | `1P/1S` | [web:lexifina.com/blog/formalizing-the-us-tax-code](https://lexifina.com/blog/formalizing-the-us-tax-code) | Formalizing the US Tax Code (formal-verification case study) |
| 2026-11-27 | `1P/1S` | [web:minimax.io/blog/practical-cryptanalysis-with-minimaxs-latest-internal-model](https://www.minimax.io/blog/practical-cryptanalysis-with-minimaxs-latest-internal-model) | Practical Cryptanalysis with MiniMax's Internal Model |
| 2026-11-27 | `1P/1S` | [github:jdpru/cover-your-ais](https://github.com/jdpru/cover-your-ais) | Cover Your AIs (`jdpru/cover-your-ais`, runtime guard/eval tooling) |
| 2026-11-27 | `1P/1S` | [arxiv:2611.24475](https://arxiv.org/abs/2611.24475) | Nothing to Declare: steering one neuron increases concealment in AI teams (arXiv 2611.24475) |
| 2026-11-27 | `1P/1S` | [web:shiweiliuiiiiiii.github.io/blog/2026/from-model-compression-to-looped-transformers](https://shiweiliuiiiiiii.github.io/blog/2026/from-model-compression-to-looped-transformers/) | From Model Compression to Looped Transformers (Shiwei Liu; adjacent to `wave22`) |
| 2026-11-25 | `0P/0S` | [github:sybil-solutions/skill-distill](https://github.com/sybil-solutions/skill-distill) | skill-distill |
| 2026-11-25 | `0P/0S` | [github:gitgyun/hyperthink](https://github.com/GitGyun/HyperThink) | HyperThink (`GitGyun/HyperThink`, `arXiv:2610.03039`) |
| 2026-11-25 | `0P/0S` | [arxiv:2611.21596](https://arxiv.org/abs/2611.21596) | SADL: representation collapse |

---

## 5. Artifact Locations & Verification Guardrails
- Machine-readable URL & portal inventory: `$HOME/Projects/expedition/scratch/INGESTION_NET_NEW_URLS.json`
- This triage synthesis: `$HOME/Projects/expedition/scratch/INGESTION_DEDUP_TRIAGE.md`
- Zero tracks launched; strictly CPU-only read-only; zero GPU/Claude; zero internal repository/issue citations in public artifacts.
