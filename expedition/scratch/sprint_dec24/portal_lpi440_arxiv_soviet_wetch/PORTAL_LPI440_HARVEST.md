# PORTAL LPI-440 — Turn-0 Lossless Harvest: arXiv / Soviet-AI / Wetch Kernel / GitHub

All fetches public-only (`curl -fsSL`, `gh api`), zero CAPTCHA bypass, zero anti-bot walls hit. No `BLOCKED_ANTIBOT`.
Coverage gate: `lossless_coverage_gate.py harvest --sources raw_t0/portal_A_arxiv_2601.06793v2.html raw_t0/portal_B_hiddensovietai.html raw_t0/portal_C_justinwetch_kernel.html raw_t0/README_erdos-36-minimum-overlap.md --out raw_t0/coverage_gate_harvest.jsonl --include-receipts` → exit 0, 2 equation claims ledgered (Erdős-36 bounds + exact rational peak).

## 1. Executive table

| Portal | URL | HTTP | Title / Author / Date | Raw T^0 path + SHA-256 (first 16) | H4 tag | Bare-operator distillation | Top RAG interposition hit |
|---|---|---|---|---|---|---|---|
| A | arxiv.org/html/2601.06793v2 | 200 | CliffordNet: All You Need is Geometric Algebra — Zhongping Ji, 2026-02-15 (v2; abs 2026-01-11) | `raw_t0/portal_A_arxiv_2601.06793v2.html` `5757f58f5fb42cef…` | **H4-RESTRICTED** (ML/vision arch → route `gpt-6.3-astra`/`mistral-5-0-flash`, ZERO Claude) | Geometric product u·v = u⌟v + u∧v; sparse rolling shift mechanism, strict O(N); Gated Geometric Residual; gFFN family; reaction-diffusion theoretical view | Track S90 (Pure-Z/Q & Lean 4.36 exact-operator tomography), EXACT_OPERATOR_VERIFIED, ppr 6159/1e6 |
| B | hiddensovietai.com/who-invented-alpha-perceptron-vs-lecun | 200 | 1962 Soviet Alpha Perceptron vs. LeCun (1989/1998) + 16,076-ref citation audit — Valery Manokhin | `raw_t0/portal_B_hiddensovietai.html` `57b4e0b2d2a1cc2c…` | **H4-RESTRICTED** (touches ML evaluation → route `gpt-6.3-astra`; history content itself is pure history) | 1962 Kiev Alpha topology: 2,000 fixed random A-units + closed-form ridge readout `W_out=(HᵀH+10I)⁻¹HᵀY`, zero backprop; reproducible NumPy seed=42: 93.70% step / 95.66% ReLU on MNIST-10k; citation audit 39/16,076 Soviet refs, 0 Ivakhnenko | Track S108 (RTX 3080 eval report), EXACT_OPERATOR_VERIFIED, ppr 5813/1e6 |
| C | justinwetch.com/blog/anthropic-kernel-challenge | 200 | How I got #1 in the world on Anthropic's kernel optimization challenge — Justin Wetch, 2026-12-27 | `raw_t0/portal_C_justinwetch_kernel.html` `ef8a9bb07c94ddf4…` | **H4-RESTRICTED** (kernel/ML systems → `gpt-6.3-astra`, ZERO Claude) | Simulated-VLIW tree-walk kernel: 256 independent paths, data-dependent branches, latency hiding; 147,734 → 854 cycles; RSI Kit recursive-self-improvement harness; Erdős-36 bound gap narrowed 21.8% | Tracks S138/S139 (bayt-al-hikma × … interposition), EXACT_OPERATOR_VERIFIED, ppr 9613/1e6 |
| D | github.com/justinwetch | 200 (gh api) | Author portfolio, 18 public repos | `raw_t0/repos_raw_pages.json` + `raw_t0/branches_prs_inventory.json` | mixed per-repo (see §4) | See repo inventory §2 | — |

Interposition runs (all exit 0, `CUDA_VISIBLE_DEVICES="" python3 -I -B`, no `--rag-db`): `interpose/portal_A_cliffordnet.json` (pillars 6/7), `portal_B_soviet_alpha.json` (4/7), `portal_C_kernel_challenge.json` (5/7), `repo_erdos36.json` (3/7), `repo_takehome.json` (2/7), `repo_hlagentskills.json` (0/7), `repo_bloom.json` (2/7). Law-5 guard on all: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.

## 2. github.com/justinwetch inventory (18 public repos, 0 private; branches + open PRs via SOP-9)

| Repo | Lang | Stars | License | Non-default branches | Open PRs | Highlight |
|---|---|---|---|---|---|---|
| HIGAgentSkills | Python | 889 | MIT | chore/license-notice-allowlist, ios27 | **#3** | Agent-skills framework |
| SkillEval | JavaScript | 38 | MIT | codex/update-supported-models, zip | **#1** | Skill evaluation harness |
| Skill-RSI | JavaScript | 31 | none | CodexPlugin, codex/*, visual-path-plan | — | RSI kit docs |
| bloom (fork) | Python | 14 | MIT | **11 branches**: add-behavioral-evals, case-sweeps, comprehensive-sweeps, dec26merge, evaluators, experiments, ideation, metajudge, mo, oss, upstream-dec31 | — | Anthropic Bloom GUI + behavioral evals |
| ColorSculpt | TypeScript | 7 | none | — | — | Design tool |
| skills (fork) | Python | 6 | none | — | — | fork |
| UltraGoal / UltraPlan | — | 4 each | MIT | — | — | planning tools |
| Psychohistory | JavaScript | 3 | none | — | — | simulation |
| SwipeShip | Swift | 2 | MIT | plugin | — | iOS |
| HandType | JavaScript | 1 | none | AltUI | — | typing |
| ArtAnnualNetworked2026 | HTML | 0 | none | — | — | art |
| Easy-Diffusion-Plugins (fork) | — | 0 | Unlicense | — | — | fork |
| **erdos-36-minimum-overlap** | Python | 0 | none | — | — | **Erdős #36: 0.380627425 < μ < 0.3808585738345707361812673; exact rational upper witness 14,337-cell, 86,017 shift knots, Arb + dyadic verification** |
| ml-sharp (fork) | Python | 0 | Other | website | — | fork |
| objs | — | 0 | none | — | — | — |
| original_performance_takehome (fork) | — | 0 | none | tristan/add-warning, tristan/update-readme | — | **Anthropic VLIW kernel challenge starter (147,734 cycles baseline)** |
| UnityGaussianSplatting (fork) | — | 0 | MIT | hashed-alpha, more-edit-tools | — | fork |

Raw metadata: `raw_t0/repos_raw_pages.json`, `raw_t0/branches_prs_inventory.json`, `raw_t0/README_*.md` (17 READMEs).

## 3. Nested link DAG (SOP-18, depth 1-2, 12 high-signal) — `nested/LINK_DAG.json`

- A → `github.com/ParaMind2025/CAN` (CliffordNet code, Python, 213★, no license) [depth 1]
- C → `github.com/anthropics/original_performance_takehome` (4,271★, no license) [1]; `github.com/justinwetch/erdos-36-minimum-overlap` [1] → `mathworld.wolfram.com/MinimumOverlapProblem.html` [2]; `vliw-challenge.fly.dev` (HTTP 200, simulator) [1]; `paradigm.xyz/puzzles/anthropic-challenge` [1]; `alignmentforum.org/.../simulators` (Janus) [1]; `anthropic.com/research/assistant-axis` [1]
- B → `valeriy.ai/books/hidden-history-of-soviet-ai/` [1]; primary source **JPRS 37,803 (Sept 1966)** Ivakhnenko Alpha perceptron English translation [1]
- D → `justinwetch/HIGAgentSkills`, `justinwetch/bloom` [1]

## 4. Law-5 convergence & obstruction candidates

**Transfer cleanly:**
- **C → SiliKernels/weft-loom**: the simulated-VLIW cycle-count objective (147,734→854) is exactly the roofline/tiling/schedule operator class our `SiliKernels` pillar tracks; top RAG hit Tracks S138/S139 already interposed bayt-al-hikma × this class. Kill gate: reproduce cycle count on `vliw-challenge.fly.dev` simulator with unchanged `tests/` (Anthropic's own anti-cheat gate). Route: `gpt-6.3-astra`.
- **D/erdos-36 → math0/quotient-lp**: exact-rational density witnesses + Arb/dyadic dual verification is pure-math exact-operator work; top RAG hit `Foundation-0/ramanujan` EXACT_OPERATOR_VERIFIED. H4-clean pure math → `claude-opus-5-6` eligible. Kill gate: fresh-copy replay of `verify_repository.py` reproducing both bounds.
- **A → SphereMap/geometry**: Clifford geometric product as unified mixer is a candidate exact operator for geometric-algebra pillars; but ML-architecture framing keeps it H4-restricted → `gpt-6.3-astra`. Kill gate: O(N) shifted-product complexity proof checked against CAN repo code (no license — obstruction: code reuse restricted).
- **B → aletheia/bayt-al-hikma (historiography)**: reproducible zero-backprop benchmark protocol (seed=42 NumPy) is a verification-governance operator; citation-audit method (16,076 refs) transfers to `aletheia` provenance checking. Historical claims need primary-source check against JPRS 37,803 before any pillar use — OWN_TERMS_FIRST. Route: history pure → `claude-opus-5-6`; ML-eval parts → `gpt-6.3-astra`.

**Superficial/orthogonal:** HIGAgentSkills (0/7 pillars — agent-framework plumbing, no exact operators); bloom fork branches (eval-harness orchestration, 2/7, CANDIDATE_NEEDS_OPERATOR_PROOF); SkillEval/Skill-RSI (same class). Portal C's "RSI Kit / assistant-axis / simulators" persona material is metacognition narrative, not operators — obstruction candidate only.

**Recommended next frontier strikes:**
1. VLIW cycle-exact re-implementation of the 854-cycle kernel on the public simulator — kill gate: `tests/submission_tests.py` pass with unchanged `tests/`, cycle count < 1,487. Route `gpt-6.3-astra` (H4).
2. Independent replay of erdos-36 lower/upper bounds in fresh copy — kill gate: both bounds reproduce within documented checkpoints. Pure math, `claude-opus-5-6`.
3. Primary-source verification of JPRS 37,803 Alpha-perceptron equations vs Portal B's claims — kill gate: equation-level match or documented discrepancy. Pure history, `claude-opus-5-6`.

## 5. Integrity

`SHA256SUMS.txt` covers this file + all `raw_t0/*`, `nested/LINK_DAG.json`, `interpose/*.json`. Verify: `sha256sum -c SHA256SUMS.txt`. Zero `__pycache__` (all Python run with `-I -B`, `PYTHONDONTWRITEBYTECODE=1`).
