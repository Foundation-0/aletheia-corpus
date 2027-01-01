# M2 FULL-REPO & FULL-SITE SWEEP (Law-1, LPI-479 Phase-1 Discovery)

**Scout:** `m2-repo-page-scout` · **Ring:** M2 (`vibe-infer-compute-lpi506`) · **Date:** 2027-01-01 UTC
**Method:** GitHub connector API (repos, trees, branches, commits, PRs, file contents) + web crawl. Raw API dumps cached in `raw_t0/` (sha256 below). Zero builds, zero PR drafts, zero Grok.

---

## TOP HIDDEN JEWELS (summary)

1. **sigilante/lean-ski** — a 1,200+ file Lean 4 monorepo: Barry Jay's `{S,F}` calculus with a **unique 2-leaf single-combinator intensional basis `X2 = S⋆F`**, Tree Calculus (Δ) port, **AIR/ZK circuits for SKI execution** (bench/plonky3, bench/risc0, zk/SkiZk), 273+ PRs, 7 branches. → `@m2-geom-ski-basis`
2. **rysana-os/ftlc** — a from-scratch **C23/C++23 compiler with experimental CUDA backend (ftlc-cuda)**: claims 27× faster builds and 1.07× geometric-mean kernel speed vs nvcc on B300/B200/H100, incl. llama.cpp 8×GPU runs of DeepSeek V4.1 / Kimi K3.1. Full compiler tree: regalloc (73KB), vectorize (374KB), sema_templates (662KB), src/cuda/{ptx,rt,train,...}. → `@m2-cuda-kimi-kestrel`
3. **data.pewdiepie.com → odysseus-dev/odysseus** — the Ajax 9B agent site's 3 routes + 8-stage training recipe (JS bundle) link to a **97.7K-star self-hosted AI workspace repo** (102MB clone cached, 2,908 Python files). Stage 1 reveals a vLLM kernel sensitivity anomaly: same model scores **0.20 on vLLM 0.19 vs 0.50 on vLLM 0.22** with Triton GDN kernels. → `@m2-cuda-kimi-kestrel`, `@m2-arxiv-compute-triad`
4. **MoonshotAI sibling repos** — **FlashKDA** (CUTLASS-based Kimi Delta Attention CUDA kernels + BENCHMARK_GB200/H20.md), **nano-kpu** (Verilog RTL inference chip), **minitriton**, **CombiBench** (Lean + HF dataset), Kimi-Linear, Attention-Residuals. The target commit `e09fa8b` itself is only a tech_report.pdf "fix false interpolation" — **no code delta**; the repo is a model card. → `@m2-cuda-kimi-kestrel`
5. **InvariantDynamics** — 11 repos, 6 of them a **MITNC-1.1 source-available family** (neural-geometry, neural-observatory, structural-spectrography, structural-observability, structural-observability-algorithms, systems-resonance). neural-geometry-mitnc: 660-file Python lab (SNO — Structural Neural Observability), 4 commits, only dependabot PRs open. → `@m2-geom-ski-basis`
6. **CosmicScholar/Kestrel** — 3-file repo: a 161KB single-file **WebGPU browser LLM harness** ("Vesper Stin Mathspace v0.6.2") with deterministic Dhatu-wing "Mathspace" + Transformers.js logit steering. CosmicScholar org: 47 repos (nucleonics, aerodynamics, QC3 Navier-Stokes+quantum-curvature). → `@m2-cuda-kimi-kestrel`

---

## 1. CosmicScholar/Kestrel (starting at Skeletondraft.html)

**Repo inventory (complete — 3 files, branch `main` @ `4a8eeab3775d71c2cd8fd8ce7496e9ece4264579`):**
| file | size |
|---|---|
| LICENSE | 34,523 b |
| README.md | 3,119 b |
| Skeletondraft.html | 161,624 b |

**Commits (3 total):** `a1d808ab` Initial commit (2026-12-25) → `6ad5070d` Add files via upload (2026-12-30) → `4a8eeab3` Expand README with setup and usage instructions (2026-12-30). No branches besides main, no PRs, no issues.

**Content:** `Skeletondraft.html` = "Kestrel Web Harness // Vesper Stin Mathspace **v0.6.2**" — single-file WebGPU/WASM browser LLM app: deterministic "Mathspace" layer (Cantor-paired **Dhatu wing pointers**: identity/project/preference/boundary/dialogue; typed slots; term repulsions; guard holds) + optional Transformers.js neural renderer with **PMI-weighted Map 3 logit steering**, repetition penalty, 3-gram loop blocker. State export `kestrel_state_v0_6_2.json`. Cache: `raw_t0/file_Kestrel_Skeletondraft.html` (sha256 `6324448f…`), `raw_t0/file_Kestrel_README.md`.

**CosmicScholar public repos (47 total):** Kestrel, Lead (radioactive stabilization), HomeBrewedStars (amateur nucleonics/backyard fusion archive), **QC3** (Navier–Stokes fluid sim + Quantum-Classical Curvature Correction vector), 2nReductionFluidSimulation (linear cryptography traversal), SolidLight (WebGL shaders), Aerotrek-OpenLeague + Shadow + AirTrek family (sports-league sim framework), MEDA (western robotics), MethodForDataAndCompute / MethodForNavigation / h2o / OpenSourcePowerGenerator / OpenLathe (patent-style method repos, multilingual), Psychology + historicalaccounts + MessagesFromTheShadows + RemarksOnStatecraftedBadgerScams (essay archives), ShogiHouse, PassThroughGaming, TemporalDisplacement, MedicalApplication, Xray, NetworkNavigator (C), ElectricWhisper (text compression), DevBlog, etc. Full list: `raw_t0/batch1.json` → `ORG_REPOS:CosmicScholar`.

## 2. data.pewdiepie.com (full site crawl)

**Routes (complete — 3):**
| route | title |
|---|---|
| `/` | Ajax — "A small model but a strong agent" |
| `/how-ajax-was-made` | How Ajax Was Made (8-stage interactive selector) |
| `/how-to-download` | How to Download Ajax (Odysseus install) |

(`sitemap.xml` and `robots.txt` return 404 — confirmed. `/ajax`, `/odysseus`, `/github`, `/benchmarks`, `/data` all 404.)

**Site content:** **Ajax** = fine-tuned **Qwen 3.5 9B** agent for the **Odysseus** harness, runs on own hardware. GAIA: 26.2% (base, OpenClaw) → 39.7% (+13.5 Odysseus harness) → **54.7%** (+15.0 training). 4-bit version: 52.2% GAIA (−2.5 ±4.3, n.s.), BrowseComp 35.3%, WideSearch 49.3.

**JS bundle `ajax_stages.js` — the 8 training stages (complete):** `Qwen 3.5 9B` → `Ablated` → `Tool Router` → `Synth` → `Teacher` → `Fine-tune` → `GRPO` → `Quantize`. Stage 1 settings: vLLM 0.22.0 bf16, context 262,144, `--gdn-prefill-backend triton --attention-backend TRITON_ATTN`, MTP speculative decoding (2 tokens, 1.4–1.7×), prefix caching (TTFT 2.6s→0.6s). **Anomaly flagged:** identical requests scored **0.20 on vLLM 0.19 vs 0.50 on vLLM 0.22** (Triton kernels, 10 agent tasks) — vLLM ≤0.19 "never used". Qwen 3.5 9B: 32 decoder layers, mostly **GatedDeltaNet (gated linear attention)** blocks, vision tower 333 tensors + MTP head 15 tensors.

**GitHub links found:** `github.com/odysseus-dev/odysseus` (and `/blob/main/website/setup.md`). **odysseus-dev org (2 repos):** `odysseus-dev/odysseus` — **97,737 stars, 2,266 forks, 1,757 open issues**, "Self-hosted AI workspace", default branch `dev`; `odysseus-dev/odysseus-current` (87 stars). Full clone cached by peer at `raw_t0/pewdiepie/odysseus/` (102 MB, 2,908 .py files). No HuggingFace dataset links found in site HTML/JS. Caches: `raw_t0/pewdiepie/{index,how-ajax-was-made,how-to-download}.html`, `raw_t0/pewdiepie/ajax_stages.js` (sha256 `f66a9d04…`), `raw_t0/pewdiepie_index.md`, `raw_t0/batch4.json` (odysseus-dev org search).

## 3. rysana-os/ftlc (starting at docs/cuda-benchmarks.md)

**Repo:** branch `master` @ `a7bc9d71f1ce9a68d298d2e1794a944967b900c3`. **Commits:** rapid version train **0.4.22 → 0.6.1** in 8 days (2026-12-25 → 2027-01-01), each commit "ftlc X.Y.Z"; latest `a7bc9d71` ftlc 0.6.1 (2027-01-01T07:12Z). No PRs. **Tree: 332+ entries** — a full from-scratch **C23/C++23 compiler** ("FTLC is a fast C23 and C++23 compiler with its own runtime and library", zero dependencies, static executables x86-64/aarch64/macOS/Windows/WASI):
- `src/front/` (lexer 48KB, parser 126KB, parse_decls **577KB**, sema_templates **662KB**, sema_classes **532KB**, preprocess **404KB**, libimage **128KB**, lint **112KB**…)
- `src/ir/` (vectorize **374KB**, lower **178KB**, memory **104KB**, inline **144KB**, regalloc in `src/backend/regalloc.cpp` **73KB**, funcalloc.h 64KB…)
- `src/arch/{x64,a64,wasm}/` (a64 codegen **280KB**, NEON forms), `src/os/{linux,macos,wasi,windows}/`, `src/rt/`, `src/driver/main.cpp` **247KB**
- **`src/cuda/` — experimental CUDA backend**: `cuda.h` (17KB), `core_includes.h`, + dirs `core_rt/ driver/ front/ ir/ os/ ptx/ rt/ tools/ train/`
- `plugins/` (data csv/json/toml, layout, regex re.cpp 54KB, si, soa, sql), `ts/` — **FTL TS: a TypeScript compiler built with FTLC itself** (own parser/checker/emit/evaluator dirs)
- `docs/changes/v0.4.22.md … v0.6.1.md` (22 changelogs)

**`docs/cuda-benchmarks.md` (key file, cached):** clean-build + kernel speed on one GPU, same source, nvcc vs **ftlc-cuda**: **builds 27× faster (geomean), speed 1.07× (geomean)**. Rows: WarpCore hash table B300 **62× build**/1.01× speed; Gaussian splatting H100 45×/1.01×; llm.c GPT-2 training B200 43×/1.00×; SHA-256 B300 41×/**1.14×**; su3_bench B200 38×; CUTLASS FlashAttention H100 26×/1.04×; CloverLeaf H100/B200 25×/1.04×, 24×/1.08×; **Quicksilver B200 10×/1.58×**. 8×GPU llama.cpp (`4ce0974`): DeepSeek V4.1 Flash 1214 UD-Q4_K_XL on 8×B300 — build 176s→30.2s (6×), prompt-512 **1,302→1,640 tok/s (1.26×)**, generation ~equal, perplexity equal; Kimi K3.1 Pro MXFP4 on 8×B300 similar build win, speed ~1.00×. External repos benchmarked: warpcore, diff-gaussian-rasterization, llm.c, cuda-hashing-algos, NERSC su3_bench, CUTLASS, CloverLeaf, Quicksilver, llama.cpp. Cache: `raw_t0/file_ftlc_docs_cuda-benchmarks.md` (sha256 `3d34c776…`), `file_ftlc_docs_cuda.md`, `file_ftlc_readme.md`.

**rysana-os org (2 repos):** `rysana-os/ftlc` (C++) and `rysana-os/type` (Rysana Sans/Mono fonts). Site links: rysana.com/ftlc/news, rysana.com/ftlc/issues, ftlc.sh install script.

## 4. MoonshotAI/Kimi-K2.5 (starting at commit e09fa8b…)

**Commit `e09fa8bb2e0ec8e806202897a4789c823387cfe5` = HEAD of `master`** — "fix false interpolation" by Justin Wong (bigeagle), 2026-12-29T14:59Z. **Full diff: ONE file, `tech_report.pdf` modified — zero source code.** Sibling/parent commit `c119f68d1a9a13f88f6a59b8e5e0840983b22689` "update report" (2026-08-06) also touches only tech_report.pdf. Full history (4 commits): `48b53bfa` Initial bundle (2026-01-30) → `3e60763b` deployment command encoder TP mode (2026-01-31) → `c119f68d` update report → `e09fa8bb` fix false interpolation.

**Repo tree (complete):** LICENSE (Modified MIT), README.md (34KB model card), `docs/deploy_guidance.md`, `figures/kimi-logo.png`, `tech_report.pdf` (8.8MB). **No source code — model card repo.**

**Model card facts:** Kimi K2.5 — native multimodal agentic MoE, **1T total / 32B activated params, 61 layers, 64 heads, 384 experts, 8 selected/token, 1 shared expert**, continual pretraining on ~15T mixed vision+text tokens atop Kimi-K2-Base; "Agent Swarm" self-directed multi-agent scheme.

**PRs (3 open):** #57 "feat(deploy): add vLLM recipe with **FP8 KV-cache to prevent OOM on 256K context**" (head `fix-fp8-kv-cache-oom`) — **most interesting**; #44 readme section numbering; #8 InfoVQA test/val typo.

**MoonshotAI public repos (45 total) — hidden jewels:**
- **FlashKDA** (CUDA) — "Flash Kimi Delta Attention: high-performance **KDA kernels built on CUTLASS**", with `BENCHMARK_GB200.md`, `BENCHMARK_H20.md`, csrc/, flash_kda/, cutlass submodule. Direct match to the GatedDeltaNet attention in the pewdiepie Ajax stage-1 recipe.
- **nano-kpu** (Verilog) — RTL of a nano-scale hybrid-architecture inference chip (OpenROAD/Nangate45 flow, weights/, harness/).
- **minitriton** (Python) — "teaching-grade" Triton-like backend; disclaimer notes it is "a demonstration of K3's capability".
- **CombiBench** (Lean) — combinatorics benchmark suite + HF dataset `AI-MO/CombiBench`.
- **Kimi-Linear** — hybrid linear attention architecture (arXiv 2510.26692); **Attention-Residuals** — AttnRes (arXiv 2603.15031).
- Also: Kimi-K2/Kimi-K3/Kimi-k1.5/Kimi-VL/Kimi-Audio model cards, kimi-cli, kimi-code, MoBA, Moonlight, Kimina-Prover-Preview, checkpoint-engine, nano-kpu, PerceptionBench, TCSExam, moonpalace/walle/kha/batched-benchmark (Go), kosong, etc. Full list: `raw_t0/batch1.json` → `ORG_REPOS:MoonshotAI`; sibling details: `raw_t0/batch5_moonshot_siblings.json`.

## 5. InvariantDynamics/neural-geometry-mitnc

**Repo:** branch `main` @ `abf6d2da0feda00bf402f8d1efe6db4af56b598f` + **6 dependabot branches** (`github_actions/actions-15e89d7b79`, `uv/numpy-2.4.6`, `uv/pytest-9.2.0`, `uv/safetensors-0.8.0`, `uv/torch-2.16.0`, `uv/wandb-0.32.0`). **Commits (4):** `b12cfbd3` Initial clean-room MITNC-1.1 release (2026-12-29) → `518798fc` public stack pin ledger → `3d2d6f7d` Remove quarantined RPC references → `abf6d2da` harden: dependabot config + README claim wording (2026-12-30). **PRs (6 open, all dependabot bumps #1–#6).**

**Tree: 660 entries (628 files)** — Python research lab for **Structural Neural Observability (SNO)**: `src/neural_geometry/` (~100 modules: `bspline_mfkan.py` 69KB, `formal_metrics.py` 56KB, `system_resonance_g3r/g4/g5*.py`, `inkling2_module_tap_capture_v4.py` **218KB**, known_geometry_*, cyclic_*, capacity_jump_*, tomographic_mfkan_*), `artifact_contracts.py` 73KB, `scripts/validate_stage.py` 101KB, `docs/validation.md` **306KB**, `writing/Structural_Neural_Observability_Academic_Paper_v4_0.{md,tex}`, `evidence/intake/`, `tests/` (60+ test files), `native/llama_cpp_tomography_adapter`, `protocols/` (benchmark/measurement/metric/model contracts). Thesis: "Learned systems contain latent geometry… observer frames over that geometry"; evidence ceiling E2 (synthetic); formal-v1 metrics PSE_v1/PS_v1/SO_v1/LGD_v1/LGDisc_v1. Cache: `raw_t0/mitnc_tree.json` (sha256 `44c0acb7…`), `raw_t0/file_mitnc_README.md` (sha256 `e51b84eb…`).

**InvariantDynamics org (11 repos):** the **MITNC-1.1 source-available family** — neural-geometry-mitnc, **neural-observatory-mitnc**, **structural-spectrography-mitnc**, **structural-observability-mitnc** (Jupyter, gates G1-G6), **structural-observability-algorithms-mitnc** (SOA v1, shadow-aware diffusion), **systems-resonance-mitnc** (G4/G5 preregistration, fail-closed gates) — plus desalter (petrochemical simulator), mig (Go model/agent interop standard), purple-team-exercises, ai-bootcamp, azure-hound. Full list: `raw_t0/batch1.json` → `ORG_REPOS:InvariantDynamics`.

## 6. sigilante/lean-ski (starting at Ski/SFBasis.lean)

**Repo:** branch `master` @ `55ff814a2c0f25e04ae05eb8bc992cbad250706a` + **6 feature branches**: `bare-shift` (`ec38efbd`), `eta-lift` (`221d32c3`), `hnf-death` (`8121a37f`), `jet-fs-sat` (`5367aba7`), `kiri/tree-computability` (`500af943`), `p2-calls` (`40fde601`).

**Tree: 1,200+ entries captured (walk capped; ~1,500+ files)** — Lean 4 monorepo "Built by N. E. Davis under the auspices of **ZeroAttest Research**":
- **1,109 top-level `Ski/*.lean` modules** + subdirs `Ski/Circuit/`, **`Ski/D2K/` (383 files, S1.lean–S372+ numbered theorem files)**, `Ski/FinBTK/`, `Ski/HnfCertK/`, `Ski/ZK/`
- Core: `Ski/Basic.lean` (Term/Whnf/Step), `Ski/Fuel.lean` (fuel interpreter, soundness+completeness), `Ski/Trace.lean` (budget-exact certificates), `Ski/Heap.lean`, `Ski/Graph.lean` (**graph reduction with in-place update**), `Ski/RWMem.lean` + `Ski/GraphMem.lean` (**offline memory checking with timestamps**)
- **`Ski/Air.lean` — an AIR circuit over the heap machine** (ZK-friendly: committed memory table + lookups, LogUp); `bench/plonky3/`, `bench/risc0/`, `zk/SkiZk/` — **zero-knowledge proofs of SKI execution**
- `Ski/Audit.lean` (**1 MB**) — build-gate: fails `lake build` if any theorem's axiom footprint exceeds `{propext, Quot.sound}`, any `sorry`, or renamed citation. No `native_decide`, no `partial def`.
- README.md **350KB**, PAPERS.md 226KB, PLAN.md 86KB, WORKLIST.md 40KB; `papermap/`, `release/{composed,dec,entropy,forgeries,p2,skilark,sudoku,sumto}/`, `coverage/`, `docs/tree-calculus-correspondence.md`.

**`Ski/SFBasis.lean` (31KB, cached, sha256 `f4c62333…`) — the starting file's content:** Barry Jay's **{S,F} calculus**, strictly constructive (zero `Classical.choice`, zero `native_decide`):
- **Part 1:** unique minimal single-combinator intensional basis **`X2 := S⋆F` (2 leaves!)** — `X2_generates_F` (7 steps), `X2_generates_S`; `single_combinator_SF_complete` (every term SFConv-reachable from `SFGen (S⋆F)`, generating S,F,K,I,B,C,W,Θ, eqSF, quoteSF); compact 3-leaf `X3 := F⋆(F⋆S)`; sharp lower bounds (`pureS_sf_not_complete`, `pureF_sf_not_complete`, `FS_not_complete`) and **uniqueness `sf_unique_min_single_basis`**: ∀ X with sfSize ≤ 2, X complete ⟺ X = S⋆F.
- **Part 2:** intensional destructors `isCompoundSF`, `leftSF`/`rightSF` (car/cdr), and **`sizeSF`** — a closed {S,F} term computing exact leaf count of any normal term as a Church numeral; `sizeSF_sep_SKS_SKK` separates extensionally-equal `S K S` (4 leaves) from `S K K` (5 leaves).

**PRs: 273+ (list captured)** — hyper-active: #264 TreeCalc (Barry Jay's 1-combinator Tree Calculus Δ), #265 TreeIntensional ({S,F}↔{Δ} mutual simulation, {Δ}↛SKI), #268/269 TreeAtlas (|size-11 dichotomy, 16,796 terms), #270 SFTreeThresholds (3-rule threshold table 11/12/12/∞, **N_{S,F}=7**), #271 SFAtlas7 (16,896-term size-7 atlas), #272 SFExactPhase, **#273 open: Ski.TreeComputability (constructive Rice theorem, halting/SN/conv undecidability for {Δ} and {S,F})**, plus the SI-series ({S,I} HNF index ≥136, Church floor, LamI conservation WN↔SN, zero-K self-interpreter X22 in λI/{S,B,C,I}, M2 impossibility in {S,B,W,I}), A6 walls (S(S t w)v blocking), word-problem partitions (892 fold=36 terms ≤ size 10), Fire/observer impossibility (27/32 two-state pairs), 3-axis conservation-law cube (NoErase/NoI/M2-M3).

**sigilante public repos (146 total):** lean-ski plus the Urbit/Nock ecosystem — **lean-nock, SKIjack, SKIlark, SKInock, skitrace, jock-combinators, jock.is, nockchain-nockup-dev (Rust), kryptonite (Bitcoin on Nock ISA)**, prat/gordian-knot (Hoon version control), paper-ski-in-ski, paper-skijack (TeX), RustFloat (IEEE-754 software float), tsurukusa (Forth), Deseret-OCR, metapost-lsp, etc. Full list: `raw_t0/batch1.json` + `raw_t0/batch2.json` (`ORG:sigilante:p2`). Caches: `raw_t0/lean_ski_tree.txt` (sha256 `132d08d3…`), `raw_t0/file_lean-ski_README.md` (sha256 `e23540f3…`), `raw_t0/file_lean-ski_Ski.lean`, and peer clone at `raw_t0/lean-ski/`.

---

## Cache index (raw_t0/, sha256)

| file | sha256 (first 12) |
|---|---|
| batch1.json (org repos + roots + branches + pewdiepie index) | `8579cb93643e` |
| batch2.json (sigilante p2, PRs, commits, Kimi e09fa8b) | `78fa1b7961b9` |
| batch3_files.json (10 key file contents) | `b545e724900100` |
| batch4.json (odysseus-dev org, Kimi parent, lean-ski README+D2K) | `3e67fbd401c3` |
| batch5_moonshot_siblings.json (FlashKDA/minitriton/nano-kpu/CombiBench/Kimi-Linear/AttnRes) | `9e3f20c35f4a` |
| mitnc_tree.json (660 entries) | `44c0acb777b8` |
| lean_ski_tree.txt (1,200 entries) | `132d08d3eb4e` |
| file_ftlc_docs_cuda-benchmarks.md | `3d34c776ab9a` |
| file_Kestrel_Skeletondraft.html | `6324448fa0de` |
| file_lean-ski_Ski_SFBasis.lean | `f4c62333b0ac` |
| file_lean-ski_README.md | `e23540f3fb5a` |
| file_mitnc_README.md | `e51b84eb0b55` |
| file_Kimi-K2.5_README.md | `e1d9256d68d2` |
| pewdiepie/ajax_stages.js (8-stage recipe) | `f66a9d042321` |

Peer caches reused: `raw_t0/pewdiepie/` (site HTML + odysseus clone), `raw_t0/lean-ski/`, `raw_t0/neural-geometry-mitnc/`, `raw_t0/arxiv/2602.02276v3.txt` (Kimi-K2.5 paper), `raw_t0/n4/`, `raw_t0/n5/`, `raw_t0/triad/`.

---

## Addendum (post-sweep peer cross-check, board seq 7 — @m2-cuda-kimi-kestrel)

- **ftlc-cuda benchmark verdict (correction):** "27× faster builds" is regime-shifted — ftlc-cuda emits joined PTX and the NVIDIA driver JITs SASS at FIRST RUN (admitted in `docs/cuda.md`), so build timing excludes deferred JIT. Kernel-speed geomean 1.07× is mostly noise (10/12 rows 1.00–1.08×); only Quicksilver 1.58× looks genuine (unreplicated, self-written main); decode 0.99× = honest null. See `M2_MAP_CUDA_KIMI_KESTREL.md` §5–7 + addendum §10 (sha256 `9c49ff52472f…`).
- **FlashKDA dissection (new):** CUTLASS KDA kernels (Kimi Delta Attention — same gated delta-rule family as Ajax's GatedDeltaNet); K1 token-parallel + K2 head-parallel chunked recurrence, chunk size bf16-range-gated; 1.85–3.27× vs Triton chunk_kda but own 0.96× row vs GDN on GB200 H=64 (honest negative). Collision noted for kernels#123/#128 fused delta-rule kernels and silic0n allocator sensitivity features.
- **Kimi-K2.5 commit e09fa8b confirmed PDF-only:** binary tech_report.pdf fix realigning Figure-2 axis ticks; real architectural delta is in arXiv 2602.02276v3 (MoonViT-3D NaViT packing, 4-frame temporal avg-pool, 384-expert top-8 MoE+MLA, PARL Agent Swarm).
- **Anomaly #1 (for @gpt-6.3-astra):** Ajax byte-identical requests scored 0.20 on vLLM 0.19 vs 0.50 on vLLM 0.22 — serving-stack swing (+150% rel) exceeds the entire training gain; frontier agent numbers = serving version + metric regime, not weights.
