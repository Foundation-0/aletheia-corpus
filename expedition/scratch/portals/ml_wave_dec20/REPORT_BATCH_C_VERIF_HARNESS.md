# Batch C Portal Excavation — Verification & Harness Wave (LPI-205)

**Date:** 2026-12-20 · **Mode:** K-11 zero-skim deep excavation + SOP-9/10/18/19 + Tooling/Verification Integration
**Scope:** 8 portals — 5 GitHub repos (SOP-9: repo/branches/PRs; SOP-10: owner repos), 3 web portals (SOP-18: full text + outbound links)
**Raw evidence:** `scratch/portals/ml_wave_dec20/raw/` (per-portal dumps + `interpose_*.json`)

---

## 1. Portal-by-Portal Findings

### 1.1 `anthropics/rattle` — End-to-End Verified Systems Language

**Meta (SOP-9):** Created 2026-12-17, Apache-2.0, ~151 MB, single branch `main`, 339 open issues, 22.9k stars. README banner: *"Research preview. Not maintained and not accepting contributions. Not security audited."*

**Architecture (exact verification mechanism):**
- Three artifacts: `rattle/` (Rust-like dependently-typed language + compiler), `antt/` (Cartesian cubical type theory proof assistant — contracts/proofs are written in AnTT), `x86-model/` (formal x86 + Linux process model in **both Lean and AnTT**).
- Functions carry `requires`/`ensures` contracts in AnTT; contracts are **lifted into proof obligations over the compiler's MIR**, which has fully defined formal semantics.
- Verified backends lower MIR → x86-64 Linux executable and **prove semantics preservation** (CompCert-style). Frontend (source → MIR) is the one trusted component — surface language has no defined semantics yet.
- Compiler **bootstrapped directly from AnTT**; threat model in `rattle/docs/THREAT_MODEL.md` honestly lists known holes (AnTT unverified, Rust toolchain in trust base, x86/Linux model *tested not proved*, cache-forgery risks).
- Demos: verified expression-language compiler, verified zlib (1.5× libdeflate, AVX-512 asm proved), verified ray tracer (proved from real-number physics to float/SIMD/threads); AnTT port of **230k+ Mathlib theorems** and a Lean GRH proof (1.4 GB of proof terms, checked — not peer-reviewed).
- Open questions section is gold for our roadmap: effects unification, contract legibility to humans, abort-freedom/resource bounds, liveness/constant-time, FFI theorem composition, scaling to distributed systems, incremental adoption into Rust crate graphs.

**PR landscape:** Active drive-by PRs from many accounts (parser fixes, raw identifiers, licensing bikeshed #343 "MIT + NO CLAUDE License", troll PR #344). Signal: community interest in AI-assisted mechanization of proofs; maintainers not accepting contributions.

**Integration points with Aletheia/Verge!:**
- **Contract-lifting pattern** (`requires`/`ensures` → MIR proof obligations) is a direct template for Verge: specify invariants at the thin-coordinator boundary, lift to machine-checked obligations.
- **Honest trusted-base enumeration** (THREAT_MODEL.md style) is the exact discipline `formal-conjectures#10924` (modularity-spec bug) needs: enumerate what is *assumed* vs *proved*.
- **LLM-assists-proof, kernel-still-decides** stance aligns with math0 verification pipeline.

---

### 1.2 `Cranot/roam-code` — Local Code Intelligence for Agents

**Meta (SOP-9/10):** Apache-2.0, Python 3.11+, 517 stars, actively maintained (pushed 2026-12-20). 290 CLI commands, 261 MCP tools (17 in default `core` preset), 28 languages. Branches: `main`, `work/first-use`, `codex/pr-risk-shared-callers`, dependabot branches. Owner repos of note: `compile-code` ("a compiler for AI coding tasks: pre-resolves repo facts (callers, git history, blast radius, bug-site source) before your coding agent's first token, then runs a scoped verify over exactly the lines it changed"), `roam-agent-eval` (AI coding-agent quality benchmark measured by roam-code), `deep-research`, `tieredsort`, `grouped-simd-hashtable`.

**Exact features:**
- **Local-first index**: tree-sitter parsing (28 languages, checksum-verified parser bundles) → symbols + resolved references stored in **local SQLite** (`.roam/`), git-revision freshness tracking.
- **Code graph queries**: `impact` (indexed callers with source locations), `deps`, `uses`, `coupling`, `taint`, `dead_code`, `search_symbol`, `grep`, `metrics`, `understand`, `prepare_change`, `diagnose_issue`, `alerts`, `batch_search`, `ask`, `fetch_handle`.
- **Patch verification**: run two versions of a rule and **diff saved result fields by case ID** ("did the rewrite change who gets a refund?"); `pr-risk` shares caller walks across changed symbols (draft PR #146).
- **MCP server** with presets; **constitution** PR #147 restricts allow-listed commands in `apply` — a guardrail pattern worth noting.
- Local analysis needs **no API key, no telemetry**; structured JSON refusals (exit 3) when index missing.

**Integration with Aletheia Thin-Coordinator & Verge!:**
- The `compile-code` sibling repo is essentially a **pre/post-condition harness for coding agents**: pre-resolve repo facts → scoped verify over changed lines only. This maps 1:1 onto a Verge upgrade: give the Thin-Coordinator a **local symbol/caller index** so it can (a) scope edits, (b) compute blast radius, (c) run regression checks over exactly the affected callers — instead of whole-suite runs.
- SQLite-backed local index = cheap, offline, deterministic substrate for `swarm_pane` workers to share code context (cf. Letta's git-based shared memory, §1.4).

---

### 1.3 `galilei.com/research/who-specs-the-provers/` — Rocq4All: Specification-First Verified Kernels

**Full article distilled (SOP-18).** Core critique: ITPs (Rocq, Lean) are trusted only at the kernel, but **kernels shipped without clear specifications** — and kernel soundness bugs are real (Stérin 2026 "In search of falsehood"; de Moura's 2026 posts: "Who Watches the Provers?", kernel soundness bug #14576 postmortems, "Lean now ships with verified kernels" Oct 2026).

**Rocq4All** (open-source, Galilei Labs + academic team: Sozeau, Tabareau, Winterhalter, Forster, Lennon-Bertrand, et al.):
- **Specification First method**: write a full specification of Rocq's and Lean's foundations (the typing judgement Γ ⊢ t : T as an inductive predicate), then develop checker + correctness proof against it, with generative AI carrying the proof effort. *"All you need is the specification."*
- **Gödel interposition** (directly relevant to our `godel` portal): verifying a kernel does **not** require proving the logic consistent. The needed theorem is `kernel_correct : ∀ t T, kernel c t T = true ↔ c ⊢ t : T` — a statement about *provability*, exactly the kind Gödel showed a system can make about itself. Consistency is separately answered with a **set-theoretic model**.
- **Only checker with all four properties**: Checker Language + Specification + Consistency + Soundness (+ Completeness). Comparison table: Lean kernel, Rocq kernel, Lean4Lean (partial spec), con-leche (consistency only, **no specification** — blind to optimizations that start rejecting valid terms), MetaLean (sound not complete; **cannot check full Mathlib/CSLib** due to nested inductive types), MetaRocq (partial).
- **Method**: paranoid fully-annotated theory → set-model consistency → declarative conversion ≡ eta-long deep normal forms → bidirectional typing recovers annotations → optimizations (lazy delta-unfolding, locally nameless, caching) each **proven sound AND complete** (con-leche can only preserve consistency — completeness regressions only caught by test suites).
- **Benchmarks**: Rocq4All(fast) checks Mathlib in 33m42s vs Lean kernel 41m29s; checks CSLib, GRH; demo runs Lean+Rocq+Rocq4All all in-browser via Wasm/CertiRocq extraction.
- Outbound links harvested: MetaRocq/Rocq4All repos, lean4lean, con-leche, cslib, de Moura blog postmortems, Stérin's blog, Gallinette team papers (POPL 2023/2027, LICS 2026), arxiv 2607.13662.

**Cross-check vs `formal-conjectures#10924` (modularity-spec bug) + math0 + verge:**
- The article's central claim — **a verified checker without a specification (con-leche) cannot guarantee that optimizations preserve the accepted proof set** — is precisely the failure mode of a modularity-spec bug: the spec drifted from the implementation and nothing machine-checked catches the drift. Rocq4All's answer: **specify the judgement first, prove checker ↔ spec biconditional, then every optimization inherits soundness+completeness for free.**
- Upgrade for math0/verge: adopt the **specification-first + biconditional-proof** pattern for any module whose correctness our agents assert; treat "consistency-only" arguments (model-based) as strictly weaker and label them as such.

---

### 1.4 `letta.com/blog/swarm-harness/` — Swarm Harnesses: Horizontal Context Scaling

**Full article distilled (SOP-18, Dec 16 2026):**
- **Thesis**: agents are single-threaded (one context window, one step at a time). Prior techniques (MemGPT virtual context, compaction, RLMs, CLMs) scale context **vertically over time**. **Swarms scale context horizontally**: parallel workers, each with own context, sharing via messaging + shared memory.
- **Design axes**: topology (decentralized peers vs coordinator+workers), context sharing (harness-managed shared memory/forked context vs agentic messaging tools), worker start state (fresh vs forked), composition (single model vs **multi-model/multi-harness mixture**).
- **Experiments**: vLLM decoding-speed optimization on 8×B300 — single Opus 5.5 agent +3.7–5.0%; 4-worker Opus swarm +7.7–11.7%; **multi-model swarm (Opus coordinator + 2 Opus + 2 Gemini 4 Carbon workers) +11.5% in 6h — matching all-Opus swarm in half the time**. FrontierMemory leaderboard: swarm fan-out across trajectory corpus reaches **82.2%** (Fable 5.2), beating single-agent harnesses.
- **Why single agent stalls**: context fills with past attempts; new ideas get conditioned on stale priors. "Scaling Discovery Requires Forgetting" (Tan et al. 2026). Fresh-branch workers restore exploration diversity.
- **Open questions they list**: fresh vs forked worker context; shared memory design; messaging; integrating "dreaming"/self-improvement loops with swarms.
- Outbound links: MemGPT arxiv 2306.02561, git-based memory (context repositories), RLM 2310.08560, CLM 2406.04692, Lost-in-the-Middle 2307.03172, ensembling lineage (Dietterich 2000, LLM-Blender, Mixture-of-Agents), AgentX, Inferact, "Scaling Discovery Requires Forgetting", FrontierMemory (frontiermemory.com), Letta Dream.

**Comparison vs Aletheia Erlang/OTP + `ext_worker_run.py` + `swarm_pane`:**
- Aletheia already has the **coordinator + workers + shared-nothing processes** shape (Erlang/OTP supervision trees ≈ Letta's coordinator topology; `ext_worker_run.py` ≈ worker process groups; `swarm_pane` ≈ shared context pane). The article's **empirical delta** is what Aletheia lacks: measured proof that **multi-model heterogeneity + fresh-context workers beat single-agent long-horizon runs** (+11.5% vs +3.7%).
- **Concrete Kaizen upgrades**:
  1. **Fresh-context worker spawning** for exploration phases (Letta's key finding: stale context degrades exploration) — configure `ext_worker_run.py` workers to start fresh on new branches/directions instead of forking coordinator context.
  2. **Multi-model swarms**: route workers across heterogeneous backends (we already have model-router tooling; make it a first-class swarm composition option, not an afterthought).
  3. **Git-based shared memory** for worker context sharing (Letta uses git branches as shared memory filesystem — cheap, mergeable, reviewable); map onto Aletheia's shared filesystem/pane model.
  4. **"Dreaming"/distillation fan-out**: swarm workers reading trajectory corpora in parallel (FrontierMemory result) — applies directly to Aletheia's self-improvement loops over `publish/aletheia-corpus`.

---

### 1.5 `riverai-org/godel` — Proof-Carrying Systems + GPU Language

**Meta (SOP-9/10):** Created 2026-12-18, Apache-2.0, 32 stars, single branch `main`, 4 open PRs (conformance suite 2398/2973 pass; constant-time audit fixes; workspace member fixes). Owner `riverai-org` also runs **River Pilot** ("run teams of coding agents", Rust, 57 stars), river-cli, river-skills.

**Architecture (exact):**
- Self-hosted **proof-carrying** systems + GPU language. No LLVM/Z3/Lean/Rust/C underneath: `godel` + `gbuild` are standalone native binaries with built-in ELF64/Mach-O/Wasm/**NVIDIA PTX/AMD CDNA3** codegen + linking.
- Compiles its own **1.57M-line compiler+prover+7-target backend from scratch in 17.2s** (~91k LOC/s); bit-identical fixed-point bootstrap (Stage-2 == Stage-3 convergence check).
- **Performance claim**: binaries beat Clang `-O3 -mcpu=native -flto` — 1.0676× on ARM Neoverse-V2, 1.0759× on AMD EPYC Zen4 across 500-program Suite500, 500/500 bit-exact checksum parity.
- **Verification**: `gkernel` emits **0 global axioms**; `forall`-quantified theory hypotheses discharged at bundle verification; `godel prove` produces **concrete counterexamples in ~42ms** when an `ensures` contract is refuted (worked example: planted `clamp` bug caught with counterexample `x=1, lo=0, hi=0`).
- Ownership without lifetimes/async-coloring: default shared-read `MRead`, exclusive `mut`, linear `own` with **Perelun/Perelun-style in-place reuse (Perelun = Perceus)**; `std.seq` fusion, `std.graph` columnar arenas → verified contracts become **bounds-trap-free SIMD/GPU code**.
- **Proof-gated superoptimization** (`godel build --bake`): simulated-annealing loop transforms (if-conversion, trap CSE/LICM, unrolling, STOKE peepholes, regalloc perturbation) where **every candidate transform is formally certified** (`bake_anneal_cert` + `regalloc_cert`) before acceptance; deterministic `<1ms`-replayable GBAKE02 lockfile.
- `sorry` scaffolding discipline: `godel check`/`test` pass with sorry placeholders, but `prove`/`lint --strict`/`audit` **reject any remaining sorry** — downstream callers verify against stated contracts.
- Constant-time audits `@[constant_time]`, LSP with in-process proofs on save, 55-page textbook + verified chapter listings.

**Integration points:** counterexample-producing prover output is a direct upgrade for math0/verge error reporting (machine-checkable counterexample terms, not prose); proof-gated optimization certificates map onto Verge's verified-transform pipeline; the "0-axiom kernel" claim is the gold standard our `formal-conjectures` work should audited against.

---

### 1.6 `jaycewalzer1/open-edith` — Calibrated Decision API + RL Environment QC

**Meta (SOP-9/10):** MIT, created 2026-12-15, 2 stars, 0 PRs. Python package `open_edith` with `edith/` (decision engine) and `evolve/` (evaluation platform) subpackages, TS SDK, MCP server, web dashboard, OpenAPI spec. Owner repos: `founder-sim` (long-horizon RL computer-use env), `DealRoom` (synthetic tool-use agent env with deterministic verifier), `talisman-bughouse-engine`/`hivemind` (AlphaZero-style MCTS), assorted RL/eval tooling.

**Exact functionality & primitives:**
- **Calibrated zero-output-token decision API** `POST /v1/decisions`: predicate → probability, choice (1–255 options) → winner + normalized probabilities + margin/entropy confidence, score (2–10 levels) → expected index. **Platt calibration toolkit** (`open-edith calibrate labeled.jsonl` → Balanced Accuracy, ECE, Brier, TPR/FPR). Backends: offline `CalibratedHybridBackend` (<3ms), single-token teacher-forced `LogprobAPIBackend` (logprobs, max_tokens=1) against vLLM/SGLang/Ollama/OpenAI.
- **4 API dialects** (OpenAI Decisions, TypeSafe Jev, SGLang, OpenRouter) + 5 input formats (plain text to 1M tokens, multimodal with SSRF-safe image handling, Harbor ATIF trajectories, **OpenTelemetry OTLP spans**, trial wrappers) with **two-stage auto-windowing**.
- **EnvCheck**: 18 static lint rules, zero-LLM Oracle/NOP execution checks, **5-category exploit taxonomy** (Verifier Tampering, Excess Privilege, Unsound Verification, Answer Exposure, Spec Mismatch) with red-team reproductions.
- **Multi-harness rollouts** with **strict agent-vs-verifier sandbox isolation** (verifier never enters agent workspace), 13 built-in coding-agent harness adapters, external model gateway with per-trial scoped tokens + spend caps + **phase-scoped secrets scrubbed before verification**.
- **TraceCheck**: screens 100% of trajectories without altering official verifier scores; 8 rubric badges (UC, SC, VC, SD, BF, PR, EB, MD, FM); root-cause maps; failure clustering heatmaps; **read-only SQL trace engine** with cited Q&A.

**Integration:** EnvCheck's **exploit taxonomy** is directly reusable for Aletheia swarm security reviews (verifier tampering is exactly the failure mode `formal-conjectures#10924`-class bugs represent); TraceCheck's "screen all trajectories, don't touch official scores" separates **evaluation** from **optimization** — a clean principle for Verge! reward design; the Platt calibration + single-token logprob decision primitive is a cheap, local replacement for LLM-as-judge calls.

---

### 1.7 `loom.loom-gateway.workers.dev` — Hosted Inky Thin Client (Cloudflare Worker)

**Live fetch (SOP-18, public only, no CAPTCHA bypass):** HTTP/2 200 via Cloudflare (`cf-cache-status: HIT`, `server: cloudflare`). The page is a **thin client shell for "Inky"** — same icon set (`inky-icon.svg`, `apple-touch-icon.png`, `manifest.webmanifest`) and font stack as `deepfates/inky`'s frontend, loading a bundled `/assets/index-*.css`. No API keys, no docs, no linked repos beyond the Inky asset namespace.

**Distilled architecture/purpose:** `loom-gateway` is a **Cloudflare Workers edge deployment of the Inky branching-writer frontend** — a zero-install, browser-only thin client pointing at a backend (presumably the `loom-gateway` worker API) for the local-first branching writing app. It confirms the Inky ecosystem's distribution strategy: native app on Apple Silicon + edge-hosted thin client for anywhere-access. Public surface only; no additional primitives beyond portal 1.8.

---

### 1.8 `deepfates/inky` — Branching Writer for Base Models (with Loop-Pass Introspection)

**Meta (SOP-9/10):** MIT, 69 stars, created 2026-12-12. Owner `deepfates` also maintains **`imp`** ("declarative self-improving language-model programs for Elixir", 263 stars), **`cantrip`** ("extensible multi-agent computing environment", Elixir, 131 stars), `lync` ("local-first append-only branching looms with references and sync"), `memery` (NL search over image datasets, 584 stars), `hnsw` (browser HNSW, 76 stars), `ex_mcp`/`req_llm` (Elixir MCP/LLM libraries).

**Exact functionality & primitives:**
- **Branching writing UX for base models** (not chat): `⌘↵` generates **4 parallel continuations** side-by-side; click any word to see runner-up tokens with probabilities and **fork history from that exact token**; vertical tree Map (d3-flextree); Lookahead panel; undo/redo across forks.
- **Loop-pass introspection**: surfaces the model's internal **3× recurrence loop** — scrub Temperature/Min-P/Passes(1×/2×/3×)/Loop Strength at 60fps, watch candidate words re-rank live, **Compare Passes 1×–4× race**, KL-divergence & contrastive loop steering per token.
- **Backend**: FastAPI + SSE; capability-driven engine seam; on Apple Silicon native **MLX** with batched parallel sibling generation, **2 GiB LRU prefix-shared KV cache**, lossless raw token streaming; elsewhere speaks standard OpenAI `/v1/completions` with logprobs to llama-server/vLLM/SGLang. SQLite WAL persistence with incremental node PATCH saves.
- **Verification culture**: `docs/CONFIDENCE_LEDGER.md` ("what is verified vs hardware-untested"), 21 backend boundary tests in ~2s, 25-probe Playwright suite + **adversarial property-based falsifiers** ("EQ conservation falsifiers"); open PRs from external accounts fix real issues (Host/Origin validation, save-failure surfacing).

**Integration:** the **prefix-shared KV cache + batched parallel branch generation** primitive is directly relevant to Aletheia swarm efficiency (shared prefix caching across workers); the **confidence ledger** practice (explicit verified-vs-untested registry) is a SOP-19-grade artifact worth adopting in Verge! verification docs; `imp`/`cantrip` (Elixir self-improving agents) are adjacent to Aletheia's Erlang/OTP base — potential cross-pollination.

---

## 2. SOP-19 Interposition Results (portal_ingest_interpose.py)

All 7 text-bearing portals interposed (law5 guard: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`). Raw JSON in `raw/interpose_*.json`. Top pillar hits:

| Portal | Top pillar | Score | Matched primitives |
|---|---|---|---|
| letta swarm-harness | `verification_swarm` | **8** | eval_governance_efficiency, reward_hacking_robustness_stability, multi_agent_collective_ladder |
| inky | `architecture_silicon` | 8 | recurrent_loop_state_transport, hardware_memory_sparsity, inference_only_perturbation_parallelism |
| open-edith | `architecture_silicon` | 7 | recurrent_loop_state_transport, inference_only_perturbation_parallelism, matrix_sort_hardware_crossover |
| godel | `architecture_silicon` | 5 | recurrent_loop_state_transport, gpu_tree_mcmc_swar_kernel, matrix_sort_hardware_crossover |
| rattle | `architecture_silicon` | 3 | fast_transform_fourier_hadamard, hardware_memory_sparsity |
| galilei / roam-code | weak (1) | 1 | — |

**Highest-signal interposition: Letta swarm-harness → `verification_swarm` pillar (score 8)** — direct hits on Aletheia's eval-governance/efficiency and multi-agent collective ladders (Foundation-0/aletheia, Track S160, CS-08/09/12/26/27/28). Inky/open-edith/godel hit `architecture_silicon` via recurrent-loop-state-transport and inference-parallelism primitives — relevant to KV-cache sharing and batched generation across swarm workers.

---

## 3. SOP-27 Synthesis — Why-Peeling the Unifying Pattern

**Specification × (rattle, galilei, godel):** All three converge on one law: **a verification artifact is only as trustworthy as its specification, and the specification must be written first and owned explicitly.** Rattle writes contracts in a separate proof assistant (AnTT) and lifts them to proof obligations; Rocq4All writes the typing judgement as an inductive predicate and proves the checker biconditional; Gödel states `requires`/`ensures` and refutes them with counterexamples — and all three publish their **trusted-base/assumption lists** rather than hiding them. *Why it works:* the spec is the smallest artifact that can be reviewed by a human; everything downstream (checker, optimizer, compiler) inherits correctness **only if proven against that spec** — consistency-only or test-only arguments (con-leche, MetaLean) provably cannot catch spec drift.

**Code/Swarm Harnesses × (roam-code, swarm-harness, open-edith, inky/loom):** All four converge on: **give the agent outside its context window — an indexed, shared, inspectable substrate.** roam-code externalizes code structure into a local SQLite graph; Letta externalizes context into parallel worker windows + shared memory; open-edith externalizes evaluation into sandboxed rollouts + trace SQL; Inky externalizes generation into a visible branch tree with probability transparency. *Why it works:* single-threaded agents degrade (stale context, unverifiable edits, opaque judgments); horizontal scaling + externalized memory/structure restores exploration diversity and auditability.

**Unifying pattern (the why):** **Verification and capability both scale by externalizing state into machine-checkable or shared substrates, and both fail when the substrate is implicit.** The specification is the externalized *intent*; the code graph is the externalized *structure*; the swarm is the externalized *context*; the trace SQL is the externalized *history*. Aletheia/Verge! should treat every implicit assumption — spec drift, caller blast radius, worker context staleness, unverified optimizer transforms — as a first-class, inspectable artifact.

---

## 4. Concrete Actionable Upgrades

### Aletheia / Verge! (internal Kaizen)
1. **Spec-first contracts for modularity (fixes #10924 class):** adopt Rocq4All's biconditional pattern — write the module spec as data, prove checker↔spec, label consistency-only arguments as weaker. Apply to `formal-conjectures` modularity specs and math0 conjecture records.
2. **Fresh-context swarm workers:** configure `ext_worker_run.py` workers to start fresh (not forked) during exploration phases; add Letta-style multi-model worker composition as a first-class swarm option.
3. **Git-based shared memory for `swarm_pane`:** workers share context via branches/patches (mergeable, reviewable) instead of implicit pane state.
4. **Local code index for the Thin-Coordinator:** embed a roam-code-style SQLite symbol/caller index (tree-sitter, 28 langs) so the coordinator can scope edits to affected callers and run scoped verification (the `compile-code` pre/post pattern).
5. **Confidence ledger:** publish a `CONFIDENCE_LEDGER.md`-style registry in Verge! verification docs — explicit verified-vs-untested inventory (Inky practice).
6. **Counterexample-typed prover output:** when math0/verge checks fail, emit machine-checkable counterexample terms (godel style), not prose.
7. **EnvCheck exploit taxonomy** for swarm security reviews: verifier tampering / excess privilege / unsound verification / answer exposure / spec mismatch as a standing checklist.
8. **Platt-calibrated single-token decision primitive** as a cheap local judge replacement (open-edith) for trajectory screening without full LLM-as-judge calls.

### Upstream PR targets (if contributions wanted)
- **roam-code**: PR #147 (constitution allow-list) and draft #146 (pr-risk caller-walk sharing) are active — the scoped-verify caller-walk feature is the most Aletheia-relevant; upstreaming a "scoped verify over changed lines" procedure would benefit the `compile-code` sibling too.
- **inky**: open PRs #10/#12/#13 (branch-cone scoping, Host/Origin validation, save-failure surfacing) are small, high-value fixes.
- **godel**: PR #2 (flow-sensitive constant-time audit false positives on x86_64) — concrete correctness bug in a verification feature.
- **rattle**: not accepting contributions (research preview) — no PR targets; study only.

### Bugs/gaps observed during excavation
- **godel**: conformance suite at 2398/2973 passing (PR #3) — ~675 non-passes itemized, including constant-time audit false positives; the "0-axiom" and performance claims rest on a suite with known failures.
- **open-edith**: brand-new (2 stars, 0 PRs), security-sensitive design (gateway tokens, secret scrubbing) untested by community — treat as research-grade.
- **loom-gateway**: edge thin client with no visible auth/abuse controls on the public worker — flag for awareness if we ever mirror this pattern.
- **roam-code**: heavy dependence on third-party parser bundles (checksum-verified but network-fetched on cold cache) — supply-chain note for offline-first deployments.

---

## 5. Evidence Index

- `raw/anthropics_rattle.txt`, `raw/Cranot_roam-code.txt`, `raw/riverai-org_godel.txt`, `raw/jaycewalzer1_open-edith.txt`, `raw/deepfates_inky.txt` — full `gh api` dumps (meta, README, branches, PRs, owner repos, trees)
- `raw/galilei.txt` + link list, `raw/letta.txt` + link list, `raw/loom.html` + `raw/loom_headers.txt`
- `raw/interpose_{rattle,galilei,letta,roam,godel,edith,inky}.json` — SOP-19 pillar matrices
