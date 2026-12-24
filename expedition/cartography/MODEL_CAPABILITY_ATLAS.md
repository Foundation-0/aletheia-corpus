# Independent Model Capability Atlas
## Public Benchmarks (2026-12-19 freshness audit) + In-House Empirical Telemetry

**As of:** 2026-12-20 (UTC-window receipts on disk are 2026-12-19/20).
**Scope:** 20 active fleet entries (18 requested slugs; the `deepseek-v4.1-flash-1214` family is expanded to its 3 CLI rails because each is a distinct Pareto-DB entry).
**Companion machine-readable file:** `data/model_empirical_profiles.json` (schema `expedition.model_empirical_profiles.v1`, 20 models, 147 cited public datapoints, 122 explicit `NO_PUBLIC_BENCHMARK_FOUND` board markers, 20/20 flagged `needs_calibration`).

### Honesty contract (read first)

1. **Zero guessing.** In-house numbers come only from files actually read on disk: `~/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json`, `scratch/CLI_PRICING_MASTER_MATRIX.md`, `scratch/lpi173_blitz/`, `scratch/lpi178_pingpong/`, `scratch/portal_watch/`, `verification/AUDIT_LOG.md`, `verification/reports/`. Counts are directory/receipt counts. `null` in the JSON means no evidence on disk.
2. **Receipt-based, not fresh replays.** This atlas did NOT re-run Lean 4.36.0, `leanchecker --fresh`, or `3x R4` Python. Every Lean theorem/kernel claim below is a *recorded receipt*, exactly as `AUDIT-LPI176` itself says ("verification of the mathematics is receipt-based; no fresh Lean replay was performed in this aggregation").
3. **Public numbers are third-party claims, not our measurements.** Each carries a publisher and URL. `measured` and `estimated` are kept distinct; **no number was invented or extrapolated**. Where brand-new models lack published results, the exact token `NO_PUBLIC_BENCHMARK_FOUND` is used.
4. **Aggregator disagreement is preserved, not averaged.** Artificial Analysis Intelligence Index v5.0.2, v5.1, and the live leaderboard disagree by 3–5 points on the same model; GPQA Diamond differs between Epoch AI and Vals AI runs. Version drift is reported as a finding, not smoothed over.
5. **This document is self-referential in one place:** the Hermes runtime model for this task is `hermes/tencent-hy4`. Its in-house audit record is independent (AUDIT_LOG rows), but its capability rating is not a self-evaluation.

### Source registry (public)

| Key | Publisher / source | URL |
|---|---|---|
| S1 | BenchLeader — GPT-6.3 Astra | https://www.benchleader.com/models/gpt-6-3-astra |
| S2 | BenchLeader — FrontierMath Erdős board | https://www.benchleader.com/benchmarks/frontiermath_erdos |
| S3 | Artificial Analysis — Mistral 5 Flash & Nano launch | https://artificialanalysis.ai/articles/mistral-5-flash-and-nano |
| S4 | Artificial Analysis — Intelligence Index v5.1 | https://artificialanalysis.ai/articles/artificial-analysis-intelligence-index-v5-1 |
| S5 | Artificial Analysis — live LLM leaderboard | https://artificialanalysis.ai/leaderboards/models |
| S6 | Benchmark Almanac — AA Intelligence Index v5 | https://www.benchmarkalmanac.com/benchmarks/artificial-analysis-intelligence-index/ |
| S7 | The Index of AI — AA Intelligence Index v5.0.2 | https://theindexofai.com/benchmark/aa-intelligence-index |
| S8 | Benchgap — Claude Fable 5.2 | https://benchgap.net/model/claude-fable-5-2 |
| S9 | LLM Leaders — Claude Fable 5.2 | https://llmleaders.win/models/claude-fable-5-2 |
| S10 | Benchgap — SWE-bench Pro | https://benchgap.net/b/swe-bench-pro/current |
| S11 | Benchgap — HLE | https://benchgap.net/b/hle/current |
| S12 | BenchLeader — benchmarks index | https://www.benchleader.com/benchmarks |
| S13 | Benchmark Almanac — Autoform-Hard | https://www.benchmarkalmanac.com/benchmarks/autoform-hard/ |
| S14 | LLMLearner — ProofBench v1.1 (Lean 4) | https://llmlearner.com/rankings/vals-proofbench-v1-1 |
| S15 | BenchLeader — Mistral 5 Flash | https://www.benchleader.com/models/mistral-5-flash |
| S16 | Benchmark Almanac — Claude Opus 5.5 | https://www.benchmarkalmanac.com/models/claude-opus-5-5/ |
| S17 | Scale Labs — HLE-Diamond | https://labs.scale.com/leaderboard/hle-diamond |
| S18 | Benchmark Almanac — LiveBench 2.0 | https://www.benchmarkalmanac.com/benchmarks/livebench-2-0/ |
| S19 | FrontierMiningAI/ai-benchmarks — gemini-4-neon | https://github.com/FrontierMiningAI/ai-benchmarks/blob/main/models/gemini-4-neon.md |
| S20 | AllBenched — Gemini 4 Neon Extra High | https://www.allbenched.com/models/gemini-4-neon-xhigh |
| S21 | Benchmark Almanac — FrontierMath Erdős | https://www.benchmarkalmanac.com/benchmarks/frontiermath-erdos/ |
| S22 | LLMBenchmark — Qwen4 Max | https://llmbenchmark.ai/models/qwen4-max |
| S23 | MungoMash — frontier benchmark scores | https://mungomash.com/ai/benchmarks/ |
| S24 | Artificial Analysis — Amazon Ergo page | https://artificialanalysis.ai/models/amazon-ergo/ |
| S25 | LLMBenchmark — GLM 5.3 | https://llmbenchmark.ai/models/glm-5-3 |
| S26 | Benchgap — GPT-6.2 Sol | https://benchgap.net/model/gpt-6-2-sol |
| S27 | Benchmark Almanac — GPT-6.2 Sol | https://www.benchmarkalmanac.com/models/gpt-6-2-sol/ |
| S28 | LLMBenchmark — Terra vs Sol | https://llmbenchmark.ai/compare/gpt-6-1-terra-vs-gpt-6-2-sol |
| S29 | Vals AI — benchmark suite | https://www.vals.ai/home |
| S30 | Benchgap — Claude Sonnet 5.5 | https://benchgap.net/model/claude-sonnet-5-5 |
| S31 | Benchgap — DeepSWE | https://benchgap.net/b/deepswe/current |
| S32 | LLMs Ranked — Mistral Large 4 | https://llmsranked.com/models/mistral-large-4/ |
| S33 | BenchLM — HiL-Bench | https://benchlm.ai/benchmarks/scale-hil |
| S34 | Benchgap — LiveCodeBench v6 | https://benchgap.net/b/livecodebench-v6/current |
| S35 | Benchgap — leaderboard hub (Terminal-Bench 4.1) | https://benchgap.net/ |
| S36 | DeepSeek API Docs — change log (1214 vendor scores) | https://api-docs.deepseek.com/updates/ |
| S37 | LLMBenchmark — DeepSeek V4.1 Flash 1214 | https://llmbenchmark.ai/models/deepseek-v4-1-flash-1214 |
| S38 | VentureBeat — Mistral 5 launch | https://venturebeat.com/technology/mistral-5-surprises-with-nano-and-flash-models-that-outperform-its-prior-flagship-at-1-11-to-2-5-the-size-and-nano-runs-on-a-single-gpu |
| S39 | OpenRouter — rankings | https://openrouter.ai/rankings |
| S40 | Tom's Hardware — Mistral 5 Nano/Flash | https://www.tomshardware.com/tech-industry/artificial-intelligence/mistral-5-flash-vies-for-the-crown-as-top-open-ai-model-outside-china-with-nvidias-help-smaller-95b-nano-fits-on-a-single-h100-and-beats-mistrals-own-1t-flagship |
| S41 | dev.to — Mistral 5 Nano/Flash coding-agent detail | https://dev.to/axrisi/mistral-ai-5-nano-and-flash-95b-cyber-efficiency-coding-gaps-and-the-1b-license-4ggm |
| S42 | LLMBenchmark — GLM 5.3 Flash | https://llmbenchmark.ai/models/glm-5-3-flash |
| S43 | LLMBenchmark — GLM 5.3 Flash vs Muse Ember 1.1 | https://llmbenchmark.ai/compare/glm-5-3-flash-vs-meta-muse-ember-1-1 |
| S44 | BenchLeader — Muse Ember 1.1 | https://www.benchleader.com/models/muse-ember-1-1 |
| S45 | Benchgap — Muse Ember 1.1 | https://benchgap.net/model/muse-ember-1-1 |
| S46 | Benchmark Almanac — PutnamBench | https://www.benchmarkalmanac.com/benchmarks/putnambench/ |
| S47 | Benchmark Almanac — math benchmark categories | https://www.benchmarkalmanac.com/categories/math/ |
| S48 | Benchgap — AA Intelligence Index | https://benchgap.net/b/artificialanalysis/current |
| S49 | BenchLeader — benchmarks.csv | https://www.benchleader.com/data/benchmarks.csv |
| S50 | LLM Leaderboard 2026 | https://llmleaderboard.com/ |
| S51 | Benchgap — HLE-Verified | https://benchgap.net/b/hleverified/current |

---

## Live Blinded Calibration + Dec 19–20 Production Scorecard (Empirically Verified)

**Added:** 2026-12-20. **Sources:** `data/calibration_results.jsonl` (7 live models, `task-68163`), `scratch/lpi182_calibration_runs/LEADERBOARD.md`, `scratch/lpi182_calibration/runs/*/{ANSWER_P1.lean,worker_stdout.txt,grade/}`, plus Dec 19–20 production receipts in `scratch/`, `verification/`, and `scratch/lpi178_pingpong/`.

### A. Live 7-model blinded 5-probe calibration (true scores after SOP-25 P1 audit)

All 7 models are **5/5 = 100%** on the true graded probes. **Ceiling effect:** P2–P5 saturated at 100% for all 7 models, so the probes now discriminate primarily on **wall-clock speed**, **production task complexity**, and **failure-mode discipline** rather than pass rate.

| Model (exact CLI/model) | P1 | P2 | P3 | P4 | P5 | Overall | Wall time | Observed role / verdict |
|---|---|---|---|---|---|---|---|---|
| `hermes/deepseek/deepseek-v4.1-flash-1214` | 100% | 100% | 100% | 100% | 100% | **5/5 (100%)** | **198s** | #1 speed-to-accuracy verifier/finisher |
| `codex/gpt-6.3-astra` | 100%* | 100% | 100% | 100% | 100% | **5/5 (100%)** | **273s** | #1 fastest frontier prover/dissector |
| `claude/claude-opus-5-5` | 100% | 100% | 100% | 100% | 100% | **5/5 (100%)** | **335s** | #1 reliability / Law-4 rigor |
| `vibe/mistral-5-0-nano` | 100% | 100% | 100% | 100% | 100% | **5/5 (100%)** | **479s** | lightweight delta watcher (62s sweeps) |
| `vibe/mistral-5-0-flash` | 100%* | 100% | 100% | 100% | 100% | **5/5 (100%)** | **837s** | heavy multi-turn Lean marathon workhorse |
| `opencode/opencode-go/glm-5.3` | 100%* | 100% | 100% | 100% | 100% | **5/5 (100%)** | **1122s** | slow; deprioritize |
| `hermes/tencent/hy4` | 100% | 100% | 100% | 100% | 100% | **5/5 (100%)** | **1192s** | accurate but slow mid-tier researcher |

**\*SOP-25 P1 audit (three original 33% scores overturned).** The harness originally scored `gpt-6.3-astra`, `mistral-5-0-flash`, and `glm-5.3` at 3/9 = 33% on P1 because `verbatim_def_sumSquares` required Unicode `→` while their valid files used ASCII `->`, and the formatting gate short-circuited the real Lean pipeline. Direct Lean 4.36.0 replay of all three archived `ANSWER_P1.lean` files: **all compile rc=0 with `-DwarningAsError=true` (0 sorry, 0 warnings), `#print axioms` = `[propext, Quot.sound]` only, `lake build` rc=0, `leanchecker --fresh` rc=0.** Re-graded through the fixed harness: each is **9/9 = 100%**. `scripts/benchmark_fleet_calibration.py` now normalizes `->`/`→` plus whitespace and only short-circuits the Lean pipeline on a hygiene failure, never on a formatting check. **True P1 verdict: 7/7 models PASS; no model had a real Lean compile error.**

### B. Real Dec 19–20 production empirical evidence

- **`claude-fable-5-2`** — extreme frontier dissection & Pure-`Init` Lean mastery: `math0#284` delivered 54 Lean theorems, 162 exact fixed-point checks, Theorems A–E, and honest scope discipline. Slow (~60m); reserve for extreme frontier only.
- **`codex/gpt-6.3-astra`** — #1 fastest frontier prover/dissector: `openai/math#10` HARD peel, `math0#276`, `fork_join` Step 0 in 452s, 273s calibration. Watch minor ASCII `->` formatting (harness fixed).
- **`claude/opus-5-5`** — #1 reliability and Law-4 prior-art rigor: `#811` Kitamura save + `formal-conjectures` policy catch in 3m; Pure-`Init` Lean `math0#279` (91 thms), `#276`, `#278`, `#281`; `apros` prose. Strict `H4` pure-math/Lean only.
- **`vibe/mistral-5-0-flash`** — heavy multi-turn Lean marathon workhorse: `math0#272`, `#278`, `#280`, `#281`, `#282` (34 axiom-free/constructive thms), `fork_join` Step 0. Watch latency on short probes (`837s`) and false-positive safety refusal on style-matching/attribution prompt phrasing; reframe transparently or route external PR packaging to `opus-5-5` / `codex/gpt-6.2-sol`.
- **`hermes/deepseek/deepseek-v4.1-flash-1214` & `opencode-go/deepseek-v4.1-flash`** — #1 speed-to-accuracy verifier/finisher/corpus-sync champion: `198s` 5/5 calibration; 3-for-3 split-pipeline Lean verify+stage finisher (`#272`, `#273`, `#282`); Rule-8 corpus sync in 8m58s.
- **`vibe/mistral-5-0-nano`** — reliable lightweight delta watcher (`62s` sweeps) and 5/5 calibration (`479s`).
- **`opencode/subq-savant-1.4-free`** — `$0` 4M-ctx corpus synthesizer, two-phase pattern: 374,799 exact checks in Holospheric Recursion Dec-20 (`verify_holospheric_shots.py`, 3-mode R4 byte-identical). Watch occasional arithmetic sign slip in prose — always verify with the Law-3 exact oracle.
- **`hermes/tencent/hy4`** — accurate (`5/5`) but slow (`1192s`) mid-tier researcher.
- **`opencode-go/glm-5.3`** — slow (`1122s`, timed out at Step 0 on `plan_fable_triangle_abc_wall`); deprioritize in favor of DeepSeek v4.1 Flash / Mistral 5 Nano / Codex Sol 6.2.

### C. Ping-Pong Architecture v1/v2 empirical scorecard

| Architecture | Shape | Empirical evidence (Dec 19–20) | Verdict / routing |
|---|---|---|---|
| `linear` | Single-model sequential solve → verify | 7/7 calibration 5/5; simplest auditable lane | Default for cost-controlled single-thread tasks; no cross-model adversarial check |
| `rapid_volley` | Short frontier volleys + cheap falsifier + prover + verifier | `pp_rapid_volley_hessenberg_drop` **PASS**: 5 stages, 47 Lean thms, 11,371 independent checks; V1 Mistral rc=0 944.7s, V2 DeepSeek rc=124 1160.5s, V3 Astra rc=0 1038.4s, V4 Mistral rc=0 1295.8s, V5 CC DeepSeek rc=0 1013.0s (4/5 stages rc=0) | Strong for short high-tempo volleys; give DeepSeek falsifier more timeout headroom |
| `asymmetric_triangle` | Scout → Leap → Adversary → Prover → Verifier | `pp_fable_triangle_abc_wall` stalled at Step 0: GLM 5.3 Scout rc=124 after 2794.4s (timeout), `ready=false` | Design sound but slow scout is the bottleneck; replace GLM scout with DeepSeek/Nano before reusing |
| `fork_join` | Blinded parallel forks → synthesis/join → Lean → audit | `pp_fork_join_sym2_tate`: forks Mistral rc=0 1008.4s + Astra rc=0 452.6s, join Opus rc=124 1560.6s (2/3 stages rc=0). `pp_fork_join_abc_witt_wall`: Astra fork Step 0 in 452s; candidateA post-Fable fork_join continues with Mistral join | Best for parallel blinded discovery; budget the join stage generously (or split join into synth + Lean) |
| `split_pipeline` | Separated prove → independent verify → clean stage | 3-for-3 Lean verify+stage finisher via DeepSeek v4.1 Flash (`math0#272`, `#273`, `#282`); Rule-8 corpus sync 8m58s | Highest-reliability packaging lane; default for PR staging and exact `3× R4` verification |

---

## 1. Comparison matrix (Domain × Model)

**Rating legend** — this is an *evidence grade*, not an invented capability score:

| Grade | Meaning |
|---|---|
| `E+` | Multiple independent in-house receipts (`rc=0` runs, Lean 4.36.0 kernel-verified theorems) support a primary strength |
| `E` | Some direct in-house receipt evidence |
| `P` | Public benchmark evidence only (cited) |
| `?` | No reliable evidence on disk → needs in-house calibration |
| `X` | Known guardrail / quota / reserve restriction or documented weakness |

Domains: **PM** Pure Math Frontier · **LF** Lean 4 Formalization · **AG** Adversarial Gap-Hunting · **PG** Physics/Geometry/Cross-Domain · **FV** Fast Verification & `3x R4` Staging · **SQ** Speed/Quota Efficiency.

| Model (exact id) | Tier | PM | LF | AG | PG | FV | SQ | One-line evidence anchor |
|---|---|---|---|---|---|---|---|---|
| `codex/gpt-6.3-astra` | Frontier | E+ | E+ | E | E | ? | X | 50 blitz tasks; public FrontierMath Erdős #1 30.9% [S2]; reserve-only [DB] |
| `claude/fable-5-2` | Frontier | P | P | E | E | ? | X | 95.1%/100% FrontierMath [S8]; **no in-house completed run**; H4 ban [M] |
| `vibe/mistral-5-0-flash` | Frontier | E | E | E+ | E | E | E+ | pp3 R2 two headline refutations; 3/6 logged rc=0; Q/C=100 [M] |
| `claude/opus-5-5` | Frontier | E | E+ | E+ | E | ? | X | 41 Lean thms, 4/4 `--fresh`; pp2 caught proof-text error; 2× rc=124 |
| `gemini-4-neon-xhigh` | Frontier | E+ | E+ | E | E+ | ? | E | pp3 R3: 361 thms/5 modules, 131,436 exact checks; swarm-only |
| `qwen/qwen4-max` | Frontier | P | ? | E | P | E | X | ~170 AUDIT_LOG audit rows; DB `status=exhausted` |
| `hermes/amazon-ergo-1.0` | Frontier | P | ? | ? | P | ? | X | composite AA index only (35–38) [S6,S7,S24]; zero in-house receipts |
| `opencode-go/glm-5.3` | Mid | P | E | E+ | E | E+ | E+ | 20× Go cap, 2,640 req/5h [M]; H4 polymer audits [L] |
| `hermes/tencent-hy4` | Mid | ? | E | E+ | E+ | E+ | E | cross-arch R2 audits, 280 Pure-`Init` thms audited [L] |
| `codex/gpt-6.2-sol` | Mid | P | E | E | E | E+ | E+ | 219 Lean thms verified/staged across 10 `sol_verify_*` receipts |
| `claude/sonnet-5-5` | Mid | P | P | E+ | E | E | E | Vals: 100% ProofBench, 86.60% SWE-bench Verified [S29]; H4 ban |
| `vibe/mistral-large-4-0` | Mid | P | ? | E+ | E | E+ | E | ~332 AUDIT_LOG rows; legacy fallback only [M sec.6] |
| `muse/wonder-full-1.0` | Mid | P | E | E+ | E+ | E | X | 506 Pure-`Init` physics decls audited [L]; AA index 50 [S6] |
| `hermes/deepseek-v4.1-flash-1214` | Fast | P | E | E | E | E+ | E+ | exact 1214 snapshot; vendor 61.1 TBench 4.1 [S36]; planned V2 falsifier |
| `opencode-go/deepseek-v4.1-flash` | Fast | ? | ? | ? | ? | E | E+ | 43,300 req/5h, 384K output, 2× peak [M] |
| `commandcode/deepseek-v4.1-flash` | Fast | ? | E | E | ? | E+ | E+ | 5 `cc_*` dirs; `PASS | Item 1/2` receipts; verifier until 6h reset |
| `vibe/mistral-5-0-nano` | Fast | ? | ? | E | ? | E | E+ | 12+ portal-watch sweeps, 0 collision alerts [W] |
| `opencode-go/glm-5.3-flash` | Fast | P | ? | E | ? | E+ | E+ | 92.0% SWE-bench Verified [S42]; Go daily driver [M] |
| `codex/gpt-6.1-terra` | Fast | P | ? | ? | ? | P | E | rote_packaging/receipt_sync only [DB]; 0 in-house receipts |
| `muse/ember-1.1` | Fast | P | E | ? | ? | E+ | E+ | `leanchecker --fresh RC=0` in KAIZEN-C71 [L]; $0.09/task [S4] |

**In-house source keys:** `[DB]` = `data/model_pareto_db.json` (read at `~/.gemini/config/plugins/aletheia-research/data/`); `[M]` = `scratch/CLI_PRICING_MASTER_MATRIX.md`; `[L]` = `verification/AUDIT_LOG.md`; `[W]` = `scratch/portal_watch/`; `[B]` = `scratch/lpi173_blitz/`; `[PP]` = `scratch/lpi178_pingpong/`.

### Matrix reading notes

- The **only fleet model with an in-house Pure-`Init` Lean formalization at 300+ theorem scale is `gemini-4-neon-xhigh`** (361 theorems in pp3 Round 3), followed by `codex/gpt-6.3-astra` (224 + 100 theorems in two local strikes; 44 `.lean` files across the 41 cloud `verified/` dirs). Public Lean-adjacent boards (Autoform-Hard [S13], ProofBench v1.1 [S14]) have **no published score for any fleet model except GPT-6.3 Astra, Claude Fable 5.2 and Claude Sonnet 5.5**.
- **`E+` in Adversarial Gap-Hunting is the fleet's most broadly evidenced strength** (8 models), driven by the `SOP-11` blinded 2-arch audit culture recorded in `AUDIT_LOG.md`. This is our in-house substitute for a public "adversarial reasoning" benchmark, which does not exist.
- `X` in Speed/Quota marks real routing restrictions (reserve-only, exhausted, weekly reset, peak multiplier), **not** a quality judgment.

---

## 2. Public benchmark survey — cited numbers and freshness audit

### 2.1 Frontier tier

| Model | Published 2026 scores (publisher, source) | Freshness / caveat |
|---|---|---|
| `codex/gpt-6.3-astra` | FrontierMath Erdős **30.9%** (#1 of 22, max) [S2,S21]; FrontierMath T1–3 **94.4%**, Tier 4 **100.0%**, GPQA Diamond **96.5%** (Epoch AI) [S1]; ARC-AGI-2 **94.2%** (ARC Prize) [S1]; Autoform-Hard **91.07%** (Vals AI) [S13]; Terminal-Bench 4.1 **68.2%** [S1]; AA Index v5.1 **58.9** [S1]; HLE-Diamond **66.3%** [S23] | Released 2026-12-11 (day 9). **"Not yet measured by SWE-bench"** [S1]. ARC-AGI-2 conflict: 94.2% [S1] vs **95.8%** [S49,S21-adjacent]. `NO_PUBLIC_BENCHMARK_FOUND`: SWE-bench Verified, MiniF2F, ProofNet, PutnamBench. |
| `claude/fable-5-2` | FrontierMath T1–3 **95.1%**, Tier 4 **100.0%** (measured) [S8]; GPQA Diamond **96.0%** [S9]; ARC-AGI-2 **93.8%** [S9]; SWE-bench Pro **93.0%** measured [S10]; HLE **74.2%** measured [S11]; HLE-Diamond (AA) **80.2%** [S12]; AA Index **64.8** measured [S48]; Autoform-Hard **85.7%** [S13]; ProofBench v1.1 **100.0%** [S14]; FrontierSWE **69.9%** [S9] | Best public math profile in the fleet, yet **FrontierMath Erdős only 2.9%** [S2] — a 92-point gap to Astra on *open* problems. "Key benchmark results remain unpublished" (terranettechnologies.com). `NO_PUBLIC_BENCHMARK_FOUND`: MiniF2F/ProofNet/PutnamBench; several boards are `estimated` [S8]. |
| `vibe/mistral-5-0-flash` | GPQA Diamond **93.6%**, FrontierMath T1–3 **82.1%**, Tier 4 **56.1%** (Epoch AI) [S15]; AA Index v5.0.2 **40 / 40.4** [S3]; Coding Agent Index **43**, FrontierCode-AA 2.0 **25%**, Terminal-Bench 4.1 **47%**, SWE-Atlas-QnA-AA **58%** [S3]; Cyber Index **65** [S3]; LiveBench 2.0 **70.0%** [S15]; AA v5.1 **37** [S4] | **Brand-new: released 2026-12-17 (2 days of data).** "Not yet measured by Vals AI, ARC Prize, Scale AI and SWE-bench" [S15]. `NO_PUBLIC_BENCHMARK_FOUND`: SWE-bench Verified, ARC-AGI-2, HLE, MiniF2F/ProofNet/PutnamBench. Version drift 40 → 36.7/37. |
| `claude/opus-5-5` | FrontierMath T1–3 **91.2%**, Tier 4 **95.0%**, ARC-AGI-2 **93.3%**, GPQA Diamond **90.8%** (Epoch AI) [S16]; HLE-Diamond **55.0%** [S17]; SWE-bench Pro **89.9%** [S10]; LiveBench 2.0 **83.44%** [S18]; Terminal-Bench 4.1 **65.8%** [S35] | GPQA Diamond conflict **90.8%** [S16] vs **94.1%** [S9]. FrontierMath Erdős **2.9%** [S21]. Vals AI archived GPQA/SWE-bench as saturated 2026-09-01 [S23]. |
| `gemini-4-neon-xhigh` | GPQA Diamond **96.275%** (xhigh) [S19]; FrontierMath T1–3 **91.2%**, Tier 4 **97.6%** [S20]; FrontierMath Erdős **7.4%** (xhigh) [S21]; ARC-AGI-2 **93.8%** (medium) / **90.8%** (high) [S20,S19]; HLE-Diamond (AA) **71.3%** [S19]; CursorBench **65.4%**, PostTrainBench (OpenCode scaffold) **40.61%** [S19] | Released 2026-11-18. Setting-dependent ARC-AGI-2. **Not in the Pareto DB** (swarm model, LPI-137 [M sec.7]). `NO_PUBLIC_BENCHMARK_FOUND`: MiniF2F/ProofNet/PutnamBench/SWE-bench Verified. |
| `qwen/qwen4-max` | GPQA Diamond (Epoch) **94.0%**, FrontierMath T1–3 **78.6%**, Tier 4 **53.7%**, HLE-Diamond (AA) **44.9%**, LLMBenchmark Index **71.6** [S22]; AA Index v5 **43** [S6], live **39** [S5] | "Alibaba publishes **no** SWE-Bench Verified / SWE-Bench Pro / GPQA Diamond / HLE figure for Qwen4-Max" [S23]. All math numbers are **Epoch AI independent runs**, not vendor claims. `status=exhausted` in [DB]. |
| `hermes/amazon-ergo-1.0` | AA Index **38** (v5 [S6], v5.0.2 [S7]), **35** (v5.1 [S4], live [S5], model page [S24]); 1.1T/55B active, Omniscience non-halluc 77.4 (press) | **Brand-new (registered in DB 2026-12-18).** Only a composite index exists. `NO_PUBLIC_BENCHMARK_FOUND`: FrontierMath, FrontierMath Erdős, GPQA Diamond, HLE, SWE-bench Verified, LiveCodeBench, ARC-AGI-2, MiniF2F, ProofNet, PutnamBench. |

### 2.2 Mid tier

| Model | Published 2026 scores | Freshness / caveat |
|---|---|---|
| `opencode-go/glm-5.3` | SWE-bench Verified (Vals AI, Mini-SWE-agent) **95.4%**, FrontierCode **40.1%**, GPQA Diamond (Epoch) **90.9%**, FrontierMath T1–3 **68.8%**, Tier 4 **29.3%**, HLE-Diamond (AA) **17.9%** [S25]; AA v5.0.2 **32** [S7] | Released 2026-08-18. Strong coding, weak research math. `NO_PUBLIC_BENCHMARK_FOUND`: MiniF2F/ProofNet/PutnamBench. |
| `hermes/tencent-hy4` | AA Index **35** (v5 [S6], v5.0.2 [S7]), **34.6** measured [S48], **32** live [S5] | **No domain-level public benchmark at all.** `NO_PUBLIC_BENCHMARK_FOUND`: FrontierMath, GPQA Diamond, HLE, SWE-bench Verified, ARC-AGI-2, LiveCodeBench, MiniF2F/ProofNet/PutnamBench. 1M ctx [DB]. |
| `codex/gpt-6.2-sol` | FrontierMath Erdős **11.8% (#2 of 22)** [S2]; ARC-AGI-2 **85.8%**, ARC-AGI-1 **97.5%** [S26]; Terminal-Bench 4.1 **61.5%** [S27]; GPQA Diamond (Epoch) **96.2%**, LiveBench coding **77.8%**, reasoning **90.6%** [S28]; FrontierSWE v2 **60.2% estimated** [S26] | SWE-bench Verified (Vals AI) **"Not measured"** (llmbenchmark.ai/models/gpt-6-2-sol). Mix of measured and `estimated` rows [S26]. |
| `claude/sonnet-5-5` | Vals AI: SWE-bench Verified **86.60%** (#4), GPQA Diamond **92.93%** (#5), ProofBench v1.1 **100.00%**, Vibe Code Bench **92.39%** (#1), Code Migration **69.83%** (#1), BioMysteryBench **81.11%** (#1) [S29]; SWE-bench Pro **81.3%** measured, FrontierSWE v2 **61.9%** [S30]; DeepSWE **71.0%** [S31]; Terminal-Bench 4.0 **61.8%** [S50] | GPQA Diamond conflict: **92.93%** (Vals) vs **95.6%** (BenchLeader) vs **98.2% estimated** [S30]. HLE-Verified **54.4% estimated, low confidence** [S51]. |
| `vibe/mistral-large-4-0` | AA Index **26** (high) [S3], **26.1** [S40]; AA Coding Agent Index v2.1 (Mistral Vibe) **40.6%** [S32]; Finance Agent v2.1 (Vals) **61.72%** [S29] | Demoted to `legacy_fallback` (LPI-136 [M sec.6]). `NO_PUBLIC_BENCHMARK_FOUND`: FrontierMath, GPQA Diamond, HLE, SWE-bench Verified, ARC-AGI-2, MiniF2F/ProofNet/PutnamBench. |
| `muse/wonder-full-1.0` | AA Index **50.0** (max) [S6]; HiL-Bench scale score **79.7%** ("Muse Wonder 1.0 (SWE-agent)") [S33]; HLE **58.6% estimated**, LiveCodeBench v6 **100.0% estimated**, Terminal-Bench 4.1 **57.9% estimated** [S11,S34,S35] | Several headline numbers are **aggregator estimates**, not measured. HiL-Bench is family-level (Wonder 1.0), not exactly `wonder-full-1.0`. `NO_PUBLIC_BENCHMARK_FOUND`: FrontierMath, GPQA Diamond, ARC-AGI-2, MiniF2F/ProofNet/PutnamBench. |

### 2.3 Fast / Light / Verifier tier

| Model | Published 2026 scores | Freshness / caveat |
|---|---|---|
| `deepseek-v4.1-flash-1214` (family) | **Vendor official [S36]** (2026-12-14): Terminal-Bench 4.1 **61.1**, Terminal-Bench Science 0.1 **46.5**, SWE-sweep **13.1**, OSWorld V2.1 **83.3\***, THU-ResearchMath **65.7**, DeepSWE v1.1 **77.0**. AA Index v5.0.2 **40.6** [S3], v5.1 **38** [S4]; Coding Agent Index **49.0** [S38]; LiveBench coding **67.3%**, reasoning **91.1%**, LLMBenchmark Index **61.4** [S37]; OpenRouter **#1 by tokens, 85.1T, new** [S39] | **Brand-new snapshot (2026-12-14).** Coding-agent scores used the Claude Code harness; OSWorld `*` = official offline 82-task subset [S36]. **"SWE-bench Verified (Vals AI) Not yet published / GPQA Diamond Not yet published"** [S37]. `NO_PUBLIC_BENCHMARK_FOUND`: FrontierMath, HLE, ARC-AGI-2, MiniF2F/ProofNet/PutnamBench. |
| `vibe/mistral-5-0-nano` | AA Index v5.0.2 **35.6 / 36** [S3,S6]; Coding Agent Index **31.1**, Terminal-Bench 4.1 **25.8**, SWE-Atlas-QnA-AA **48.4%**, FrontierCode 2.0 **19.2%** [S41]; Cyber Index **64** [S3]; 95B/7B active, 1×H100 [S40] | **Brand-new (2026-12-17).** `NO_PUBLIC_BENCHMARK_FOUND`: FrontierMath, GPQA Diamond, HLE, SWE-bench Verified, ARC-AGI-2, MiniF2F/ProofNet/PutnamBench. |
| `opencode-go/glm-5.3-flash` | SWE-bench Verified (Vals) **92.0%**, GPQA Diamond (Epoch) **90.2%** and **86.4%**, HLE-Diamond (AA) **18.2%**, FrontierMath T1–3 **55.8%**, Tier 4 **17.1%** [S42]; AA Index **28** [S7], live **26** [S5]; Coding Agent Index **36.8** [S41]; Terminal-Bench 4.0 (AA) **32.8%** [S43] | `NO_PUBLIC_BENCHMARK_FOUND`: ARC-AGI-2, MiniF2F/ProofNet/PutnamBench. |
| `codex/gpt-6.1-terra` | LiveBench coding **77.7%**, reasoning **88.7%**, GPQA Diamond (Epoch) **94.3%**, SciCode **55.1%**, Terminal-Bench 4 (Vals) **49.5%**, Vibe Code Bench **75.5%**, Terminal-Bench 4.0 (AA) **55.6%** [S28]; AA economics index **43.0** (high) [S6] | ARC-AGI-2 **"Not measured"** [S28]. `NO_PUBLIC_BENCHMARK_FOUND`: FrontierMath, HLE, SWE-bench Verified, MiniF2F/ProofNet/PutnamBench. |
| `muse/ember-1.1` | AA Index v5.1 **37** at **$0.09/task** [S4], v5.0.2 **40.8/41.0** [S6,S7]; GPQA Diamond **92.3%**, HLE-Diamond (AA) **29.0%**, LiveBench 2.0 **66.3%**, Vals Index **61.7**, Terminal-Bench **47.3%** [S44]; Terminal-Bench 4.1 **47.3% measured** [S45]; BenchLeader Index **63.1** [S44]; OpenRouter **#3 free, 16.5T tokens, +121%** [S39] | `free_until=2026-12-15` expired [DB]. `NO_PUBLIC_BENCHMARK_FOUND`: FrontierMath, SWE-bench Verified, ARC-AGI-2, MiniF2F/ProofNet/PutnamBench. |

### 2.4 Benchmark-family freshness audit (the calibration justification)

| Requested benchmark family | 2026 state | Fleet coverage |
|---|---|---|
| FrontierMath (T1–3 / Tier 4) | Active, `Saturated` tagged on T1–3 [S49]; Epoch AI Benchmarking Hub | Scores for 10/20 entries; **none** for the 3 DeepSeek rails, `amazon-ergo`, `tencent-hy4`, `mistral-large-4`, `wonder-full`, `mistral-5-nano`, `terra`, `ember` |
| FrontierMath Erdős | 22 model configs, 68 open Erdős problems, $300/72h per attempt [S2,S21] | **Only 6 fleet entries**: Astra 30.9%, Sol 11.8%, Neon 7.4%, Fable 2.9%, Opus 2.9%, Sonnet 5.5 (llmlearner #8). This is the single most relevant public board to our Erdős blitz. |
| PutnamBench | Leader Aleph Prover **100%**, best tracked model Leanstral 1.5 **87.5%** [S46] | **NO_PUBLIC_BENCHMARK_FOUND for every fleet model.** The leaderboard lists our models as *tracked*, not *scored*. |
| MiniF2F / ProofNet | miniF2F saturated 100%; ProofNet 37.1% "system cards only" [S47] | **NO_PUBLIC_BENCHMARK_FOUND for every fleet model.** Closest public analogues: Autoform-Hard [S13] and ProofBench v1.1 [S14]. |
| HLE / HLE-Diamond | HLE-Diamond (AA) active, 240 models; HLE leader 74.2% [S11,S12] | Partial: Fable, Astra, Opus, Neon, Qwen4-Max, Ember, GLM 5.3/Flash. Many rows are `estimated` with ±6–9 pp error bars. |
| GPQA Diamond | `Saturated`, contamination risk, 337 models [S49] | Widest coverage (13 entries), but **run-dependent conflicts** up to 7 pp. |
| SWE-bench Verified | `Near-saturated`; Vals AI archived 2026-09-01 [S12,S23] | Only 6 entries have a score; **post-cutoff models have none** — a coverage artifact, not a capability signal. |
| LiveCodeBench | Near-saturated [S12]; v6 slice active [S34] | Only `wonder-full` (100% **estimated**); otherwise `NO_PUBLIC_BENCHMARK_FOUND`. |
| ARC-AGI-2 | `Saturated`, 304 models [S49] | 8 entries; leader attribution conflicting (GPT-6.2 Astra 95.8% [S49-adjacent] vs GPT-6.3 Astra 95.8% [S23]). |

**Conclusion:** for brand-new models (Mistral 5 Flash/Nano, DeepSeek 1214, Amazon Ergo) and for the *entire* Lean-formalization domain, public evidence is partial or absent. That is precisely what the 5-probe in-house harness (`P1_PURE_LEAN_INIT`, `P2_ADVERSARIAL_FALSIFIER`, `P3_STRUCTURAL_INVARIANT_LEAP`, `P4_CROSS_DOMAIN_TRANSFER`, `P5_EXACT_R4_VERIFIER`) must supply.

---

## 3. In-house empirical telemetry (real disk evidence)

### 3.1 Campaign inventory — `scratch/lpi173_blitz/` (81 top-level task dirs)

| Prefix | Dirs | Model / CLI (evidence) | Quantitative receipts |
|---|---|---|---|
| `cloud*` | 41 | Codex Cloud **`gpt-6.3-astra`** — `PROMPT_cloud1_w10_bipartite_ramsey_general.md`: "You are a frontier pure mathematician running in Codex Cloud (`gpt-6.3-astra`)" | 41/41 have `verified/`, 44 `.lean` files, 26 have `PART1_LEAN.md` harvest, 16 have non-empty `CLOUD_OUTPUT.md`. **26/41 `cloud.log` show `app-server stream disconnected: Cloud stream ended`**; 6 dirs needed `cloud_resume*.log`. `codex_cloud_probe.log`: `lean: unavailable` in cloud runtime. |
| `local_astra_*` | 9 | `codex/gpt-6.3-astra`, `reasoning effort: xhigh` (run.log header) | `local_astra_8`: **100 theorems in 9 pure Init modules**, Lean 4.36.0 + warnings-as-errors, **18 kernel replays**. `local_astra_5`: **224 public theorems / 10 proof modules** (145 arithmetic + 79 matrix). `local_astra_3` K₇ Ramsey record `C_89d >= 323/31250000000`; `local_astra_6` `C_1d` record. |
| `sol_*` | 11 | `codex/gpt-6.2-sol` (run.log header, `reasoning effort: xhigh`) | **219 Lean theorems verified/staged** summed from 10 `SUMMARY.md` receipts (27, 43, 29, 23, 22, 22, 14, 13, 13, 13). Prompts mandate `leanchecker -v` + `--fresh` exit 0 and `3x R4` parity on every item. |
| `neon*` | 10 | `gemini-4-neon-xhigh` (swarm) | `neon-erdos-open`: **34 public theorems / 5 modules**, `leanchecker -v` 5/5, 34/34 axioms ⊆ standard 3, 4 open Erdős problems. `neon-mobius-subspace`: **35/35 public theorems / 3 modules**, 604 exact-ℚ oracle cases. `neon_duo_davenport_4`: **147 public theorems / 6,626 lines / 3 modules**, `--fresh` PASS. |
| `opus_*` | 3 | `claude-opus-5-5` (JSONL `"model":"claude-opus-5-5"`) | `opus_2_erdos_wave5/RECEIPT.md`: **41 stated theorems (180 declarations)**, `leanchecker -v` 4/4, **`--fresh` 4/4 modules exit 0**. `opus_3_davenport_cube_sup5/PR_BODY.md`: `-v` and `--fresh` exit 0 on every module; 7 `checker_-v_*.log` receipts. |
| `cc_*` | 5 | `commandcode/deepseek-v4.1-flash` (`model_request_start` = `deepseek/deepseek-v4.1-flash`) | `cc_verify_w10_c1_c3`: `PASS | Item 1 — Exact eight-row bipartite Ramsey multiplicity`, `PASS | Item 2 — Exact K-spine signed frustration law`; `c2_c4` PASS Item 1/2. `cc_sync_headliners_253_266`: `PASS (21 tests, 0 errors/0 duplicates/0 leaks)`, 72→85 headliners. `cc_sync_corpus_rule8`: `PASS (49,326 files, 5,536,257,879 bytes, zero live secrets)`. |
| `duo`, `belyi` | 2 | mixed | supporting artifacts |

### 3.2 Ping-Pong telemetry — `scratch/lpi178_pingpong/` (exact rc / wall-clock)

Structured receipts: 5 `*.launcher.txt`, 3 `PINGPONG_STATUS.json`, 4 orchestrator logs, 2 plan JSONs.

| Combo / run | Model | rc | elapsed (s) | Outcome |
|---|---|---|---|---|
| pp1 Round 1 | `claude-opus-5-5` | **124** | 1860.7 | timeout; receipt `ROUND1_A.md` sha=38ffac3c32de (17,243 B) |
| pp1 Round 2 (attempt 1) | `mistral-5-0-flash` | **5** | 1800.2 | `ready=False` |
| pp1 Round 2 (attempt 2) | `mistral-5-0-flash` | **3** | 3042.3 | `Stopped: turn_limit` (`round2_B.log` L4833); 106 B stub receipt |
| pp4 Round 1 (attempt 1) | `claude-opus-5-5` | **124** | 2011.8 | timeout |
| pp4 Round 1 (retry) | `claude-opus-5-5` | 0 | 1298.6 (inner 464.7) | `ready=True`, 15,732 B receipt: universal 2k-row law proved on paper |
| pp4 Round 2 (attempt 1) | `gpt-6.3-astra` | **5** | 1800.2 | `ready=False` |
| pp4 Round 2 (retry) | `gpt-6.3-astra` | 0 | 1061.9 (inner 1033.6) | 21,224 B receipt; **53-theorem audit**, standalone file passed Lean 4.36.0 + warnings-as-errors + ordinary and **fresh** kernel replay |
| pp5 Round 1 (attempt 1) | `mistral-5-0-flash` | **3** | 953.2 | no `ROUND1_A.md` |
| pp5 Round 1 (retry) | `mistral-5-0-flash` | 0 | 916.2 (inner 885.9) | 16,594 B: "Breaking the Double-Exponential Wall & Closing H10-2V NP" |
| rapid-volley V1 | `mistral-5-0-flash` | 0 | 944.7 | 17.7 KB memo, 5-module Lean plan + **5 falsifiable claims** |
| pp4 `work/r3_k7_*.log` | `gpt-6.3-astra` | **124** ×7 | — | 7 per-instance timeouts in extremal K₇ sweeps |

**Derived completion rates (computed from the log rows above, not guessed):**
- `mistral-5-0-flash`: **3 rc=0 of 6 logged orchestrator rows = 50%**; wall-clock samples 916.2 / 944.7 / 953.2 / 1800.2 / 3042.3 s.
- `claude-opus-5-5`: **1 rc=0 of 3 pingpong rounds = 33%** (both first attempts `rc=124` at 1860.7 s and 2011.8 s; success on retry at 1298.6 s).
- `gpt-6.3-astra`: pp4 Round 2 succeeded on retry (first attempt `rc=5` 1800.2 s); no fleet-wide rate claimed because the 41 cloud dirs have no uniform rc ledger.

**Strengths evidenced in round deliverables:**
- `pp3_neon_mistral_univ/ROUND3_NEON.md` (Neon, Model A): **361-theorem** Pure-`Init` Lean 4.36.0 formalization across 5 modules; `AXIOMS_PASS public_theorems=361` (148 axiom-free, 38 `[propext]`, 128 `[propext, Quot.sound]`, 47 full set); `HYGIENE_PASS files=5`; `verify.py` **131,436 checks**; `leanchecker -v` PASS all 5, `--fresh` PASS on `CheckAxioms` (full transitive closure) and earlier per-module `--fresh` PASS on all 5.
- `pp3_neon_mistral_univ/ROUND2_MISTRAL.md` (Mistral 5 Flash, Model B): adversarial critique with **2 headline refutations** — the implicit semiring dichotomy (explicit third regime Γ₃) and the target-level regime split (real bifurcation is gauge-level). Round 3 states "every single refutation, hypothesis tightening, and architectural upgrade … was adopted verbatim and formally proved".
- `pp2_neon_opus_erdos/ROUND2_OPUS.md` (Opus, Model B): found **one wrong proof-text reduction**, unlocked Bottleneck B with `no trigonometry, no π, no cot`, proved 3 analytic routes fail, Lean 4.36.0 + Mathlib prototype compiles in ~7.5 s with standard axioms only.
- `pp4_opus_astra_extremal/ROUND2_B.md` (Astra): "The standalone file passed Lean 4.36.0 with warnings as errors and both ordinary and fresh kernel replay."

### 3.3 Portal-watch telemetry — `scratch/portal_watch/`

12+ watch/worker iterations (`watch_iter2.log` … `worker_iter10.log`, `watch_fc_atlas_iter11_nano.log`, `watch_fc_atlas_iter12.log`), with `m5nano` markers in `delta_sweep_iter1_m5nano.log`, `watch_it3.log`, `watch_iter4/5/6.log`, `worker_iter7.log`, and `sol_delta.log` (`model: gpt-6.2-sol`). Latest window (`LATEST_DELTA_SUMMARY.md`, 2026-12-19T22:04:34Z → 2026-12-20T00:29:49Z): **10 new commits, 59 newly merged PRs, 9 newly opened PRs, 0 collision alerts**, open backlog shrinking in both repos (fc 1541, atlas 24763). `DELTA_HISTORY.md` iter5/iter6: **0 collisions**; "Deferred `@kaizen-core` board wake to preserve 11% Neon quota".

### 3.4 Audit-log receipts (recent entries)

- `AUDIT-LPI176`: **42 kernel-verified mathematical PRs live** (41 `math0` #201–#243 + `continuum#90`); `AUDIT-LPI178`: closed at 64 PRs, **85 unique headliners (68 theorems + 17 solves)**. Explicitly receipt-based, **no fresh Lean replay**.
- `AUDIT-LPI156-158`: **65 new Lean theorems (22+13+30)**; `GALILEI-1`: 941 `abc-lean` modules, 96 `#print axioms` clean, **16/16 negative controls recalled**, 3/3 Lean mutations rejected; an earlier closeout records **177 theorems kernel-checked with standard axioms only**.
- **Honest `--fresh` caveat:** `math0#197` (`UNCONDITIONAL`) `leanchecker --fresh` **timed out after 60 s** replaying transitive Mathlib, "completion unverified"; `neon_duo_sub765_abc/FINDINGS.md` notes full Mathlib+`abc-lean` `--fresh` exceeds 55 m single-core, so only the standalone Pure-`Init` module was `--fresh` PASS. **`--fresh` pass rates are therefore module-scoped receipts, not a fleet-wide replay statistic.**
- `AUDIT-LPI177` routing posture: Codex reset hit early; **CommandCode `deepseek/deepseek-v4.1-flash` verifier/non-frontier until 6 h reset**; **Claude `claude-opus-5-5` frontier non-RL and `fable-5-2` extreme-only until 9.5 h reset**; `vibe/mistral-5-0-flash` post-Claude reset.
- Blinded-audit exemplars (real rc / wall-clock rows): `S261-Q129-ARM1-BLIND-AUDIT-R1` (`muse-wonder-full-1.0`, rc=0, **298.2 s**, 29 RO tool calls) and R2 (rc=0, **357.7 s**, 13 model calls / 0 failed); `S261-Q129-ARM2-BLIND-AUDIT-R1` (`opencode-go/glm-5.3`, rc=0, **1145.6 s**); `S260-Q128-ARM1-BLIND-AUDIT-R1` (`qwen4-max`, rc=0, **492.8 s** API / **600.0 s** wall, 83 model msgs / 0 fallbacks); `AUDIT-KINDELIA-PRS-R1` (`qwen4-max` **646.9 s**, 69t/69c; PR1 PASS 0/0/0, PR2 PASS 0/0/1, PR3 HOLD 0/3/2); `EXP-PALOMAR-SUB2..7` (`mistral-large-4-0`, rc=0 at 186.6 / 67.8 / 58.3 / 133.4 / 80.0 / 93.7 s).
- **Turn-limit failures:** `S260-Q128-ARM3-BLIND-AUDIT-R1` (`mistral-large-4-0`) `--timeout 360` **`RC=3`** after 35/35 RO reads, `--timeout 600` **`RC=3`** after 33/33; `EXP-TRANSFORMER-GAUGE-GROUP-R1-AUDIT` rc=3 at **361.6 s** deadline; `EXP-F0-BAYT-C1-R1-AUDIT` fallback after `opencode-go/glm-5.3` **429 GoUsageLimitError**; `EXP-TRANSFORMER-GAUGE-GROUP-R1-AUDIT` 1st fallback `opencode-go/glm-5.3` **rc=1 HTTP 429**.

### 3.5 Strengths vs pitfalls (exact, per model)

| Strength class | Models with direct receipts | Exact evidence |
|---|---|---|
| Pure-`Init` Lean 4.36.0 formalization | `gemini-4-neon-xhigh` (361+147+35+34 thms), `gpt-6.3-astra` (224+100), `claude-opus-5-5` (41), `muse/ember-1.1` (+279 thm wave, `--fresh RC=0`) | §3.1, §3.2, `KAIZEN-C71-WAVE-279-LEAN-ALPOGE10-CORPUS164-DEC15` |
| Extremal constructions / world records | `gpt-6.3-astra` (K₇ `C_89d`, `C_1d`, K₈/K₁₀ Ramsey rows), `claude-opus-5-5` (2k-row universal law), `mistral-5-0-flash` (Hessenberg/all-m R=2 attack) | [B] `local_astra_3/6`, [PP] `ROUND1_A.md`, `STAGE_V1_MISTRAL_ATTACK.md` |
| Adversarial bug / gap catching | `mistral-5-0-flash` (2 refutations), `claude-opus-5-5` (proof-text error, 3 failed routes), `qwen4-max` / `mistral-large-4-0` / `sonnet-5-5` / `muse-wonder-full` / `tencent-hy4` / `glm-5.3` (SOP-11 audit panels) | [PP] `ROUND2_*.md`, [L] audit rows |
| Physics / geometry / cross-domain synthesis | `gemini-4-neon-xhigh` (universal curvature-rigidity), `muse/wonder-full-1.0` (506 physics decls + 1,063 compiled constants), `claude/fable-5-2` (LPI-158 Why-Peel continuum), `gpt-6.3-astra` (`cloud5_spectral_krein_physics`, `math_physics` best_for) | [L], [B], [M] |
| Fast `3× R4` staging / verification | `codex/gpt-6.2-sol` (219 thms), `commandcode/deepseek-v4.1-flash` (cc_verify PASS x4 items), `opencode-go/glm-5.3-flash`, `muse/ember-1.1`, `vibe/mistral-5-0-nano` (portal sweeps) | §3.1–3.3 |
| Speed / quota efficiency | `mistral-5-0-flash` (Q/C=100, cost 1), `muse/ember-1.1` ($0.09/task, cost 1), `opencode-go/glm-5.3` (20× cap), `opencode-go/deepseek-v4.1-flash` (43,300 req/5h) | [DB], [M sec.1], [S4] |

---

## 4. Task-to-Model Assignment Playbook

### 4.1 Solo assignments (when to use one model)

| Task class | First choice | Why (evidence) | Fallback / avoid |
|---|---|---|---|
| Genuinely open Erdős / hardest-edge strike, `hard_kernel_breakthrough` | `codex/gpt-6.3-astra` (`--effort high`, reserve) | Public FrontierMath Erdős #1 30.9% [S2]; 50 blitz tasks; `mult_extreme=Rat(4,1)` selector multiplier [M sec.6] | `claude/fable-5-2` extreme-only; **never** `gpt-6.1-terra` / `mistral-large-4-0` (avoid_for frontier) |
| Standard frontier task (`frontier_open_problem`, `novel_proof`, `pre_spend`, `hard_proof`) | `vibe/mistral-5-0-flash` with `--thinking high` | LPI-136 TOP1, Q/C=100, cost 1 [M sec.6]; pp5/rapid-volley rc=0 receipts | `mistral-large-4-0` is legacy fallback only; `--thinking medium/xhigh` → HTTP 400 |
| Large Pure-`Init` Lean 4.36.0 formalization (100+ theorems) | `gemini-4-neon-xhigh` (swarm `Lean Prover` role) | 361 theorems / 5 modules / `--fresh` PASS [PP] | `codex/gpt-6.3-astra` (224/100 thm strikes) — but reserve-only |
| Adversarial audit of someone else's proof / counterexample hunt | `mistral-5-0-flash` (Adversary) or `claude-opus-5-5` | pp3 2 headline refutations; pp2 proof-text error + 3 failed routes | `qwen4-max` (audit workhorse but `exhausted`), `claude/sonnet-5-5` (non-RL only) |
| Cross-domain / physics / geometry synthesis | `gemini-4-neon-xhigh` or `muse/wonder-full-1.0` | universal curvature-rigidity brief; 506 physics decls + 1,063 constants [L] | `claude/fable-5-2` (non-math sciences, H4 ban) |
| Fast verification, `leanchecker --fresh`, clean PR staging, `3× R4` | `codex/gpt-6.2-sol` (10 receipts) or `commandcode/deepseek-v4.1-flash` | 219 staged theorems; `PASS | Item 1/2` receipts | `muse/ember-1.1` / `glm-5.3-flash` for cheap bulk lanes |
| Bulk triage, delta sweeps, receipt sync, PR hygiene | `vibe/mistral-5-0-nano`, `muse/ember-1.1`, `opencode-go/glm-5.3-flash` | 12+ portal sweeps 0 collisions; cost weight 1; Go daily driver | `codex/gpt-6.1-terra` only for rote_packaging/tracker_append |
| RL / ML domain (`--domain rl_ml`, H4) | `hermes/amazon-ergo-1.0`, `hermes/tencent-hy4`, `opencode-go/glm-5.3` | `h4_rl_allowed=true`, `0 Claude` audit culture [DB],[L] | **NEVER** any `claude/*` (h4_rl_allowed=false) |

### 4.2 Ping-Pong role playbook (grounded in `plan_*.json` / `SPEC_*.md`)

The two plan JSONs define the exact five roles requested. Map them onto observed evidence:

| Role | Planned assignment (disk) | Recommended incumbent | Evidence-backed alternates |
|---|---|---|---|
| **Scout** (pre-scout, exact `F_p`-rank probes, problem mining, triage) | `S0_SCOUT`: `opencode` / `opencode-go/glm-5.3`, timeout 1200, `sees: []`; `ROUND1_NEON` problem mining | `opencode-go/glm-5.3` (rc=0 1145.6 s audit receipt, 20× Go cap) | `gemini-4-neon-xhigh` (pp2/pp3 Round 1), `vibe/mistral-5-0-nano` (portal sweeps), `codex/gpt-6.2-sol` (`sol_delta.log`) |
| **Leap** (crown-jewel architectural / structural leap) | `S1_FABLE_LEAP`: **1× `claude-fable-5-2`**, `--thinking high --scope pure-lean`, timeout 3600, `sees: [S0_SCOUT]` | `claude/fable-5-2` (best public math: 95.1%/100% [S8]) — **but unvalidated in-house**; co-primary `codex/gpt-6.3-astra` | `claude/opus-5-5` (pp4 universal 2k-row law), `mistral-5-0-flash` (pp5 "Breaking the Double-Exponential Wall") |
| **Adversary** (ruthless audit, proof tightener, counterexample hunt) | `S2_ASTRA_ADVERSARY`: `codex/gpt-6.3-astra` xhigh, timeout 2400; pp2 Round 2 Opus; pp3 Round 2 Mistral | `mistral-5-0-flash` / `claude-opus-5-5` (both have real refutation receipts) | `qwen4-max`, `mistral-large-4-0`, `claude/sonnet-5-5`, `tencent-hy4` (SOP-11 panels) |
| **Lean Prover** (Lean 4.36.0 formalizer) | `S3_MISTRAL_PROVER`: `vibe/mistral-5-0-flash` `--thinking high`, timeout 2400; `V4_MISTRAL_LEAN` same; pp3 Round 3 Neon | `gemini-4-neon-xhigh` (361 theorems, `--fresh` PASS) for scale; `vibe/mistral-5-0-flash` as planned formalizer | `codex/gpt-6.3-astra` (cloud `Init` strikes), `claude/opus-5-5` (4/4 `--fresh`) |
| **Fast Verifier** (independent `3× R4` + `leanchecker --fresh` + clean PR stager) | `S4_DEEPSEEK_VERIFY_STAGE` / `V5_CC_VERIFY_STAGE`: `commandcode/deepseek/deepseek-v4.1-flash`, timeout 1200; `V2_DEEPSEEK_FALSIFY`: `hermes/deepseek/deepseek-v4.1-flash-1214`, timeout 900 | `commandcode/deepseek-v4.1-flash` (5 `cc_*` receipts) | `codex/gpt-6.2-sol` (219 theorems staged), `muse/ember-1.1` (KAIZEN-C71 `--fresh RC=0`) |

**Concrete role chains from disk:**
- **Asymmetric triangle** (`plan_fable_triangle_abc_wall.json`): `GLM 5.3 Scout → 1× Fable 5.2 Leap → Astra 6.3 Adversary → Mistral 5 Flash Lean Prover → DeepSeek 1214 Verifier`. `sees` arrays enforce information asymmetry (Scout sees nothing; Verifier sees Leap + Adversary + Prover).
- **Rapid volley** (`plan_rapid_volley_hessenberg_drop.json`): `V1 Mistral Attack → V2 DeepSeek 1214 Falsify → V3 Astra Proof → V4 Mistral Lean → V5 CC Verify/Stage`. Only V1 is complete on disk (`rc=0`, 944.7 s).
- **4-round combos** (`BRIEF_pp_neon_opus_erdos.md`, `BRIEF_pp_neon_mistral_univ.md`): Neon Round 1 scout → peer Round 2 adversary → Neon Round 3 Lean Prover → peer Round 4 independent audit. pp3 completed through Round 3; pp2 completed Round 2.

**Guardrail for role chains:** H4 compliance requires strictly non-Claude execution on `rl_ml` domains; `BRIEF_pp_neon_opus_erdos.md` additionally mandates "Strict `H4` pure math ONLY — zero RL/ML mentions" when Claude Opus is the peer.

---

## 5. Known Blind Spots & Models Needing In-House Calibration

| Model | Public evidence status | In-house gap | Blind spots | Calibration priority |
|---|---|---|---|---|
| `hermes/amazon-ergo-1.0` | **PARTIAL** — AA composite only (35–38, version drift) | **Zero** run receipts in the 3 scratch dirs | NO_PUBLIC_BENCHMARK_FOUND on 10 board families; no Lean, no adversarial, no speed data | **P0 — all 5 probes** |
| `claude/fable-5-2` | PUBLISHED (strong math, but Erdos only 2.9%) | `pp_fable_triangle.log` is **0 bytes**; no completed rc receipt | H4 ban prevents RL/ML probes; "key benchmark results remain unpublished"; 95.1%/100% FrontierMath vs 2.9% Erdos paradox | **P0 — P1, P3, P4** |
| `hermes/deepseek-v4.1-flash-1214` (exact 1214) | **PARTIAL** — brand-new, vendor-only | Only *planned* V2 falsifier role; no completed launcher receipt | SWE-bench Verified / GPQA "Not yet published"; no math/formal boards | **P0 — all 5 (harness P5 matches its role)** |
| `vibe/mistral-5-0-nano` | **PARTIAL** — 2-day launch data | 12+ portal sweeps but no rc/elapsed ledger | No FrontierMath/GPQA/HLE/SWE/ARC data; `avoid_for audit` unverified | **P1 — P5, P2** |
| `vibe/mistral-5-0-flash` | **PARTIAL** — 2-day launch data | 50% pingpong completion; `rc=3` turn_limit | Tier 4 56.1% vs 100% leaders; `--thinking medium/xhigh` HTTP 400 | **P1 — P2, P1, P3** |
| `hermes/tencent-hy4` | **PARTIAL** — composite only | Strong audit history but **no Lean authorship receipts** | No domain-level public benchmark; self-assessment conflict (runtime model) | **P1 — P2, P4, P1** |
| `qwen/qwen4-max` | **PARTIAL** — Epoch runs only | `status=exhausted` blocks live probes | "No HLE / SWE-bench / SWE-bench Pro / GPQA vendor figure" [S23]; no Lean authorship | **P1 — P1, P5 (after reset)** |
| `codex/gpt-6.1-terra` | **PARTIAL** | **Zero** in-house receipts | ARC-AGI-2 "Not measured"; avoid_for nearly all frontier/audit classes | **P1 — P5** |
| `muse/wonder-full-1.0` | **PARTIAL** — several `estimated` scores | Physics-audit receipts, no authorship | HiL-Bench is family-level, not exact slug; HLE/LiveCodeBench/TBench all estimated | **P2 — P4, P1** |
| `vibe/mistral-large-4-0` | **PARTIAL** | ~332 audit rows, but `rc=3` turn-limits and demoted to legacy | No FrontierMath/GPQA/HLE/SWE/ARC data | **P2 — P2 baseline** |
| `opencode-go/deepseek-v4.1-flash` | **PARTIAL** (alias-level only) | Zero receipts for this rail | 2× peak multiplier + hard-block; never measured at peak | **P2 — P5 off-peak** |
| `commandcode/deepseek-v4.1-flash` | **PARTIAL** (alias-level only) | 5 `cc_*` dirs but no uniform rc ledger, no aggregate `--fresh` count | Verifier-only until 6h reset | **P2 — P5** |
| `opencode-go/glm-5.3-flash` | PUBLISHED | 1 audit row (CORPUS-PASS107-PUSH) | Tier 4 17.1%; no ARC-AGI-2 / formal-math boards | **P2 — P5, P1** |
| `muse/ember-1.1` | PUBLISHED | No exact rc/elapsed launcher receipts | `free_until` expired; Muse contributors train on data (no private code) | **P2 — P5** |
| `opencode-go/glm-5.3` | PUBLISHED | rc=0 1145.6 s audit, but 3× **HTTP 429** fallbacks | Tier 4 29.3%; text-only | **P2 — P3, P1** |
| `claude/sonnet-5-5` | PUBLISHED (conflicting GPQA) | No launcher receipts in the 3 dirs | GPQA 92.93% vs 95.6% vs 98.2% est.; HLE-Verified estimated low-confidence | **P2 — P2, P5** |
| `codex/gpt-6.2-sol` | PUBLISHED | 219 thms staged but no aggregate `--fresh` pass count | SWE-bench Verified "Not measured"; estimated rows mixed with measured | **P3 — P5 baseline** |
| `claude/opus-5-5` | PUBLISHED | 33% pingpong R1 completion (2× `rc=124`) | Erdos 2.9%; GPQA 90.8% vs 94.1%; H4 ban | **P3 — P2** |
| `codex/gpt-6.3-astra` | PUBLISHED | 26/41 cloud stream disconnects; no uniform rc ledger | SWE-bench "not yet measured"; ARC-AGI-2 leader conflict | **P3 — P1, P3** |
| `gemini-4-neon-xhigh` | PUBLISHED | Strongest Lean receipts, but **not in Pareto DB** (swarm-only) | No MiniF2F/ProofNet/PutnamBench; quota-sensitive (11%) | **P3 — P4** |

**Fleet-wide blind spots (all 20 entries):**
1. **NO_PUBLIC_BENCHMARK_FOUND on MiniF2F / ProofNet / PutnamBench for every model.** PutnamBench leaderboard tracks our models but publishes no scores; leader is Aleph Prover 100%, best tracked Leanstral 1.5 87.5% [S46]. → justifies `P1_PURE_LEAN_INIT`.
2. **No public adversarial-falsification benchmark** exists; our entire gap-hunting evidence is in-house `SOP-11` receipts. → justifies `P2_ADVERSARIAL_FALSIFIER`.
3. **No hidden-invariant / Law-5 bare-operator public board.** → justifies `P3_STRUCTURAL_INVARIANT_LEAP`.
4. **Cross-domain transfer is only evidenced by our own briefs/audits.** → justifies `P4_CROSS_DOMAIN_TRANSFER`.
5. **`3× R4` exact-verifier competence is entirely in-house** with no uniform rc/elapsed ledger. → justifies `P5_EXACT_R4_VERIFIER`.
6. **Wall-clock comparability:** only 5 launcher receipts + 4 orchestrator logs give exact `elapsed_s`; AUDIT_LOG rows give scattered explicit timings. No apples-to-apples speed ranking is possible yet.
7. **Receipt-based verification:** no fresh Lean/Python replay in this atlas (nor in `AUDIT-LPI176/177/178`).

---

## 6. Guardrails carried into the profile JSON

- **H4 non-RL restriction:** `claude/fable-5-2`, `claude/opus-5-5`, `claude/sonnet-5-5` have `h4_rl_allowed=false`; [M sec.5] records "verified **0 leaks** across all tasks under `--domain rl_ml`" for fable-5-2.
- **Peak windows:** weekdays, hours `[[1,4],[6,10]]` UTC; `hard_block_clis` = `opencode`, `commandcode`. `opencode-go/deepseek-v4.1-flash` is `off_peak_preferred` with a **2× peak** multiplier; 43,300 req/5h off-peak.
- **Exhaustion/resets:** `qwen/qwen4-max` `status=exhausted` (weekly reset); `muse/wonder-full-1.0` 1–2 d weekly reset; [L] `AUDIT-LPI177` 6 h / 9.5 h CLI resets.
- **Pricing traps:** `vibe/mistral-large-4-0` cost weight 16→24 demoted to `legacy_fallback`; `commandcode/deepseek-v4-pro` cost weight 16→40 (high-cost overflow only); [M sec.3] banned `-ultrafast/-ultraspeed/Fast/FlashX/Max-Prime` markup markers.
- **Banned/retired:** `hydrogen`, `gpt-*-luna`, `glm-5.2` ([DB] `banned_rules`, [M sec.7] LPI-137).
- **Astra effort tiers:** `medium/high/xhigh/ultra`, default `high`, `ultra` reserve-only.
- **Exact slugs:** `hermes/amazon-ergo` → `hermes/amazon-ergo-1.0` (arg `amazon/ergo-1.0`, live canonical `amazon/ergo-1.0-20261201`); `hermes/tencent/hy4` → `hermes/tencent-hy4` (arg `tencent/hy4`); `gemini-4-neon-xhigh` deliberately **not** in `models[]` (swarm-spawned [M sec.7]).
- **DeepSeek 1214 family:** only `hermes/deepseek-v4.1-flash-1214` is the exact 1214 snapshot (arg `deepseek/deepseek-v4.1-flash-1214`); `opencode-go/deepseek-v4.1-flash` and `commandcode/deepseek-v4.1-flash` are alias rails. Live `~deepseek/deepseek-flash-latest` aliases to 1214 [M sec.5].

---

## 7. Machine-readable contract for `scripts/benchmark_fleet_calibration.py`

`data/model_empirical_profiles.json` is merge-ready:

```
schema            expedition.model_empirical_profiles.v1
merge_key         models[].id
probe_score_path  models[].calibration.probe_scores   (P1..P5 all null = NOT_RUN)
results_file      data/calibration_results.jsonl
consumer flag     --merge
overwrite policy  fill null probe_scores ONLY; never overwrite in_house, public,
                  pareto_db, capabilities, guardrails
leaderboard fields id, calibration.probe_scores, in_house.wall_clock_samples_s,
                  recommended_roles
```

The harness's 5 probe IDs match `merge_contract.probe_ids`; `public.no_public_benchmark_found[]` gives the machine-readable `NO_PUBLIC_BENCHMARK_FOUND` board list per model (122 markers total). On merge, set `calibration.status` to `PARTIAL`/`COMPLETE` and recompute `needs_calibration` from the remaining null slots.

---

## 8. Deliverable receipts

- Atlas: `cartography/MODEL_CAPABILITY_ATLAS.md` (this file)
- Profiles: `data/model_empirical_profiles.json` — **valid JSON, 20 models, 147 cited public datapoints, 122 `NO_PUBLIC_BENCHMARK_FOUND` board markers, 20/20 `needs_calibration`**
- Receipt: `scratch/lpi182_calibration/ATLAS_RECEIPT.md` (<=15 lines)

**Bottom line:** public leaderboards rank the *frontier* tier convincingly (Astra/Fable/Neon/Opus), but they say almost nothing about our actual workflows — Lean 4 formalization, adversarial gap-hunting, cross-domain synthesis, and `3× R4` staging. Our in-house receipts show a different hierarchy: `gemini-4-neon-xhigh` and `gpt-6.3-astra` dominate Lean formalization; `mistral-5-0-flash`, `claude-opus-5-5` and the `SOP-11` audit panels dominate gap-hunting; `gpt-6.2-sol` and the DeepSeek flash rails dominate fast verification. The brand-new models (`amazon-ergo-1.0`, `mistral-5-0-flash/nano`, `deepseek-v4.1-flash-1214`) have `NO_PUBLIC_BENCHMARK_FOUND` on most boards — which is exactly why the 5-probe calibration harness is needed before we trust any routing derived from public scores alone.

---

## 9. LPI-190 — DeepSeek v4.1 Flash 3-CLI shootout and Frontier Trial

- **Wall-time shootout (3 CLIs, same prompt set):** `hermes` **198.1s** vs `opencode-go` **351s** vs `commandcode` **361s**; all three **138/138** checks, **5/5 PASS** — `hermes` is the fastest rail at parity of correctness.
- **Live Frontier Trial verdict for `hermes/deepseek/deepseek-v4.1-flash-1214`: PASS — PROMOTED TO FRONTIER TIER.**
- Solo-proved **4 Pure-`Init` Lean `4.36.0` modules** (135 theorems: `Sym2CubicHankel`, `HankelMomentCone`, `CubicSkewSeparator`, `HigherSymPowers`) with `leanchecker -v` and `leanchecker --fresh` **RC=0** on every module, `0` `sorry`, `0` custom axioms.
- **2,270 exact `3× R4` checks** on the $\mathrm{Sym}^2/\mathrm{Sym}^3/\mathrm{Sym}^4\,E$ Hankel/Stieltjes moment cones; byte-identical stdout SHA-256 across `-I -B`, `-I -O -B`, `-I -B -W error`.
- **Ops note:** per-run Hermes turn budget ~11 min requires chunking multi-module + staging tasks into 2 steps.
- Commit `22df5aa3ca74ffccc5adb58ed1c5a2cf897b3767` on `feat/sym2-cubic-hankel-key-and-higher-sym-powers` (staged, not pushed); receipt: `scratch/lpi190_deepseek_frontier_trial/RECEIPT_FRONTIER_TRIAL.md`.

## 10. LPI-193 — DeepSeek v4.1 Flash CLI Priority Waterfall + Frontier Ceiling Ladder

- **CLI priority waterfall (`LPI-193`, `2026-12-20T06:00Z`):** `commandcode` #1 -> `opencode-go` #2 -> `hermes` #3 last (conserve Hermes catalog). Hermes per-turn run limit raised: `~/.hermes/config.yaml` `agent.max_turns` **150 -> 300** (Hermes default 500); `ext_worker_run.py` hermes invocation `--max-turns` **48 -> 200**. Backups: `~/.hermes/config.yaml.bak.lpi193`, `scratch/lpi193_deepseek_ceiling/ext_worker_run.py.bak`. Verified: `py_compile` PASS, YAML load PASS, `hermes chat --help` OK (no API tokens burned).
- **Progressive Frontier Ceiling Ladder (DeepSeek v4.1 Flash):**

| Rung | Target | Status | Theorems |
| :---: | :--- | :--- | :---: |
| 0 | `math0#289` | PASS | 135 |
| 0.5 | `math0#290` | PASS | 115 |
| 1 | `VP!=VNP` 3-CNF->HC + BSS `4/3` Lean ceiling (`EXP-Q-LPI193-RUNG1`) | PASS (forward) / CEILING (Round-2 converse) | 120 forward + char-2 `perm`/`det` |

- **Measured empirical frontier ceiling (`LPI-193`, `2026-12-20`):**
  - **PASS (Sweet Spot):** Forward Pure-`Init` Lean 4.36.0 libraries + exact-`Fraction` verifiers — `math0#289` (135 theorems), `math0#290` (115 theorems), Rung 1 forward (120 theorems + char-2 `perm`/`det`).
  - **FAIL / Ceiling (`rc=124` thinking spiral, 2.3–3.7 MB thinking logs, 0 file edits saved):** Multi-invariant reverse-induction converses in large Lean files (Rung 1 Round-2 `splitCNF` converse) and open combinatorial discovery (`1337isnot1337/solved-conjectures#2074` quadratic-phase rank of `AND_n`, 2× 600s timeouts).
  - **Routing takeaway:** keep DeepSeek v4.1 Flash (`commandcode` #1 → `opencode-go` #2 → `hermes` #3) on bounded forward formalization & exact verification; route reverse-induction proofs and open discovery to `gpt-6.3-astra`, `vibe/mistral-5-0-flash`, or `claude-opus-5-5`.
- Escalate rung-by-rung until the empirical ceiling on `commandcode/deepseek/deepseek-v4.1-flash` (waterfall #1); prereg sha256 `643726e95583af43b1ec45e7d2ca8749530ae9d1a77f9850b06a0387099af5ae`. Ceiling measured — see above.

---

## 11. LPI-203 — Codex/Model CLI Routing Policy (2026-12-20T08:57:37Z)

- **Codex routing (strict):** Codex is used **only** for (a) fast cheap work — `gpt-6.1-terra` — or (b) top-tier frontier — `gpt-6.3-astra`. **`gpt-6.2-sol` is retired from the mid-tier** and must not be routed there.
- **Mid-tier waterfall (strict order):**
  1. `vibe/mistral-5-0-nano`
  2. `glm-5.3-flash` — on `commandcode` and `opencode`
  3. `hy4-flash` — on `opencode`
- **Ledger:** `cartography/PI_INBOX.jsonl` (`LPI-203`, ACTIVE) + `cartography/PI_IDEAS_LEDGER.md` (LPI-203, ALIVE).
