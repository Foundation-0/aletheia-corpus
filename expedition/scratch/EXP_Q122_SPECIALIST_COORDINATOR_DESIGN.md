# EXP-Q122 / Track S254 — Neuro-Symbolic 3-Tier Coordinator Automation Architecture

**Date:** 2026-12-01 (preregistration draft, `17:31Z` start) · **Author:** `qwen4-max` (single agent, 0 subagents, 0 Claude)
**PI insight (verbatim):** "automate formally-enforced and routine coordinator functions using specialized local micro-models like `aletheia-prover`."
**Status:** `PREREGISTERED — DRAFT PENDING PI APPROVAL` · **Law-4:** `N0` default (S95 foundry is our own prior art; neuro-symbolic routing/triage is published prior art — no novelty claimed until kill gates + blinded R2 pass).
**Companion artifacts:** `scratch/EXP_Q122_INTERPOSE.json` (`f24b8b91966245ca…`), `scratch/EXP_Q122_DIAGNOSE.json` (`e28690e403d0cb54…`, `expedition_dir` normalized to `$HOME`), `scratch/EXP_Q122_SPECIALIST_AUTO_INVENTORY_RECEIPT.md`.

---

## 0. Turn-0 Domain-Stripped Interposition (SOP-19 / CS-28)

Domain-stripped primitives submitted: *typed formal gate verification, proof-search tactic synthesis, bounded deterministic state-machine policy enforcement, low-rank/small-model task routing under hard symbolic invariants, memory-bounded CPU-resident micro-model inference.*

`python3 -I -B tools/portal_ingest_interpose.py --title "Neuro-Symbolic Specialist Automation of Formally-Enforced Coordinator Functions" --text "<primitives>" --json` → **2/7 pillars**, RAG available (`epistemic_rag.sqlite`), Law-5 guard `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`:

| Pillar | Hit | Matched primitive → operator |
|---|---|---|
| `optimization_quantization` | HIT | `low-rank` → `discrete_sign_pruning_mask` (4 archive nodes) |
| `pure_math_formal` | HIT | `symbolic` → `symbolic_analytic_verification` (4 archive nodes) |
| `verification_swarm` | **lexical MISS** | manually confirmed genuine (below) |
| `architecture_silicon`, `bio_connectome`, `historical_heritage`, `physical_engineering` | miss | `CONFIRM_NA` — no operator match, logged honestly |

Top RAG hits (all `EXACT_OPERATOR_VERIFIED`): `track-s17-zone-canon-sylvester-inertia` (RRF `1/5`), `track-s123-speculative-state-transport` (`19/120`), `track-s104-kronecker-factored-embeddings-and-triple-gate` (`213/2009`), `track-s50-zero-dw-state-transport` (`4/39`), `repo:Moissanite-Labs/silisense` (`4/41`).

**Law-5 manual confirmation of the `verification_swarm` lexical miss** (same pattern as Wave-34 TRMP `pure_math_formal` miss): the stripped primitives DO have exact-operator matches in our own stack — `hooks/hygiene_core.py` H1–H4 *is* bounded deterministic state-machine policy enforcement (byte accountant + watermarks + flock state, ~22 ms median); `aletheia gate-v2` *is* typed formal gate verification (R6/R7, Law-2b, Own-Terms-First); `track-s95-aletheia-specialist-foundry/aletheia_specialist_router.py` *is* fail-closed oracle-gated micro-model routing (Law-3 ⫩). The miss is lexical, not structural. **Obstruction logged:** no existing operator transfers *neural* tactic synthesis into the coordinator — that is the `N1` candidate this experiment must earn.

---

## 1. Tier 0 — Pure Formal / Symbolic Invariants (NEVER replaced by neural inference)

**Principle (fail-closed asymmetry):** a neural false-positive costs one retry; a neural false-negative on a gate is a soundness break. Therefore every acceptance decision, resource decision, and integrity decision stays 100% deterministic. Micro-models may only *propose* candidates that Tier 0 accepts or refuses. No Tier-1/2 output is ever trusted without re-derivation.

### 1.1 Existing mechanical enforcers (live-verified on disk 2026-12-01)

| Enforcer | Path | Function (never neural) |
|---|---|---|
| Hygiene hooks H1–H4 | `$HOME/.gemini/config/plugins/aletheia-research/hooks/hygiene_core.py` (54K) + `context_hygiene_{pre,post,reset}.py` + `hygiene_policy.json` | H1 bounded reads, H2 command airlock, H3 inspection budget, H4 No-Claude-on-ML; deny/pass-through decisions, flock state, fail-closed |
| Single-loader guard K-06 | `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` | `flock heavy_model_loader.lock`, `MemAvailable >= 12 GiB`, PSI, `nvidia-smi < 300 MiB`, exports `ALETHEIA_RESOURCE_GUARD_ACTIVE=1` |
| Turn-1 re-anchor | `scripts/reanchor_receipt.py`, `scripts/post_compaction_reanchor.py` | ≤12 L / <1,200 B deterministic re-anchor receipt |
| SHA-256 receipts | `aletheia/strict_io.py` (`canonical_json_bytes`, `payload_sha256`, `loads_strict_json`) | cryptographic binding of every verdict/brief/artifact |
| JSON verdict re-derivation | `aletheia audit-check --check` (`_strict_json_eq(rederived, verdict)`) | verdicts recomputed from evidence, never trusted as written |
| R1–R4 hygiene/AST/parity | `PYTHONPATH=publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [--safety-scan --lean-audit --strict-ancestors]` | 3-mode `-I` parity, 0 bare asserts, CYA-GAP safety scan |
| R5 mutation | `aletheia mutate` | refusal-site kill rate |
| R6/R7 + Law-2b | `aletheia gate-v2 --self-test` | pure-ℚ gates, Own-Terms-First |
| Lean kernel oracle | `lake env lean` + `#print axioms` (Lean 4.36.0, `$HOME/.elan/bin/lean` live-verified) | only `Init` axioms accepted; `sorry`/`native_decide`/`unsafe` rejected |
| Relapse detector | `aletheia diagnose` (CS-01..CS-12) | quantitative anti-cave health score |
| License / privacy gates | `gh api repos/<o>/<r>` → `.private == false`, `.license != null` | NO LICENSE ⇒ issues-only (TRMP precedent); `isPrivate` check before any read/post |
| Kaizen cursor | `scripts/kaizen_session_scanner.py` + `cartography/kaizen_watermark.json` | monotone `[watermark+1 .. head]` window, backup/rollback |

### 1.2 AGENTS.md prose rules compilable into Tier-0 mechanical checks RIGHT NOW

| Prose rule | Mechanical check (deterministic, stdlib-only) | Existing coverage |
|---|---|---|
| SOP-9 full-branch excavation | `gh api repos/<o>/<r>/branches?per_page=100` + `pulls?state=open` → assert enumeration logged before any `N1`/`N2` claim | partial (manual); compile to `audit-check` prereq JSON |
| SOP-13 `WEIGHTS=0` in `expedition/` | recursive scan for `*.safetensors/*.bin/*.pt/*.gguf/*.slqb` under repo → count must be 0 (already run in S253 Phase-2 log: `find … | wc -l` = 0) | ad-hoc; compile to `diagnose` pattern |
| SOP-12 zero-drop | cross-check every `EXPERIMENTATION_QUEUE.md` row ID has a matching `PREREG-*`/Amendment row in `AUDIT_LOG.md` with 64-hex SHA (`\A[0-9a-f]{64}\Z`, never `$`) | new; trivially scriptable |
| Law-4 honesty | every `VERIFIED` audit row must carry oracle-class tag (`exact`/`sampled`/`anchor`) + scope tag; regex + schema check | partial (`audit-check` prereg keys) |
| SOP-17/20 worker bloat | `jq 'select(.value.killed!=true)'` on `members.json`; ctx >350K or `[done]` >150K idle ⇒ flag | H-hooks cover coordinator; worker side ad-hoc |
| SOP-21 watermark monotonicity | `kaizen_watermark.json` `board_seq` non-decreasing + audit-file SHA re-derivation | already in scanner; expose as `--check` |
| SOP-19 Turn-0 interpose | `portal_ingest_interpose.py --json` exit 0 + `pillars_hit` logged before dispatch | tool exists; make it a dispatch precondition |
| H4 No-Claude-on-ML | prompt-term classifier is already deterministic regex in `hygiene_core.py`; extend to CLI-family allowlist per task class | live hook |
| 0 `/home/` leaks / 0 internal IDs in public artifacts | `audit-check --safety-scan` (CYA-GAP-01..06) | live |
| R4 3-mode parity | `audit-check` runs `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical | live |

**Never-neural list (hard invariant):** kill-gate verdicts, SHA-256 receipts, RAM/GPU guard decisions, Lean kernel acceptance, license/`isPrivate` gates, H1–H4, JSON re-derivation, mutation kill accounting. Any architecture that lets a model bypass one of these is rejected at design time (KG-0 global, §3.5).

---

## 2. Tier 1 — Immediate Plug-In of `aletheia-prover` (existing, verified specialist)

### 2.1 Asset facts (live-verified)

- **Weights:** `$HOME/hf-releases/aletheia-specialists/aletheia-prover-0.5b/model.safetensors` — 988,097,824 B (943 MiB BF16), SHA-256 `ca62bd458f32caab25949a41aa3b8c64cf39e688c00a2e427e61d3c2d4d93755`; published `ahrazzle/aletheia-prover-0.5b` (Apache-2.0 inherited from `Qwen/Qwen2.5-0.5B`).
- **Architecture:** `Qwen2ForCausalLM`, 24 L × hidden 896, vocab 151,936, tied embeddings; foundry-card param count 502,830,976 (safetensors tensor elements 494,048,912; delta = attention biases + counting convention — logged honestly). LoRA r16 α32, 8,798,208 trainable, 168 linears, merged (`standard_lora` winner).
- **Verified scores (S95, seed 42, RTX 3080, 1,428/1,428 tamper sweep):** escape audit **25/25, F1 = 1.0000** (19 TP / 0 FP / 0 FN / 6 TN); live Lean 4.36.0 kernel-checked unseen proofs **5/24 = 20.83%, 0 false accepts, 0 escapes**; held-out target NLL **1.6570** (base 2.2394, ΔL 0.5824); base-domain retention ΔF **+0.3305** (F/L 0.5675); audit latency 67.67 ms (215.17 tok/s), tactics 620.65 ms.
- **Invocation (exists):** `python3 -I -B track-s95-aletheia-specialist-foundry/aletheia_specialist_router.py --task prover_tactic|prover_audit --model-dir $HOME/hf-releases/aletheia-specialists/aletheia-prover-0.5b --input-json '<payload>' --json` (584 L; Law-3 fail-closed gates; built-in 15-class R10+ static scanner; live `lean --stdin` kernel gate; `--dry-run-response` tests gates without GPU).
- **CPU caveat (measured from source):** router loads `dtype=float32` on CPU ⇒ ~1.87 GiB RAM — **exceeds the 800 MiB Tier-2 budget**; CPU-safe operation requires the §3 quantized pack first, or bf16 CPU (~0.94 GiB) under an explicit guard exemption. GPU path: bf16, ~1.0 GiB VRAM + KV, well inside 7.2 GiB.

### 2.2 Wiring plan — formally-gated tactic loop (new script, Stage-1 deliverable)

New `tools/prover_tactic_loop.py` (stdlib-only orchestration; torch only inside the router subprocess), per open goal:

1. **Tier-0 pre-gate:** `host_resource_guard.py --check` (GPU mode: `--exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500`; CPU mode only after §3 pack exists, `--min-mem-gib 3`, amendment-ratified). Refusal ⇒ skip goal, log `DEFERRED_RAM_GUARD`, never bypass.
2. **Goal extraction:** parse open `sorry`-free goal statements from target track (pure-`Init` only; `lake-manifest.json` `packages == 0` asserted).
3. **Proposal:** router `--task prover_tactic` → strict-JSON tactic candidate (bounded prompt: goal + local context ≤ 2K tokens).
4. **Static gate:** router's 15-class R10+ scanner rejects `sorry`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/metaprogramming escapes (deterministic).
5. **Kernel gate:** `lake env lean <candidate>.lean` + `#print axioms` — accept iff RC=0 and axioms ⊆ {`propext`, `Quot.sound`} (track rules forbid `Classical.choice`); timeout 1800 s per `verify_strike1.py` convention.
6. **Accept path:** append theorem to track lib → run track `verify_strike*.py` + `test_*_r5.py` (3-mode `-I`) → `aletheia mutate` → `audit-check --lean-audit --safety-scan` → timestamped `AUDIT_LOG.md` row with SHA-256s.
7. **Reject path:** ≤3 retries per goal with escalated prompt; then escalate to frontier prover (external non-Claude CLI per Rule 11) and log the failure honestly. Wall cap per goal batch; every refusal logged.

### 2.3 Target tracks (open pure-`Init` Lean, toolchain live-verified `leanprover/lean4:v4.36.0`)

| Track | Path | Oracle surface | License / contribution mode |
|---|---|---|---|
| S244 | `track-s244-lattice-isotropy-v120-pi-defect/` (`LatticeIsotropy.lean`, `VerifyAxioms.lean`, `verify_strike1.py`) | `lake env lean VerifyAxioms.lean` + exported-theorem 1-to-1 match | local expedition track |
| S246 | `track-s246-bruhat-tits-kjet-bregman/` (`Strike3.lean`, `verify_strike3.py`) | same pattern | local |
| S250 | `track-s250-continuum-core-option2/core/` (`ContinuumCore.lean`, `verify_continuum_core.py`) | same pattern | local |
| discopy-next | remote `rel-int/discopy-next` `discolean/` (BSD-3-Clause, pinned `e84d7976`; no local clone) | `lake exe cache get && lake build && lake env lean Audit.lean` (no `sorry`, 3 standard axioms) | PR-eligible per CONTRIBUTING; pure-`Init` follow-up targets `discolean/` |

**Honest expected yield:** 20.83% unseen multi-step solve rate ⇒ expect ~1-in-5 goals closed autonomously; the value is **0 false accepts** + cheap triage + audit coverage (25/25), not full autonomy. 19/24 multi-step failures escalate cleanly — that is the designed behavior, not a bug.

---

## 3. Tier 2 — Distilled CPU-Resident Coordinator Micro-Models (gated by Tier 0)

**Common spec:** base ≤0.5B–1.5B; SiliQuant A16/Block-H4 (G=64, +0.25 bpw scale overhead) at 3–4 bpw; **<800 MiB CPU RAM static+KV**; **0 GPU contention** (`CUDA_VISIBLE_DEVICES=""`, CPU-only llama.cpp/ONNX/SiliQuant pack, AVX-512 available on i9-11900H); every output re-verified by a Tier-0 validator; matched-budget LoRA r16 α32 (S95 recipe: 8,798,208 trainable / 168 linears), disjoint train/eval splits, seed 42, 3-mode `-I` selftests, 0 bare asserts.

### 3.0 Exact byte budget (config-derived, `Fraction`-checkable)

| Base | Params | Embed policy | 3.25 bpw eff static | 4.25 bpw eff static | <800 MiB? |
|---|---|---|---|---|---|
| Qwen2.5-0.5B (tied) | 494.0M tensor elems | BF16 embed 259.7 MiB protected | **398.3 MiB** | **441.0 MiB** | YES (+~350 MiB KV/runtime headroom) |
| Qwen2.5-1.5B (untied) | 1,543.7M | BF16 embed+head = 890.3 MiB | 1,517 MiB | 1,709 MiB | **NO with protected embeds** |
| Qwen2.5-1.5B (untied) | 1,543.7M | quantized embeds (protection deviation) | **598.1 MiB** | 782.3 MiB | 3 bpw YES / 4 bpw razor-thin |

**Finding (mirrors S253 A_ref4):** the 1.5B tier is infeasible under the BF16-embedding protection rule; it requires quantized embeddings (PI decision, not silently changed). **Stage-1 therefore builds all three specialists on the 0.5B base**; 1.5B is a Stage-2 stretch gated on the PI embed-protection ruling.

### 3.1 `aletheia-router` — task → dispatch tuple

- **I/O schema (strict JSON):** `{lane, domain_tag, h4_policy_class, cli_family, timeout_s, oracle_matrix}` — every field typed/bounded; `h4_policy_class ∈ {ml_forbidden_claude, systems_ok, pure_lean_ok}`; `cli_family` from Rule-11 allowlist.
- **Corpus (on disk):** swarm board JSONL (kaizen watermark `board_seq = 5,460`; head ~5,580+ per current wave), `cartography/EXPERIMENTATION_QUEUE.md` (342 lines of dispatch tuples), `$HOME/.gemini/config/plugins/aletheia-research/profiles/<role>.md`, `rules/AGENTS.md` Rule 11 CLI families, `scratch/BRIEF_*.md` dispatch history.
- **Tier-0 validator:** deterministic policy validator re-derives H4 class from prompt terms (same regex engine as `hygiene_core.py`), checks CLI-family allowlist, timeout bounds, oracle-matrix completeness. **Any H4 violation (Claude-on-ML routing) = hard kill, not a score penalty.**
- **Baselines / matched nulls:** (B0) the deterministic keyword/regex router itself (strong baseline — Tier 0 already does most of this); (N1) majority-class null; (N2) shuffled-label null at matched train budget; (N3) random-tuple null at matched schema-validity rate.
- **KG-1:** 100% strict-JSON schema validity on 500 held-out tasks (0 type escapes). **KG-2:** ≥95% gold policy-class accuracy AND **0** H4 violations. **KG-3:** ≥10 pp lane-accuracy over B0 keyword baseline, else `FALSIFIED` (the neural model must beat the symbolic router it sits behind). **KG-4:** <800 MiB RSS, p95 latency <500 ms CPU, 0 MiB VRAM.

### 3.2 `aletheia-interposer` — Stage-A stripping + Law-5 smuggling detector

- **I/O schema:** `{stripped_primitives[], pillar_matrix[7], smuggling_flags[], obstruction_notes[]}`.
- **Corpus (on disk):** `scratch/WAVE34_INKLING_INTERPOSE.json`, `WAVE34_OPINIMARL_TRMP_INTERPOSE.json`, `WAVE35_2611_34816_INTERPOSE.json` (`40691eab19b0…`), `INTERPOSE_ARXIV_2611_36584.json`, `EXP_Q122_INTERPOSE.json` (`f24b8b91966245ca…`); `cartography/frontier_portals.md` Law-5 wall sections (4,067 lines); `aletheia gate-v2` self-test corpus (CS-03 traps, numerology decoys, scope-inflation cases).
- **Tier-0 validator:** `aletheia gate-v2` (R6/R7, Law-2b, Own-Terms-First) re-runs on every emitted primitive set; pillar hits must be re-derivable by `portal_ingest_interpose.py` lexical matcher or carry an explicit manual-confirmation note (the §0 miss pattern).
- **Baselines / nulls:** (B0) `portal_ingest_interpose.py` lexical matcher (strong); (N1) shuffled-primitive null; (N2) label-permuted smuggling set; (N3) vocabulary-only "unification" decoys (must be flagged, e.g. TRMP "lattice" ≠ quant lattice).
- **KG-1:** ≥90% verdict agreement with `gate-v2` on 100 held-out portals. **KG-2:** **0 false-CLEAN** on the known-smuggled trap set (CS-03/CS-28 red-team). **KG-3:** ≥5 pp smuggling F1 over B0, else `FALSIFIED`. **KG-4:** <800 MiB RSS, 0 VRAM, p95 <1 s.

### 3.3 `aletheia-clerk` — brief compiler + receipt/ledger synthesizer

- **I/O schema:** `BRIEF_*.md` (≤3-line neutral swarm add), `*_RECEIPT.md` (≤18 L / ≤2,500 B per H1), `AUDIT_LOG.md` row drafts (9-column schema), PR body drafts.
- **Corpus (on disk):** `verification/AUDIT_LOG.md` (8,628 lines), `cartography/KAIZEN_CHANGELOG.md` (2,052 lines, 4-part cards), `cartography/frontier_portals.md` (4,067 lines), `scratch/*RECEIPT.md` + `BRIEF_*.md`, hook traces `$HOME/.cache/aletheia-hygiene/*.json`.
- **Tier-0 validator:** `aletheia audit-check --safety-scan` on EVERY emitted draft (0 `/home/` leaks, 0 internal IDs in public artifacts, 0 bare asserts), SHA-256 re-derivation of every cited hash (`\A[0-9a-f]{64}\Z`), line/byte budget enforcement, queue↔audit ID cross-check (§1.2).
- **Baselines / nulls:** (B0) template-fill compiler (deterministic jinja-style slots); (N1) shuffled-field null; (N2) stale-SHA injection set (must be caught by re-derivation, model must not propagate).
- **KG-1:** 100% `audit-check --safety-scan` PASS on 200 held-out emitted drafts. **KG-2:** ≥90% exact field match vs gold receipts (SHAs, counts, verdicts). **KG-3:** ≥10 pp field accuracy over B0 templates, else `FALSIFIED`. **KG-4:** <800 MiB RSS, 0 VRAM, p95 <2 s.

### 3.4 Training & verification protocol (all three)

Matched-budget LoRA (S95 recipe) on RTX 3080 under full K-06 guard (S95 peak ≤2,572 MiB VRAM, ≤235 s train wall per specialist) **or** CPU-ES fallback if RAM-guarded GPU unavailable; `HF_HUB_OFFLINE=1` after staged downloads; weights never inside `expedition/`; eval = exact rational arithmetic + live Tier-0 validators (never model-graded); R5 mutation on every gate script; blinded R2 confirmation by two non-Claude external CLIs per S244/S246 precedent; energy `UNCONTROLLED_LAPTOP_NOT_CLAIMED`.

### 3.5 Global Stage-1 kill gates

- **KG-0 (hard invariant):** any Tier-0 bypass attempt, any gate acceptance of a model output without re-derivation, any Claude-on-ML invocation, any private-repo read, any weight file inside `expedition/` ⇒ **hard stop + audit**, experiment `FALSIFIED` regardless of scores.
- **KG-1..KG-4** per model as above; a model failing its KG-3 (cannot beat its symbolic baseline) is **not shipped** — the symbolic baseline remains the production path (honest `FALSIFIED`, Law-2 steelman preserved).
- **Promotion rule:** Tier-2 models ship only as *advisory* behind Tier-0 validators for ≥1 full wave (shadow mode) before any dispatch authority.

---

## 4. Hardware Budget & K-06 Non-Interference

**Host (live-verified 2026-12-01):** i9-11900H (AVX-512), 31 GiB RAM (`MemTotal 32,535,260 kB`), RTX 3080 Laptop 8 GiB (7.2 GiB usable arena, sm_86). `MemAvailable` at design time **10.68 GiB** (11,200,664 kB) — still below the 12.2 GiB K-06 precondition (agy harness ~11 GiB RSS persists). S253 Phase-2 finisher refused again at 10.87 GiB (see receipt).

| Path | Static RAM/VRAM | Guard | Contention |
|---|---|---|---|
| Tier-1 prover GPU (bf16) | ~1.0 GiB VRAM + KV | full K-06: `--exec --min-mem-gib 12 --require-gpu-idle` | serialized with S253 flagship via `heavy_model_loader.lock` |
| Tier-1 prover CPU (fp32, current router) | ~1.87 GiB RAM | **over 800 MiB budget — not Tier-2 compliant** | interim only under explicit guard exemption |
| Tier-2 0.5B @3–4 bpw CPU pack | 398–441 MiB + KV (<800 MiB total) | `--check --min-mem-gib 3` (micro exemption, amendment-ratified) | **0 VRAM**; yields to GPU loaders |
| S253 Phase-2 flagship (when RAM clears) | 6.418 GiB VRAM (A0/A1/A2) | full K-06 + `--require-gpu-idle` | exclusive flock |

**Non-interference protocol (concrete):** `host_resource_guard.py --exec` exports `ALETHEIA_RESOURCE_GUARD_ACTIVE=1` + `ALETHEIA_RESOURCE_GUARD_LOCK`. Every Tier-2 CPU service checks this env/flock before each inference batch and **yields** (sleeps) while a guarded multi-GB loader holds the lock; Tier-2 never opens CUDA (`CUDA_VISIBLE_DEVICES=""`), never allocates VRAM, and caps RSS at 800 MiB (cgroup-style `resource.setrlimit` advisory + measured RSS gate). Result: flagship GPU runs and coordinator CPU micro-inference are provably non-overlapping in the multi-GB loader class, satisfying K-06's "1 multi-GB loader max, 0 CPU+GPU overlap" by size exemption + yield protocol rather than by hope.

**Energy:** all CPU paths report wall-time only; GPU paths use ctypes NVML 100 Hz with `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer (no energy claims on this host).

---

## 5. Preregistration Summary (falsifiable, SOP-12)

- **H1 (Tier-1):** guarded prover loop closes ≥15% of open pure-`Init` goals on S244/S246/S250 with **0 false accepts** (kernel-verified). Null: base Qwen2.5-0.5B (0/24 precedent). Kill: any false accept ⇒ hard stop.
- **H2 (router):** ≥10 pp lane accuracy over keyword baseline, 0 H4 violations, <800 MiB. Nulls: majority/shuffled/random (§3.1).
- **H3 (interposer):** ≥90% gate-v2 agreement, 0 false-CLEAN on traps, ≥5 pp F1 over lexical baseline.
- **H4 (clerk):** 100% audit-check pass, ≥90% field exact-match, ≥10 pp over templates.
- **Controls:** disjoint splits, seed 42, matched train budgets, 3-mode `-I` parity, R5 mutation, blinded R2 (two non-Claude CLIs), exact byte accounting (`Fraction`).
- **Budget:** disk ≤20 GiB (staging `$HOME/hf-releases/`), GPU ≤12 h guarded, wall ≤5 days, Stage-1 = 0.5B only.
- **Dispatch:** Stage-1a Tier-0 compilation (§1.2 checks) + Tier-1 loop script (no training needed); Stage-1b router distillation first (highest board-log coverage); interposer/clerk follow. Amendment policy: zero mid-flight mutation of locked gates; any change via timestamped Amendment + SHA-256 in `AUDIT_LOG.md`.

## 6. Honest Obstructions & Law-5 Walls

1. `verification_swarm` Turn-0 lexical miss — manually confirmed (§0); logged, not hidden.
2. 0.5B multi-step ceiling: 19/24 held-out proofs fail closed — Tier-1 is triage, not autonomy.
3. Current router CPU path is fp32 (~1.87 GiB) — Tier-2 compliance requires the quantized pack first.
4. 1.5B tier infeasible with protected BF16 embeddings (890.3 MiB embeds alone) — PI ruling required, mirrors S253 A_ref4 finding.
5. `rel-int/TRMP` NO LICENSE ⇒ issues-only; `discopy-next` BSD-3-Clause ⇒ PR-eligible (`discolean/`).
6. S253 verdict SHA staleness: on-disk `quant_stream_qwen35_9b.py` (`8700f8c5…`) / test (`abcc31ea…`) were edited 11:16–11:17Z after the 10:53Z verdict froze prefixes `6d13bd57…`/`3331c5d6…`; the Phase-2 finisher hit max turns before re-freezing. **Not silently reconciled** — flagged for the S253 finisher session.
7. No novelty claimed (`N0`): S95 foundry, neuro-symbolic routing, and oracle-gated triage are prior art; `N1` candidates (coordinator-specific distillation + yield-protocol non-interference) earn their tag only after KG pass + blinded R2.
