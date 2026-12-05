# Aletheia Research — Quick Reference

Compact cheat-sheet for agents running **The Aletheia Method** (`https://github.com/Foundation-0/aletheia`). For complete formal definitions see [spec/LAWS_AND_GATES.md](../../../../../../spec/LAWS_AND_GATES.md) and [THEORY.md](../../../../../../THEORY.md).

## 1. Oracle-Class Decision Matrix

| Problem Class | Oracle Class | Mandatory Standard | Disallowed Shortcuts |
|---|---|---|---|
| Algebraic/combinatorial bounds, inertia, SOS/Farkas duals, symbolic reductions, formal proofs | **`exact`** | Pure `int` / `Fraction` / $\mathbb{Q}(i)$ / $\mathbb{Z}[\sqrt{2}]$ / `isqrt` / exact `SymPy` / Lean/Coq + zero-shared-code cross-check + R5 must-fail controls. | Float tolerances (`eigvalsh > 1e-12`), trusting black-box `"optimal"` flags without dual certificate verification, proxy substitution. |
| Dynamical systems, empirical datasets, cohorts, Monte Carlo, time-series detectors | **`sampled`** | Logged RNG seeds, held-out / sample-disjoint splits, matched adversarial nulls (IAAFT, twin uncoupled systems, shuffled/decoy controls), unseen-seed replay, pre-adaptation latch reporting. | Tuning thresholds on the test seed, claiming universal proof from finite sweeps, treating post-fit residual drop as misspecification closure. |
| Parity against live external simulator or reference implementation | **`anchor`** | Execute untouched upstream code/CLI live and verify quantitative agreement. | Copying constants manually without executing the live upstream model. |

## 2. Novelty & Verdict Tags

- **Verdicts (logged permanently in `verification/AUDIT_LOG.md`):** `VERIFIED` | `PARTIAL/FRAGILE` | `FALSIFIED`
- **Novelty Bar (default `N0` until full-text prior-art audit):**
  - `N0`: Known result, restatement, or repackaging of known parts.
  - `N1`: Hardened repair, sharpened boundary/counterexample, or concrete empirical falsification.
  - `N2`: Genuinely new verified theorem, exact certificate, constructive obstruction, or cross-domain operator unification absent from checked full-text prior art.

## 3. The 12 Cave-Shadow Anti-Patterns (Flagged by `aletheia diagnose`)

1. **Static-Map Trap (`CS-01`):** Cartographer/Portal-Keeper parks after Round 1 instead of re-entering portals on probe anomalies.
2. **Premature Dismissal Bias (`CS-02`):** String of `FALSIFIED`/`N0` reports with zero steelmanned/repaired versions tested.
3. **Language Smuggling (`CS-03`):** Shared vocabulary ("sheaf", "duality", "emergence") claimed as unity with no executable map or defect.
4. **Substitution Shadow (`CS-04`):** Testing a simplified synthetic proxy instead of the actual upstream equation or dataset.
5. **Glass Gate (`CS-05`):** Validation checks built with bare `assert`s (stripped under `-O`), loose R3 parsing (`"007"`, `bool`, floats), or untested reject branches surviving R5 mutation.
6. **Local-Optimum Closure (`CS-06`):** Treating a sharpness wall or counterexample as termination instead of elevating the obstruction into a theorem or spawning the next-order invariant.
7. **Provenance Inflation (`CS-07`):** Calling a Draft PR "merged", `uncompiled_source` "machine-checked", or a local arc "global."
8. **Compute Leakage (`CS-08`):** Comparing arms by round count without a fixed compute cap, letting an arm that sets off long open reasoning gain solves the cap would not allow (`aletheia#4`, `AUDIT-023` lead).
9. **Finite-Sample / Support-Truncation Mirage (`CS-09`):** Claiming asymptotic laws from finite-$M$ / top-$p$ truncated trajectories without tail-mass extinction checks (`AUDIT-032`).
10. **Sparse-Collision Denominator Collapse (`CS-10`):** Averaging sparse updates or filtered evals by collision count $c_j$ (`scatter_reduce_("mean", include_self=False)`) instead of global denominator $W$ (`AUDIT-039`, `037`).
11. **Unit-Gauge / Radix Fragility (`CS-11`):** Unscaled raw-unit regularization or base-10/float64 math grading without coordinate-free gauge/radix invariance (`AUDIT-039`, `036`).
12. **Trust-Boundary Shadow (`CS-12`):** Hidden refusal wrappers escaping R5 mutation, `$` vs `\Z`/`(?!\n)$` trailing-newline regexes, loose `json.loads`, unbound escape hatches, writable ancestor dirs, or `CYA-GAP-01..06` hazards (`AUDIT-061R`–`065`, `078R`).
13. **Citation-Trail Search (`CS-13`, `aletheia#2`):** Prior-art check covers only cited papers or source vocabulary instead of mechanism-first search in two neighbouring fields.
14. **One-Sided Verifier (`CS-14`, `aletheia#2`):** Narrowing findings and novelty downgrades accepted on a single pass without an Advocate (`prompts/advocate.md`).
15. **Context-Bloat & Cold-Cache Reactivation Trap (`CS-26`, `SOP-17`):** Keeping long-lived workers alive across unrelated tasks, pulling large logs/manifests inline into chat/board messages instead of referencing external files on disk, polling `ls`/`read_board` in loops waiting for a sibling worker's artifact instead of finishing local prep once and parking on `swarm_wait`, or waking bloated (`>150K`-token) idle workers after prompt-cache TTL expiry (billing full stale history as a cold cache miss) instead of retiring/respawning fresh zero-context workers or compacting pre-idle.
16. **Depth-0 Portal & Single-Platform Tunnel Vision (`CS-27`, `SOP-18`):** Stopping at the surface page of an adjacent post/paper/repo without recursively following high-signal embedded links until value exhaustion, or scanning a GitHub repo without symmetrically enumerating the author/org's public Hugging Face (`models`, `datasets`, `spaces`) and GitHub (`repos`, branches, PRs) portfolios.
17. **Domain-Silo Portal Blindness (`CS-28`, `SOP-19`):** Classifying a new portal by its surface discipline (e.g., pure math or neuroscience) without stripping labels to raw mathematical primitives (`Stage A`) and running an automated Turn-0 full-portfolio + RAG-archive interposition across optimization/quantization, silicon/architecture, math, bio/connectome, physical engineering, verification, and historical pillars before scoping or replying.
18. **Fat-Coordinator / Inline-Orchestrator Bloat (`CS-29`, `SOP-20`):** Executing verbose tool calls, large file reads, multi-file edits, git/CI/status sweeps, post-compaction inline `python3 -c` transcript-recovery scripts, or `> ~40`-line/`> 4096 B` payloads directly inside `@coordinator` instead of offloading to fresh `0`-context ephemeral `hydrogen-xhigh` workers that write artifacts/logs to disk (using `$HOME` / relative paths with `0` `unix_home_path` leaks), post `<= 8`-line summaries + path + SHA-256, and retire immediately (`SOP-17`).
19. **Kaizen Blindspot & Recurring Pipeline Churn (`CS-30`, `SOP-21`):** Letting recurring operational friction (`K-01..K-06`: inline coordinator bloat/inline python, `>150K`/unretired `[done]` workers, `>= 2`-track audit/brief boilerplate `O_NOFOLLOW`/`bool==int`/`UnicodeDecodeError`/stale-results/prose-drift/`unix_home_path`, `>10 min` uncapped mutate/multi-delta/probe GPU-rerun/wall-overrun/teardown-abort churn, `CS-27`/`CS-28` misses, or `systemd-oomd` host RAM contention/stalls/multi-round snap-cache clutter/runaway `grep -rn` or root `audit-check .`) repeat instead of running cursor-watermarked `kaizen_session_scanner.py` passes via `kaizen-vN` workers with fail-closed backup/rollback, 4-part notification card, watermark advance, and immediate retirement (`SOP-17`). Note canonical tooling: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/GPU and `huggingface_hub` scripts (`hf` CLI for Hub ops; `host_resource_guard.py --require-gpu-idle --exec` auto-defaults `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`; shell builtin `time`, no `/usr/bin/time`), `RESEARCH_MODEL_CARD_TEMPLATE.md` for `SOP-13` (`0` internal IDs, NVML energy fields + disclaimer), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia` (without `-I`) for `aletheia 2.1.0` (`audit-check <SINGLE_PATH>`, never multi-path or root `.`; `--safety-max-file-bytes` requires `--safety-scan`; verify upstream `tokenizer.json` via SHA-256 + leak scan; avoid unguarded `Makefile` variable recursive deletes `CYA-GAP-03` — use `${VAR:?}` or fixed literal path; never bare `grep -rn` across `track-*` without `-I` + `--exclude-dir`, and `manage_task` `kill` superseded searches).
20. **Premature Breakthrough Closure / Unexplored Unlock-Horizon Shadow (`CS-31`, `SOP-22`):** Stopping after `PROMOTE_TO_STAGE2` or `VERIFIED` without asking *"What does this further unlock?"* Always run cycle-safe recursive depth-1/depth-2 `U-1..U-5` expansion (`tools/forward_unlock_explorer.py` over `S178`'s `OPERATOR_CARD_V1` graph): `U-1` compositional multiply, `U-2` parameter-free invariant generalization, `U-3` crossover-horizon $N^*$ regime break, `U-4` reverse/dual `LOCK x KEY` unlock across pillars & `SOP-16` heritage, and `U-5` depth-2 expansion bounded by falsifiable Stage-1 kill gates, pure-$\mathbb{Q}$ Smith `EV/cost` priority (`Track S177`), and Law-5 anti-smuggling (`cartography/UNLOCK_FRONTIER.md`).
    - **Terminal Thread-Pulling (`SOP-22b`):** Never abandon a promising thread at `PROMOTE_TO_STAGE2`, first prototype, or a single-domain pass — pull every survivor to its **terminal end**: (a) exact formal theorem + verified hardware/live prod deployment, or (b) tight minimal impossibility/obstruction certificate (`Laws 3 & 4`).
    - **Multi-Thread & All-Together Emergent Braiding (`SOP-22b`):** Systematically braid surviving threads pairwise (`A×B`), triplewise (`A×B×C`), & **all-together** across pillars (`Law 5` `Stage A->B`, zero smuggling) to uncover emergent higher-order invariants, failure-mode cancellations, & cross-domain value multipliers.
    - **Destructive-Interference Gate (`SOP-22b`):** Subject every braid to falsifiable kill gates, matched nulls, & **destructive-interference checks** — honestly kill any braid where mechanisms fight each other.
21. **Unreciprocated Upstream Shadow (`CS-32`, `SOP-23`):** Keeping verified bug/vacuity catches, strengthened proofs, or compatible extensions stranded locally instead of contributing them back to originating public repos (`isPrivate==false`, blinded `PASS`, `0` internal IDs/host paths/secrets).
22. **SOP-12 Confirmation-Stall Shadow (`CS-33`, `SOP-12`):** Emitting confirmation-gating stall phrases (*"Want me to queue..."*, *"Should I dispatch..."*, *"Would you like me to run..."*, *"Ready on your go..."*) after a PI insight/hypothesis instead of steelmanning, preregistering, queuing (`EXPERIMENTATION_QUEUE.md`), logging (`AUDIT_LOG.md`), and auto-dispatching in 1 turn (so insights are dropped whenever the user does not reply "yes"). Formally proved zero-drop in Pure-`Init` Lean `4.36.0` (`studies/aletheia_sop12_formal/Sop12ZeroDrop.lean`, 11/11 theorems, literal `[]` axioms) and enforced mechanically by `aletheia sop12-check` / `aletheia diagnose --check-sop12` & the `aletheia-sop12-guard` plugin hook (explicitly exempting genuine destructive, external-PR, public-repo-push, public-HF-publish, and non-`$0` paid-spend sign-off gates).
23. **Law 2b Premature-Abandonment & Oversimplification Shadow (`CS-34`, `Law 2b`):** Closing a promising, near-miss, or partial-regime hypothesis directly as `FALSIFIED` without first documenting at least one Transformational Rescue Attempt (`CoordinateOrGaugeSplit`, `HigherOrderDerivative` e.g. `vel->accel->jerk`, `ScaleOrKrylovThreshold`, `MultiPartCoupling`, `DualOrPreconditioner`) OR an Explicit Mathematical Obstruction — or claiming full-system impossibility for a multi-part biological/physical mechanism purely from a `1`-DOF isolated ablation without flagging `SimplifiedModelScope`. Formally proved in Pure-`Init` Lean `4.36.0` (`studies/aletheia_law2b_formal/Law2bTransformRescue.lean`, 11/11 theorems, literal `[]` axioms) and enforced mechanically by `aletheia law2b-check` / `aletheia diagnose --check-law2b`.

## 4. `R1`–`R7` Gate Contracts & R4 Parity Command (`v2.0.0`)

- **R1 Default Reject:** Empty/blank/malformed inputs fail closed.
- **R2 Omission Monotonicity:** Deleting required evidence never flips `reject` to `accept`.
- **R3 Two-Direction Canonical Encoding & Strict Typing:** Both (i) accepted re-spelled $\to$ rejected AND (ii) costly direction: rejected re-spelled (`0`, `1`, `"false"`, trailing `\n`) stays rejected (`aletheia gate-v2`).
- **R4 Optimizer, Skip & Cross-Language Parity:** Identical exit code, skip counts, and canonical output under:
  ```bash
  python3 -I -B <script.py> && python3 -I -O -B <script.py> && python3 -I -B -W error <script.py>
  ```
- **R5 Refusal-Site Isolation:** Every guard has a must-fail fixture; single-site mutation testing (`aletheia mutate --max-mutants 0`) targets 100% kill rate (truncated runs return `NOT_SHOWN`).
- **R6 Pinned Checks & R7 Measured, Not Declared:** Rules/thresholds pinned by gate owner before submission; metrics recomputed from raw artifact bytes, never trusted from submitter declarations.

## 5. 8-Glyph Exact Operator Calculus (v1.3 — `aletheia calculus`)

Reported audit across `227,540` Lean 4 files (`0` collisions, all Unicode `Sm`; not reproduced here), executable in exact $\mathbb{Q}/\mathbb{Z}$ via `python3 -m aletheia calculus [--list | --eval EXPR | --self-test] [--json]`:

| Glyph | ASCII | Operator | Meaning |
|---|---|---|---|
| `⧄` (`U+29C4`) | `\|/\|` | Schur Pushforward | $M_{AA} - M_{AB}M_{BB}^+M_{BA}$ (`SF-01`) |
| `⧅` (`U+29C5`) | `\|\\\|` | Dark-Mode Shadow | $(\ker M_{BB}, M_{AB}|_{\ker}, \dim_{\mathrm{dark}}, r_{\mathrm{cross}})$ |
| `⦷` (`U+29B7`) | `(||)` | Holonomy Unmasking | $(L^\chi \mathbin{⧄} I) - (L \mathbin{⧄} I)$ |
| `⟠` (`U+27E0`) | `<=>` | Observer Equalizer | Reynolds / Mellin regulator-net invariant (`SF-07`) |
| `⧇` (`U+29C7`) | `[o]` | Cohom. Obstruction | $\|\omega_{\mathrm{harm}}\|_w^2 / \|\omega\|_w^2 \in [0,1]\cap\mathbb{Q}$ (`SF-05`) |
| `⦺` (`U+29BA`) | `(+-0)` | Krein Inertia | Exact $(n_+, n_0, n_-)$ (and `⦺_+`, `⦺_0`, `⦺_-`) |
| `⩩` (`U+2A69`) | `=#=` | Exact Null-Equiv | $X - Y = 0$ identically (forbids floats; `CS-11`) |
| `⫩` (`U+2AE9`) | `_|T` | R5 Refusal Gate | $T(x) \land \forall m \in M(x), \neg T(m)$ (`SF-04`) |

## 6. External CLI Pricing & Delegation Matrix (`SOP-11`)

Derived from `$HOME/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md` (+ scout reports `CLI_PRICING_SCOUT_OPENCODE.md`, `CLI_PRICING_SCOUT_HERMES.md`, `SCOUT_PRICING_COMMANDCODE_OUT.md`) and enforced fail-closed in `scripts/ext_worker_run.py` (`rc=2` routing guard, `rc=3` H4 No-Claude-on-ML guard). **Standing principle:** Native CLIs run strictly on their native models; aggregators run only on their verified pricing sweet spots.

| CLI | Tier / Sweet Spot | Anchor (1st) | Secondary / Budget | Unique / Niche | HARD AVOID / BLOCKED |
|---|---|---|---|---|---|
| **`qwen`** (`0.29.0`) | Native QwenCloud | **`qwen4-max` ONLY on `qwen` CLI** (`<=500L` slices, `600..1200s`) | `deepseek-v4-pro-0813`, `glm-5.3` | 1M ctx flagship independent verifier | NEVER route `qwen4-max` on `opencode` or any non-`qwen` CLI; never `--workflow-mode off` or `320s`/`360s` |
| **`claude`** (`2.1.332`) | Native Anthropic (**NON-RL ONLY**) | **`claude-opus-5-5`** (`--effort high`/`xhigh`: UI/UX, design, scripting, procedural anim, systems/FV) | `claude-sonnet-5-5` / Haiku for speed (prefer Sonnet or `mistral-large-4-0` over retired `gpt-*-luna`) | `claude-fable-5-2` for extreme frontier math/science only | **H4 HARD BAN:** ZERO Claude (hosted, `claude -p`, or aggregator) on RL, post-training, ES/LoRA-ES, quantization, model-arch, or inference |
| **`vibe`** (`3.1.4`) | Native Mistral | **`mistral-large-4-0`** (prefer over retired `gpt-*-luna`) | `zai-glm-5-3`, `zai-glm-5-3-flash`, `deepseek-v4-1-flash-1017` | Fast RO audits (`--enabled-tools read_file`, 0 bash) | Avoid bash on RO audits (`VIBE_RC=3`) |
| **`muse`** (`1.4.25`) | Native Meta | **`muse-wonder-full-1.0`** / `muse-wonder-1.0` | `muse-ember-1.0`, `muse-spark-1.3` | Sandboxed RO code/build audits | NEVER Muse contributor tiers (train on data); prepend L1 single-agent constraint |
| **`grok`** (`1.0.92`) | Native xAI | **`grok-4.7`** (`--reasoning-effort high`) | `grok-4.7-build-fast` | Physical/thermal/silicon/`optifab`/PTX/C11/Rust | Avoid `opencode-go/grok-4.7` (1.5x cap, 169 req/5h, no ZDR) |
| **`opencode`** (`v2.4.2+`) | **Go ($10/mo)**: **1st GLM, 2nd off-peak DeepSeek** | **`opencode-go/glm-5.3`** (**20x** = $200 cap, flat, ZDR, no peak) & **`opencode-go/glm-5.3-flash`** (6x, multimodal) | **`opencode-go/deepseek-v4.1-flash`** (10x, 43.3k req/5h, 384K out, ZDR — **OFF-PEAK ONLY**) + free ZDR `opencode/{deepseek-v4.1-flash-free,hy4-flash-free}` | PAYG `opencode/*` sale (60% off) beats Extra Usage overflow | **BLOCKED on `opencode-go`:** `qwen4-max` (1.5x), `deepseek-v4-pro` (1.5x trap + 2x peak), `gpt-6-luna`/`gpt-5.6-luna` (retired, 1.5x, no ZDR), `kimi-k3*` (98/147 req/5h), `grok-4.7`, `gemini-4-argon`, `claude-haiku-5-5`, `step-5`, `hy4-preview`, `minimax-m3*`, `glm-5.2` (deprecated), `muse-spark-*-contributor` & `iceman-*` (train on data); **NO DeepSeek during 2x peak (Mon–Fri 01:00–04:00 & 06:00–10:00 UTC)** |
| **`commandcode`** (`1.93.6`) | **GOAT ($10→$100 = 10x)** | `deepseek-v4-pro`, `glm-5.3` | Boosted `deepseek-v4.1-flash` (off-peak), `qwen3.7-flash` ($0.03/$0.13) | Unique scarce-elsewhere: **`thinkingmachines/inkling-2-mini`** ($0.075/$0.30, 1M ctx), `mimo-v2.6`, `hy4`/`hy4-flash` | **BLOCKED:** `-ultrafast`/`-ultraspeed`/`-fast`/`flashx`/`max-prime`/`highspeed` (2–16x latency markup), peak DeepSeek (Mon–Fri 01–04/06–10 UTC), `qwen4-max`, `gpt-*-luna`, Max tiers for volume (1.5x vs 10x), free/stealth (`flint`/`glyph-cluster`) on private code |
| **`hermes`** (`v0.23.4`) | Nous Portal (`:free` + `:batch`) | `:free` (`tencent/hy4-flash:free` 1M ctx 50 RPM, `upstage/solar-mini4:free`, `stepfun/step-3.7-flash:free`) | Ultra-cheap (`solar-mini4.5` $0.01/$0.04, `deepseek-v4.1-flash-1017` $0.03/$0.12) & async **`:batch`** (~50% off: GLM-5.3 $0.28/$1.25, DS-Flash $0.05/$0.15, Kimi $0.37/$5.58) | Paid deep (`deepseek-v4-pro`, `glm-5.3`), Portal Tool Gateway & Hermes Cloud cron | Avoid Hermes-4 open weights as agent brain (poor tool loop), mid-chat `/model` switches (breaks 75–90% cache discount), `:US`/`latest` aliases when dated pins are cheaper, API keys on plans (bill credits only, never plan usage), `qwen4-max`, `gpt-*-luna` |

## 7. Two-Lane Deployment Matrix (`SOP-11b` — Push-First Team Collab vs Public Release)

| Lane | Scope (`isPrivate`) | Pre-Push Gate | Status Tag & Signpost | External Audit (`SOP-11`) |
|---|---|---|---|---|
| **Private Team Collab** | `isPrivate == true` (team collab repos) | Fast hygiene & integrity (`0` secrets, `0` host paths, `WEIGHTS=0`, `3x -I`, `leanchecker RC=0` if Lean, `0` quarantined code) | **`[PRE-AUDIT / TEAM-OPEN]`** + 5–8L issue signpost -> **`[BLINDED PASS]`** | **Concurrent / post-push** (NEVER hold locally waiting for R1->R2!) |
| **Public / HF / Upstream PR** | `isPrivate == false` (`SOP-13`, `SOP-14`, `SOP-23`) | Full blinded verification `PASS` + `SHA256SUMS` + zero-leak / zero-internal-ID / license gates | **`[BLINDED PASS]`** (or Law-4 Draft PR scope) | **Strict pre-publish** blocking gate before release/PR post |

## 8. Key Repository Paths

- Role prompts: [prompts/coordinator.md](../../../../../../prompts/coordinator.md), [prompts/portal-keeper.md](../../../../../../prompts/portal-keeper.md), [prompts/domain-probe.md](../../../../../../prompts/domain-probe.md), [prompts/synthesizer.md](../../../../../../prompts/synthesizer.md), [prompts/verifier-tomography.md](../../../../../../prompts/verifier-tomography.md), [prompts/peer-weaver.md](../../../../../../prompts/peer-weaver.md)
- Domain packs: [domains/README.md](../../../../../../domains/README.md)
- Platform adapters: [adapters/README.md](../../../../../../adapters/README.md)
- Worked 3-second demo: [examples/worked_resonance_cycle/README.md](../../../../../../examples/worked_resonance_cycle/README.md)
