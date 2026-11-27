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

## 6. Key Repository Paths

- Role prompts: [prompts/coordinator.md](../../../../../../prompts/coordinator.md), [prompts/portal-keeper.md](../../../../../../prompts/portal-keeper.md), [prompts/domain-probe.md](../../../../../../prompts/domain-probe.md), [prompts/synthesizer.md](../../../../../../prompts/synthesizer.md), [prompts/verifier-tomography.md](../../../../../../prompts/verifier-tomography.md), [prompts/peer-weaver.md](../../../../../../prompts/peer-weaver.md)
- Domain packs: [domains/README.md](../../../../../../domains/README.md)
- Platform adapters: [adapters/README.md](../../../../../../adapters/README.md)
- Worked 3-second demo: [examples/worked_resonance_cycle/README.md](../../../../../../examples/worked_resonance_cycle/README.md)
