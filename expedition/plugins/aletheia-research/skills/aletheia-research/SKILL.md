---
name: aletheia-research
description: >-
  The Aletheia Method (Portal-Driven Resonance & Adversarial Tomography): the default
  research methodology for scientific, mathematical, physical, biological, systems,
  and cross-repository discovery. Activate when running open-ended research, designing
  a discovery swarm, mining raw notes/repos/data as live portals, steelmanning rough
  prototypes into exact theorems, or running independent multi-basis adversarial
  verification.
---

# The Aletheia Method (Portal-Driven Resonance & Adversarial Tomography)

Run **The Aletheia Method** in a **multi-agent swarm** or **single-agent session** to prevent *premature dismissal from prototype bugs* and *hallucinated unity / repackaged known parts*.

## References & Canonical Specs

- [QUICK_REFERENCE.md](references/QUICK_REFERENCE.md) — Oracle matrix, Cave-Shadows (`CS-01..CS-35`), CLI matrix, & repo map
- [R4_AST_LEAN_HYGIENE.md](references/R4_AST_LEAN_HYGIENE.md) — Canonical `R1–R7` Pure-Q AST, Lean `4.36.0` lexer, strict JSON, C++/NVML, & CLI guards
- Full treatise: [THEORY.md](../../../../../THEORY.md)
- Spec (5 Laws, 9 Gates, R1–R5, Novelty): [spec/LAWS_AND_GATES.md](../../../../../spec/LAWS_AND_GATES.md)
- Prompts: [coordinator.md](../../../../../prompts/coordinator.md), [portal-keeper.md](../../../../../prompts/portal-keeper.md), [verifier-tomography.md](../../../../../prompts/verifier-tomography.md), [single-agent-loop.md](../../../../../prompts/single-agent-loop.md)
- Domain packs: [domains/README.md](../../../../../domains/README.md)

---

## 1. Multi-Agent Swarm Architecture

Spawn **4–5 non-colliding roles** (exclusive write dirs; raw sources/upstream repos strictly read-only):

1. **`portal-keeper` (Cartographer — CENTRAL & CONTINUOUS):** Never parks post-Round 1; mines raw sources into steelmanned `cartography/frontier_portals.md`, re-entering on probe anomalies, dimensionless coincidences, obstructions, or sharpness walls to route the sharpest next equation/experiment.
2. **`<domain>-probe` (2–3 Explorers):** Test steelmanned hypotheses on real upstream equations/code/data (0 synthetic proxies); loop surprises, exact cancellations, & obstructions to `@portal-keeper` immediately.
3. **`synthesizer` (Cross-Domain Operator Architect):** Tests exact algebraic/operator maps, dualities, or Schur complements across domains (Law 5 / Gate 5: 0 language smuggling).
4. **`verifier` (Adversarial Tomography Oracle):** Writes zero-shared-code verifiers in `verification/checks/check_NNN_*.py`, logs verdicts (`VERIFIED`/`PARTIAL/FRAGILE`/`FALSIFIED`) in `verification/AUDIT_LOG.md`, & gives minimal failing witnesses + exact hypothesis/gate repairs.
5. **`peer-weaver` (Ecosystem & Handoff):** Reads peer PR diffs & full-text prior art to avoid `N0` duplication, maps uncharted seams, indexes verified Draft PRs, & packages Wave 2+ manifests (`aletheia handoff`).

**Branch-Spawning Rule:** Spawn specialist branches ONLY after core foundation clears `VERIFIED` audit & an explicit obstruction/sharpness proof pinpoints the higher-order object needed.

---

## 2. Single-Agent Execution Loop (Strict Phase Separation)

Run four explicit phases rather than blending critique & invention:

1. **Portal Phase (Unconcealment + Beyond-Language Lens):** Strip disciplinary nouns & arbitrary base-10/coordinate numerology (*Stage A*), compress silhouettes into coordinate-/unit-/radix-free invariants or zero-residual null-equivalences (*Stage B*), & write 3–5 steelmanned hypotheses in `cartography/frontier_portals.md` before dismissing any lead.
2. **Probe Phase (Realization):** Implement one hypothesis deterministically against real equations/data; log anomalies immediately.
3. **Tomography Phase (Clean-Room Audit):** Run zero-shared-code verification enforcing exact/null oracles, coordinate/basis/unit invariance, R1–R5 gates, & full-text prior-art checks; log verdict in `verification/AUDIT_LOG.md`.
4. **Resonance Phase (Portal Re-Entry):** Feed every anomaly, counterexample, or sharpness wall back into Portal Phase before moving on.

---

## 3. Executable CLI Workflow (`v2.0.0`)

```bash
# Canonical CLI 2.1.0: `aletheia` ($HOME/.local/bin/aletheia) or `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia ...` (never `-I` or `.local/libexec/aletheia`; `$HOME/.local/bin/leanchecker` on PATH)
# `audit-check` accepts ONE positional path (never pass multiple files or `.` at `expedition/` root — loop per target; `--safety-max-file-bytes 33554432` requires `--safety-scan`; verify upstream `tokenizer.json` via SHA-256 + leak scan; avoid unguarded `Makefile` variable recursive deletes `CYA-GAP-03` — use `${VAR:?}` or fixed literal path).
python3 -m aletheia init my-expedition --domain physics
python3 -m aletheia audit-check my-expedition --lean-audit --strict-ancestors --safety-scan --json  # strict JSON/JSONL, R4 -O skip check, from-random AST, CYA-GAP-01..06
python3 -m aletheia gate-v2 --self-test --json    # pure-Q R6/R7, Two-Direction R3, NOT_SHOWN, Gate-8 col(Phi) latch, Law 2b, Own-Terms-First
python3 -m aletheia safety-scan my-expedition --json  # deterministic CYA-GAP-01..06 safety scanner
python3 -m aletheia mutate path/to/verifier.py --work-root . --add-cwd --max-mutants 0 --test-cmd "python3 path/to/test.py"  # local + imported wrappers, --guards, shapes, self-check, NOT_SHOWN on truncation
python3 -m aletheia diagnose my-expedition        # checks CS-01..CS-12 (incl. root frontier_portals.md & --portals-path)
python3 -m aletheia ratchet --demo              # 5-gate anti-Goodhart, noise-immune, CS-08-capped ratchet
python3 -m aletheia mde --demo                  # Plane-1 zone-canon-v0 manifest, causal DAG & SYM-2P/2.0-rcp
python3 -m aletheia calculus --list --json      # 8-glyph exact operator calculus (⧄ ⧅ ⦷ ⟠ ⧇ ⦺ ⩩ ⫩; --eval EXPR, --self-test)
python3 -m aletheia handoff manifests/wave2.json --init-template
python3 -I -B tools/forward_unlock_explorer.py --live-wave22 --json  # SOP-22 recursive depth-1/2 U-1..U-5 unlock frontier (pure-Q Smith EV/cost)
```

Keep scientific rigor (Laws 1–5) crisp and free of meta-theater: 0 bare `assert`s on validation paths, LF-only endings, real passing tests (`3x -I` parity `-I -B`, `-I -O -B`, `-I -B -W error` where applicable), real `lake build` + `leanchecker --fresh RC=0` for Lean, and honest Law-4 scope reporting (optional deep hardening checklist for security-critical parsers/verifiers in `references/R4_AST_LEAN_HYGIENE.md` — never a multi-round push blocker on our own org PRs).

---

## 4. Post-Compaction SOP Re-Anchor, Living Docs & Immediate Corpus Archival

Execute on **Turn 1 after every `/compact`/restart**:

1. **Reload Methodology Ground Truth:** Reload `SKILL.md` & [references/QUICK_REFERENCE.md](references/QUICK_REFERENCE.md) (5 Laws, `R1–R7`, `CS-01..CS-35`, `OWN_TERMS_FIRST`, Law 2b) + local runbooks/ledgers via `<=40L`/`<3.6 KiB` (`<=20L` wide reports/briefs) slices or `thin-worker` offload (`SOP-20`/`CS-29`), & print 2–4L re-anchor receipt (`sha256sum|cut -c1-160`) pre-`swarm_wait`. Never assume compaction kept constraints.
2. **Audit Compaction Drift (`CS-01`, `CS-13`/`CS-14`):** Run `python3 -m aletheia diagnose <expedition-dir> --portals-path <expedition-dir>/cartography/frontier_portals.md`; refresh stale `frontier_portals.md`, `AUDIT_LOG.md`, & ledger before new work.
3. **Document on Disk (Zero Memory-Only State):** Persist new leads, frozen tracks, obstructions, prior-art fixes (`CS-13`), or shipped PRs immediately to `frontier_portals.md`, `AUDIT_LOG.md`, & ledger, verifying `aletheia audit-check <doc> --strict-ancestors --safety-scan` (`0` leaks/`CYA-GAP`).
4. **Immediate `aletheia-corpus` Sync:** On **suspected** finding/anomaly/obstruction/theorem (& closed waves), compile into `Foundation-0/aletheia-corpus` (excl. private repos/conflicts, `git merge-tree --write-tree RC=0`), verifying `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` (`0` secrets, `<95 MiB`/file), & 3-mode `-I` parity on `tools/compile_aletheia_corpus.py --verify-only`.
5. **Erlang/OTP Supervision Tree & Host Resource Admission Control (`SOP-20` / `K-06`):** On `31 GiB` RAM / `8 GiB` VRAM, enforce **`poolboy`-style bounded concurrency pools**: (1) **Heavy Model / GPU Pool:** max `1` slot (`host_resource_guard.py --exec --min-mem-gib 12 [--require-gpu-idle]`, `heavy_model_loader.lock`, `PSI<25%`, `nvidia-smi<300 MiB`); (2) **Lean Build / `leanchecker` Pool:** max `2` concurrent slots (serialize/gate heavy `lake build` / `leanchecker --fresh` via lock/admission so 6+ `leanchecker` procs never thrash RAM/swap); (3) **External CLI Harness Pool:** max `3` concurrent external CLI peers; (4) **Active Swarm Worker Cap:** target `<= 5–6` concurrent active workers, queuing new tasks in `EXPERIMENTATION_QUEUE.md` under backpressure whenever `MemAvailable < 8 GiB` or `load > 12`, draining & retiring `[done]` workers before admitting new ones. Apply **Erlang/OTP supervision semantics** (`one_for_one` isolated failure recovery / `let it crash` + clean teardown, `0` zombies, bounded `max_restarts` intensity budget, explicit timeouts, immediate `swarm kill` on `[done]`). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/`numpy`/`scipy`/`huggingface_hub`, `$HOME/.local/bin/aletheia` (no `-I`), `$HOME/.local/bin/leanchecker`, `profiles/probe.md` `1-Pass GPU` budget (`memory_allocated()==0`, `nvidia-smi<50 MiB`, halt on `GPU_NEEDS_RESET`/`Xid 119`), `$HOME/.cache/aletheia-snaps/<track>_audit/` (del post-verdict), & workers `<350K` (`wc -l`/`rg -n`/`<=120L` slices).
6. **Branch/PR Excavation & Portfolio Expansion (`SOP-9`, `SOP-10`):** Enumerate non-`main` branches & open PRs vs `main`, & scan owner's public repos (`isPrivate==false`) for adjacent codebases/datasets.
7. **Active External-CLI Peer Collaboration, Cost-Quality Routing & Multi-Arch Council (`SOP-11`, 8 CLIs / 13+ Families):**
   - **HARD NO-CLAUDE-ON-RL/INFERENCE/WSP (`H4` — PERMANENT):** **0 Claude** (hosted/`claude -p`/aggregators) on RL, post-training, ES/LoRA-ES, quantization, model-architecture, inference, or weight-space programming — route strictly to Gemini + non-Claude (`devin`, `qwen`, `commandcode`, `vibe`, `hermes`, `opencode`, `muse`).
   - **Active Peer Collaboration (NOT Audit-Only!):** Use all 8 external CLIs / 13+ families as **first-class active peers** across research, co-design, Lean proving, code/kernel implementation, debugging, synthesis, & cross-family review! Pick via `scripts/select_pareto_model.py` & launch via `scripts/ext_worker_run.py` (`rc=2` routing / `rc=3` `H4`; omit `--read-only` for RW peer work, add `--read-only` for isolated reviews w/ 0 model/vendor/CLI names in prompts; max `3` concurrent peers per `K-06`; full matrix, invocation patterns, & prior pricing links in `references/QUICK_REFERENCE.md` §6, `docs/EXTERNAL_HARNESS_DELEGATION_MANUAL.md`, `scratch/CLI_PRICING_MASTER_MATRIX.md`, `cartography/COMPUTE_CREDITS.md`, `profiles/{engineer,council-router}.md`):
     - **Swarm:** `gemini-4-neon-xhigh` default; `gemini-4-carbon-high` breakthroughs; `gemini-4-hydrogen-xhigh` routine (`@council-router`, `@peer-weaver`, `@corpus-compiler`, `@session-cartographer`, `@kaizen-vN`); ~5–10% non-RL offload **Muse**/**Claude** (0 `3.8-flash`/`argon` or `claude-*` on `[quota]<=15%`; `100%` masks `429` `146h` lockouts).
     - **Devin (`3000.16`):** **`fusion`** (`gpt-6-2-astra` + `swe-2-1`: top tier for weight-space prog, HBRI, ML/kernel engineering; burn pre-reset) + **free unlimited `swe-2-1-*` / `swe-2-flash-*`**; RW `--permission-mode dangerous`, RO `--config` (0 Claude/`luna`, `rc=2`).
     - **Qwen (`0.29.0`):** **`qwen4-max` ONLY via `qwen` CLI** (frontier math/reasoning/proving; 0 `opencode`/other CLIs; `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..1200s`), `deepseek-v4-pro-0813`, `glm-5.3`.
     - **CommandCode (`1.93.6`):** GOAT 10x (`deepseek-v4-pro`, off-peak `deepseek-v4.1-flash`, `glm-5.3`), **`thinkingmachines/inkling-2-mini`**, `mimo-v2.6`, `hy4`, `qwen3.7-flash`; **BAN** `-ultrafast`/`-ultraspeed`/`-fast`/`flashx`/`max-prime`/`highspeed`, peak DS, `qwen4-max`, `gpt-*-luna`, non-ZDR free on private code.
     - **Vibe (`3.1.4`, 2x Pro + `$100` API):** Native **`mistral-large-4-0`** (0 `luna`), `zai-glm-5-3`/`flash`, `deepseek-v4-1-flash-1017`; RO `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` (0 bash).
     - **Hermes (`v0.23.4`, Nous Portal):** `:free` (`tencent/hy4-flash:free`, `solar-mini4:free`, `step-3.7-flash:free`), `solar-mini4.5`, `deepseek-v4.1-flash-1017`, `:batch` (~50% off GLM-5.3/DS-Flash/Kimi), paid `deepseek-v4-pro`/`glm-5.3` (0 Hermes-4 brain/mid-chat `/model`/API-key plan billing).
     - **OpenCode (`v2.4.2+`):** Free ZDR `opencode/{deepseek-v4.1-flash-free,hy4-flash-free}` + `opencode-go` (`glm-5.3` 20x ZDR flat / `glm-5.3-flash` 6x / off-peak `deepseek-v4.1-flash` 10x when quota active; 2x peak M-F 01-04/06-10 UTC); **BAN Go:** `qwen4-max`/`deepseek-v4-pro`/`gpt-*-luna`/`kimi`/`grok`/`argon`/`glm-5.2`/contributors.
     - **Muse (`1.4.25`):** `muse-wonder-full-1.0`/`wonder-1.0`/`ember-1.0`/`spark-1.3` (non-RL offload; 0 contributor tiers); RO `--reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --approval-mode never --json` + L1 single-agent rule.
     - **Claude (`2.1.332` — STRICT `H4` NON-RL ONLY):** **`claude-opus-5-5`** (`--effort high`/`xhigh`: UI/UX, design, systems/FV, prose), `fable-5-2`, `sonnet-5-5`/Haiku (0 `gpt-*-luna`); RO `-p --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`.
8. **Automatic PI Insight Capture (`SOP-12`/`CS-33` — Zero-Drop):** On new PI insights, **NEVER emit confirmation-gating stall phrases** (*"Want me to queue..."*, *"Should I dispatch..."*, etc.; enforced by `aletheia sop12-check` & `aletheia-sop12-guard`, proved in Pure-`Init` Lean `studies/aletheia_sop12_formal/Sop12ZeroDrop.lean`, `[]` axioms; reserve sign-off for destructive/3rd-party-PR/public-HF/paid-spend): in 1 turn steelman to a falsifiable exact-operator experiment, append `cartography/EXPERIMENTATION_QUEUE.md`, log a SHA-256 Preregistration Amendment in `verification/AUDIT_LOG.md`, & auto-dispatch.
9. **Public HF Publishing (`SOP-13`, `aletheia-hf-publish` + `apros`):** Stage under `$HOME/hf-releases/` (`WEIGHTS=0` in `expedition/`) & publish to **`ahrazzle/...`** via `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md`, `RESEARCH_MODEL_CARD_TEMPLATE.md`, & `scripts/publish_hf_artifact.sh` + **`apros`** (`SOP-24`) prose pass, upstream licenses, atomic `SHA256SUMS` + receipt resync, **0 internal IDs**, NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + disclaimer), & `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
10. **Build-in-Public PR-First Org Capture (`SOP-14`):** Push branches & open PRs freely across our branch-protected public org repos (`siliconcordat`, `aska-physical`, `Foundation-0`, `Moissanite-Labs`, `Proven-Commons`, `ahrazzle`) per `SOP-11b`: real technical/scientific quality (tests, `lake build` + `leanchecker --fresh RC=0`, Law-4 docs, `apros`) + lean guardrails (`0` secrets/`chabi/*`, `0` host paths, `0` Meta `HOLD_PRIVATE_TOS` raw outputs, `WEIGHTS=0`, `0` quarantined code) — zero meta-sanitizer theater! Check `code-scanning/default-setup` pre-`codeql.yml`.
11. **Per-Repo Open Breakthrough Tracker (`SOP-15`):** Maintain an open Breakthrough Tracker issue per active repo; post real discoveries, obstructions, & convergences freely (`SOP-11b`: `0` secrets/Meta-raw/host-paths, Law-4 tags `[HYPOTHESIS]`/`[EXACT_PROVEN]`/`[SILICON_VERIFIED]`, natural `apros` prose).
12. **Historical-Corpus Interposition (`SOP-16`):** Cross incoming portals against `Foundation-0/bayt-al-hikma`, `$HOME/hf-datasets/islamic-scientific-heritage-text/`, `Tracks S89–S90`, `Portal x/π`, `Foundation-0/fractals`, `Foundation-0/incentre-lattices`, & `Foundation-0/aletheia-corpus` via Law-5 operators/obstructions; archive verified historical certs to `bayt-al-hikma`.
13. **Zero-Waste Context & Worker Lifecycle (`SOP-17`):** Kill `[done]`/`>150K` idle workers; rotate high-churn roles between waves. Finish local prep once & park on `swarm_wait` (0 `ls`/`read_board` polls), keep large outputs on disk (`<=8L`/`<=1,500 B` posts w/ path+SHA-256+verdict), require workers to call `post_message` (`[done]`)+`swarm_wait` in the same final turn (after `update_steps`; 0 `tool_calls=[]`), & `/compact` pre-idle.
14. **Recursive Nested-Link Excavation (`SOP-18`/`CS-27`):** Follow outbound links (`depth 1->2->...`, cycle-safe, public-only, 0 CAPTCHA bypass) until exhausted (save DAG on disk), & scan BOTH public HF (`models`/`datasets`/`spaces`/`collections`) & GitHub (`repos`/branches/PRs).
15. **Turn-0 Domain-Stripped Interposition (`SOP-19`/`CS-28`):** Strip labels (`Stage A`), query RAG/index across ALL 7 pillars (Opt/Quant, Arch/Silicon, Math, Bio/Connectome, Physical, Verification, Heritage `SOP-16`), & log exact-operator transfer/obstruction per hit.
16. **Thin-Coordinator, Host Guard & Offload (`SOP-20`/`CS-29`):** NEVER inline verbose reads, multi-file edits, status sweeps, post-compaction `-c` scripts, `Traceback` loops, or `>40L`/`>4096 B` payloads in `@coordinator` (offload `QUICK_REFERENCE.md`/`aletheia diagnose`/`>40L` to `thin-worker`). Bound cmds (`pgrep -fa|cut -c1-160|head -n 4`, `head -n <=32`+`jq -c`, `|cut -c1-160|tail -n <=8`, `<=20L` reads on `>=3.6 KiB`, `jq 'select(.value.killed!=true)'` `members.json`, 0 bare `grep -rn`, 0 root `audit-check .`, `manage_task kill` stale), enforce item 5 Erlang/OTP concurrency pools, keep `AGENTS.md` & `SKILL.md` `<24,000 B`, & use `$HOME`/relative paths (`0` `unix_home_path`).
17. **Rolling-Window Kaizen (`SOP-21`/`CS-30`):** Scan `[watermark+1..head]` via `scripts/kaizen_session_scanner.py` (`kaizen-vN`) across `K-01..K-06` (`CS-29` inline/`AGENTS.md`, `CS-26` `>150K`/unretired `[done]`, recurring boilerplate/`unix_home_path`, slow mutate/`cli_timeout_retry`/multi-delta/GPU/teardown churn, `CS-27`/`CS-28`, stalls/`429`/`systemd-oomd`/orphans). Back up (`--backup-files`), auto-apply fixes, verify `3x -I`+`audit-check --safety-scan`+`agy plugin validate --strict` (auto-`--rollback` on fail), advance `--watermark-file`, log 4-part card in `KAIZEN_CHANGELOG.md`, & retire (`SOP-17`).
18. **Forward-Unlock Horizon, Thread-Pulling & Braiding (`SOP-22`/`22b`, `CS-31`):** Auto-trigger depth-1/2 `U-1..U-5` (`tools/forward_unlock_explorer.py` over `S178` `OPERATOR_CARD_V1` + `SOP-16`) on `PROMOTE_TO_STAGE2`/`VERIFIED`: **`U-1`** compositional multiply, **`U-2`** param-free invariant, **`U-3`** $N^*$ crossover break, **`U-4`** dual `LOCK x KEY`, **`U-5`** depth-2 w/ Stage-1 kill gates, pure-$\mathbb{Q}$ Smith `EV/cost` (`S177`), & Law-5 anti-smuggling (`cartography/UNLOCK_FRONTIER.md`/`UNLOCK_TREE.json`). **`SOP-22b`:** (a) **Pull to Terminal End** (exact formal theorem + verified HW/prod deploy, OR tight minimal impossibility/obstruction cert, `Laws 3 & 4`); (b) **Braiding** (`A×B`, `A×B×C`, **all-together** across pillars; `Law 5` `Stage A->B`, 0 smuggling) for emergent higher-order invariants, failure-mode cancellations, & value multipliers under falsifiable kill gates, matched nulls, & **destructive-interference checks** (kill clashes).
19. **Zero-Drop Codebase Contribution (`SOP-23`/`CS-32`):** Across **ANY codebase** — our branch-protected public org repos (`siliconcordat`, `aska-physical`, `Foundation-0`, `Moissanite-Labs`, `Proven-Commons`, `ahrazzle`) OR 3rd-party public repos — NEVER leave bugs, vacuity catches, guard fixes, hygiene leaks, or verified proof/perf gains stranded. Log immediately in `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (`QUICK_REFERENCE.md` §9): on **our org repos**, push branches & open PRs freely under `SOP-11b` lean guardrails + `apros`; on **3rd-party public repos**, enforce license/quarantine (`0` copied code from `license:null`/NC), blinded `SOP-11` `PASS`, `apros`, `0` internal IDs/host paths/secrets, & PI sign-off pre-submit.
20. **Transform-Before-Close (`Law 2b`/`CS-34` — Formally Verified):** NEVER close a promising/near-miss/partial-regime hypothesis as `FALSIFIED` without documenting `>=1` **Transformational Rescue Attempt** (`CoordinateOrGaugeSplit`, `HigherOrderDerivative` `vel->accel->jerk`, `ScaleOrKrylovThreshold`, `MultiPartCoupling`, `DualOrPreconditioner`) OR an **Explicit Mathematical Obstruction** (Lean `4.36.0` `studies/aletheia_law2b_formal/Law2bTransformRescue.lean`, `11/11` thms, `[]` axioms; `aletheia law2b-check` & `aletheia diagnose --check-law2b`). If rescue fails matched controls, close `FALSIFIED`; on `1`-DOF isolated ablations of multi-part systems w/o hard obstruction, flag **`SimplifiedModelScope`**.
21. **Mandatory External Writing Gate (`SOP-24`/`CS-35`, `apros`):** Load & apply **`apros`** (`$HOME/.gemini/config/skills/apros/SKILL.md`, alias `raz-prose`, + `references/source-examples.md`) on **ALL external writing** (GitHub `README.md`/PRs/issues/comments, HF cards `SOP-13`, posts, emails, research prose): match register, preserve Raz's movement of thought/causal density/uncertainty/British spelling, cut stock intros & generic filler, & pass the 5-point check (Meaning, Voice, Density, Fidelity, Privacy).

### Build-in-Public PR-First Ethos & Two-Lane Governance (`SOP-11b`)

- **Lane 1 — Our Public Branch-Protected Org Repos (`siliconcordat`, `aska-physical`, `Foundation-0`, `Moissanite-Labs`, `Proven-Commons`, `ahrazzle`):** All org repos are **public ("build in public") AND enforce branch protections requiring PRs + peer review before merge**. Push branches & open PRs freely as we work — focus cycles on **real technical/scientific quality** (real proofs, kernels, math/ML experiments, passing tests, `lake build` + `leanchecker --fresh RC=0` for Lean, honest Law-4 reporting, `apros` prose) + **lean non-negotiables** (`0` secrets/`chabi/*`/tokens, `0` host paths, `0` Meta `HOLD_PRIVATE_TOS` raw API outputs, `WEIGHTS=0` in git, `0` quarantined code). **Slash multi-round verification/sanitization meta-theater** (scientific rigor Laws 1–5 != meta-harness theater); peer review happens cleanly on the PR before merge!
- **Lane 2 — Real Paid Cloud/API Spend, Public HF Releases (`SOP-13`), & 3rd-Party External PRs (`SOP-23`):** Keep strict pre-spend / multi-arch blinded `PASS` gates for real paid cloud/API spend (Modal H200, Brev, expiring Meta credits), HF releases (`SHA256SUMS`, NVML energy, upstream licenses, `0` internal IDs, `apros`), & 3rd-party external PRs (PI sign-off + blinded `PASS` + `apros` + license/quarantine + `0` internal IDs).
