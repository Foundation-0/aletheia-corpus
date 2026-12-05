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

- [QUICK_REFERENCE.md](references/QUICK_REFERENCE.md) — Compact oracle matrix, 12 Cave-Shadow red flags (`CS-01..CS-12`), CLI cheatsheet, and repo map
- Full treatise: [THEORY.md](../../../../../THEORY.md)
- Formal specification (5 Laws, 9 Gates, R1–R5, Novelty Bar): [spec/LAWS_AND_GATES.md](../../../../../spec/LAWS_AND_GATES.md)
- Modular prompt templates: [prompts/coordinator.md](../../../../../prompts/coordinator.md), [prompts/portal-keeper.md](../../../../../prompts/portal-keeper.md), [prompts/verifier-tomography.md](../../../../../prompts/verifier-tomography.md), [prompts/single-agent-loop.md](../../../../../prompts/single-agent-loop.md)
- Domain adaptation packs: [domains/README.md](../../../../../domains/README.md)

---

## 1. Multi-Agent Swarm Architecture

Spawn **4–5 distinct, non-colliding roles** (each with an exclusive write directory; raw sources and upstream repos strictly read-only):

1. **`portal-keeper` (Cartographer — CENTRAL & CONTINUOUS):**
   - Never parks post-Round 1; mines raw sources into entry points & steelmanned `cartography/frontier_portals.md`.
   - Re-enters raw sources whenever probes report anomalies, dimensionless coincidences, obstructions, or sharpness walls, routing the sharpest next equation/experiment to peers.
2. **`<domain>-probe` (2–3 Domain Explorers):**
   - Test steelmanned hypotheses against real upstream equations/code/data (0 synthetic proxy substitution); loop surprises, exact cancellations, & obstructions to `@portal-keeper` immediately.
3. **`synthesizer` (Cross-Domain Operator Architect):**
   - Tests whether cross-domain structures share exact algebraic/operator maps, dualities, or Schur complements (Law 5 / Gate 5: 0 language smuggling).
4. **`verifier` (Adversarial Tomography Oracle):**
   - Writes zero-shared-code verifiers in `verification/checks/check_NNN_*.py`, logs verdicts (`VERIFIED`/`PARTIAL/FRAGILE`/`FALSIFIED`) in `verification/AUDIT_LOG.md`, & supplies minimal failing witnesses + exact hypothesis/gate repairs.
5. **`peer-weaver` (Ecosystem & Compute Handoff):**
   - Reads peer PR diffs & full-text prior art to avoid `N0` duplication, maps uncharted seams, indexes verified Draft PRs, & packages Wave 2+ manifests (`aletheia handoff`).

**Branch-Spawning Rule:** Spawn specialist branches ONLY after (a) core foundation clears `VERIFIED` audit, & (b) an explicit obstruction/sharpness proof pinpoints the higher-order object needed.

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
# Canonical CLI 2.1.0 when not on PATH: PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia ... (never -I, which strips PYTHONPATH)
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

Verification scripts must use 0 bare `assert`s on validation paths, LF-only endings, device-side IRIS digests (`iris_mismatch_count_u32` writer, excl. `sec_cnt`, loop replay), pre-output DED rollback, all-tile SECDED heal, equal-len disjoint splits (`len_a==len_b`) & `cal`-only selection, `AST_DUP_DEF` top-level checks, `O_NOFOLLOW`+`fstat` config/receipt loads, unconditional `PREREG` `--check` gate re-derivation (`*_REPORT.md` diff+`immutable_anchors`+0 `if key in d:` skips), subarm resets (`reset_hyst2()`/KV cache), synced legacy-tier prose, & identical outputs across `python3 -I -B`, `python3 -I -O -B`, & `python3 -I -B -W error`.

---

## 4. Post-Compaction SOP Re-Anchor, Living Docs & Immediate Corpus Archival

Execute this exact checklist **on the first turn after every `/compact` or session restart**:

1. **Reload Methodology Ground Truth:** Reload `SKILL.md` & [references/QUICK_REFERENCE.md](references/QUICK_REFERENCE.md) (5 Laws, `R1–R7`, `CS-01..CS-34`, `OWN_TERMS_FIRST`, Law 2b) + local runbooks/ledgers via `<=40L`/`<3.6 KiB` (`<=20L` wide reports/briefs) slices or `thin-worker` offload (`SOP-20`/`CS-29`), & print 2–4L re-anchor receipt (`sha256sum|cut -c1-160`) pre-`swarm_wait`. Never assume compaction kept constraints.
2. **Audit Compaction Drift (`CS-01`, `CS-13`/`CS-14`):** Run `python3 -m aletheia diagnose <expedition-dir> --portals-path <expedition-dir>/cartography/frontier_portals.md`; refresh stale `frontier_portals.md`, `AUDIT_LOG.md`, & ledger before new work.
3. **Document on Disk (Zero Memory-Only State):** Persist new leads, frozen tracks, obstructions, prior-art fixes (`CS-13`), or shipped PRs immediately to `frontier_portals.md`, `AUDIT_LOG.md`, & ledger, verifying `aletheia audit-check <doc> --strict-ancestors --safety-scan` (`0` leaks/`CYA-GAP`).
4. **Immediate `aletheia-corpus` Sync:** On **suspected** finding/anomaly/obstruction/theorem (& closed waves), compile into `Foundation-0/aletheia-corpus` (excl. private repos/conflicts, `git merge-tree --write-tree RC=0`), verifying `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` (`0` secrets, `<95 MiB`/file), & 3-mode `-I` parity on `tools/compile_aletheia_corpus.py --verify-only`.
5. **Operational & Host Guardrails:** Enforce **CPU-RAM + GPU Single-Loader Serialization** (`time env ... python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 [--require-gpu-idle] [--timeout-seconds <N>] -- <cmd>`, `time` BEFORE `host_resource_guard.py --exec --`; `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/GPU & `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia` w/o `-I` for `aletheia 2.1.0`; `exec env` avoids `bash -c` ancestor collision; guard sets `ALETHEIA_RESOURCE_GUARD_ACTIVE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, holds `$HOME/.cache/aletheia-locks/heavy_model_loader.lock`, `MemAvailable>=12 GiB`, PSI `<25%`, `0` concurrent multi-GB loads, `nvidia-smi<300 MiB`), enforce `profiles/probe.md` **1-Pass GPU Budget & Pre-Teardown Flush** (pre-flight `ids[0]==bos` + AST undefined-name/`AST_DUP_DEF` + verdict/report mock + single-pass `--torch-selftest` reader/attr/`sys.modules`/prod-dtype/`*_bench` smoke/1-chunk base-NLL/frame `memory_allocated(0)==0` teardown + 1-step micro-check + `<30s` `*_bench` clearing pre-`--run-live-gpu`, `<=2` runs; `--timeout-seconds 60` + `NotificationTimeoutSeconds` on compiled CUDA microbenches, CUDA Graphs; flush per-arm metrics & write `STAGE1_VERDICT.json` **BEFORE** helper-scoped `del ..., mod; torch.cuda.memory_allocated()==0` teardown w/o lingering `for blk/sub` vars — never `nvidia-smi` inside CUDA Python; post-exit `nvidia-smi<50 MiB`; 0 `/usr/bin/time`; `run_*_inference.py --verify` validates receipt `status`/`gates` + required `.slhs`/`.slgb` pre-load, shared `"schema"` IDs, `fmix32`/`CRC-32` names, unconditional `if key in anc:`-free `--check`, source-derived flag symmetry across `track/`/repo/`staging/`), contain audit snaps in `$HOME/.cache/aletheia-snaps/<track>_audit/` (`chmod -R u+w` `r{N-1}`, del post-verdict), & verify `isPrivate`/`state`/`isDraft`/`headRefOid` pre-GitHub write. Keep workers `<350K` (`wc -l`/`rg -n`/`diff -u`/`tail -n <=60`/`jq -c`, `<=80-150L` slices, 0 unrequested `SKILL.md`/mirror dumps).
6. **Branch/PR Excavation & Portfolio Expansion (`SOP-9`, `SOP-10`):** Enumerate non-`main` branches & open PRs vs `main`, & scan owner's public repos (`isPrivate==false`) for adjacent codebases/datasets.
7. **Mandatory External-CLI Verification & Multi-CLI Council via `@council-router` (`SOP-11`):**
   - **HARD NO-CLAUDE-ON-RL-OR-INFERENCE (`H4`):** **0 Claude** (hosted/`claude -p`/aggregators) on RL, post-training, ES/LoRA-ES, quantization, model-architecture, or inference-stack work/audits — route strictly to Gemini + non-Claude (`qwen`, `opencode-go`, `vibe`, `muse`, `commandcode`, `hermes`, `grok`).
   - **ALL independent verification MUST run via external CLIs** (`@council-router`; **0 model/vendor/tier/CLI names in prompts**; **native CLIs -> native models**; fail-closed `rc=2` in `scripts/ext_worker_run.py`, full matrix `references/QUICK_REFERENCE.md` §6, full flags `profiles/council-router.md`; keep `@council-router < 300K` via `wc -l`/`rg -n` + `<=120L` slices):
     - **Antigravity Swarm:** `gemini-4-neon-xhigh` default; `gemini-4-carbon-high` breakthroughs; `gemini-4-hydrogen-xhigh` routine (`@council-router`, `@monitor`, `@peer-weaver`, `@corpus-compiler`, `@session-cartographer`); ~5–10% non-RL offload **Muse**/**Claude** (never `3.8-flash`/`argon` or hosted `claude-*` on `[quota]<=15%` — `100%` masks `429` `146h` lockouts).
     - **Claude (`2.1.332`):** Non-RL ONLY: **`claude-opus-5-5`** (`--effort high`/`xhigh`: UI/UX, design, scripting, anim, systems/FV); `sonnet-5-5`/Haiku speed (prefer Sonnet/`mistral-large-4-0` over retired `gpt-*-luna`); `fable-5-2` extreme frontier; RO `-p --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`.
     - **Muse (`1.4.25`):** Native `muse-wonder-full-1.0`/`wonder-1.0`/`ember-1.0`/`spark-1.3` (0 contributor tiers); L1 `"Work strictly as a SINGLE agent. NEVER invoke workflow/subagent tools"` + RO `muse exec --reasoning-effort low --max-model-steps 24 --disable-write --disable-shell --disable-web-tools --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json`.
     - **Qwen (`0.29.0`):** **`qwen4-max` ONLY via `qwen` CLI (never `opencode`/other CLIs)** (`xhigh`, `1M` ctx, `--max-session-turns 36..48 --max-wall-time 600..1200s`, `<=500L` parallel slices), `deepseek-v4-pro-0813`, `glm-5.3`.
     - **Grok (`1.0.92`):** Native `grok-4.7` (`--reasoning-effort high` — physical/silicon/`optifab`/PTX/C11/Rust) & `grok-4.7-build-fast`.
     - **OpenCode (`v2.4.2+`):** **`opencode-go` ($10) strictly 1st GLM (`glm-5.3` 20x ZDR flat, `glm-5.3-flash` 6x), 2nd off-peak `deepseek-v4.1-flash` (10x, 43.3k req/5h, 384K out; 2x peak M-F 01-04/06-10 UTC)** + free ZDR `opencode/{deepseek-v4.1-flash-free,hy4-flash-free}`; **BAN Go:** `qwen4-max`, `deepseek-v4-pro`, `gpt-*-luna`, `kimi`, `grok`, `argon`, `glm-5.2`, contributors.
     - **CommandCode (`1.93.6`):** GOAT 10x (`deepseek-v4-pro`, off-peak `deepseek-v4.1-flash`, `glm-5.3`), unique **`thinkingmachines/inkling-2-mini`** (`$0.075/$0.30`), `mimo-v2.6`, `hy4`, `qwen3.7-flash`; **BAN** `-ultrafast`/`-ultraspeed`/`-fast`/`flashx`/`max-prime`/`highspeed`, peak DS, `qwen4-max`, `gpt-*-luna`, non-ZDR free on private code.
     - **Hermes (`v0.23.4`, Nous Portal):** `:free` (`tencent/hy4-flash:free`, `solar-mini4:free`, `step-3.7-flash:free`), cheap (`solar-mini4.5`, `deepseek-v4.1-flash-1017`), `:batch` (~50% off: GLM-5.3/DS-Flash/Kimi), paid `deepseek-v4-pro`/`glm-5.3` + Tool Gateway/cron (0 Hermes-4 brain/mid-chat `/model`/API-key plan billing).
     - **Vibe (`3.1.4`):** Native **`mistral-large-4-0`** (prefer over `gpt-*-luna`), `zai-glm-5-3`, `zai-glm-5-3-flash`, `deepseek-v4-1-flash-1017`; RO `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` + parallel `read_file`-only (0 bash; `PYTHONDONTWRITEBYTECODE=1`).
8. **Automatic PI Insight Capture & Experimentation Queue (`SOP-12` / `CS-33` — Formally Verified Zero-Drop):** Whenever the user shares a new insight, hypothesis, or reframing, **NEVER emit confirmation-gating stall phrases** (*"Want me to queue..."*, *"Should I dispatch..."*, *"Would you like me to run..."*, *"Ready on your go..."*; enforced mechanically by `CS-33` `aletheia sop12-check` & `aletheia-sop12-guard` plugin hook, formally proved zero-drop in Pure-`Init` Lean `4.36.0` `studies/aletheia_sop12_formal/Sop12ZeroDrop.lean`, literal `[]` axioms; reserve human sign-off strictly for destructive, external-PR, public-release, or paid-spend gates): in the same turn steelman it into a falsifiable exact-operator experiment (controls + kill gates), append to `cartography/EXPERIMENTATION_QUEUE.md`, log a timestamped SHA-256 Preregistration Amendment in `verification/AUDIT_LOG.md` (zero mid-flight mutation), and auto-dispatch it onto the live pipeline.
9. **Active Public HF Publishing (`SOP-13`):** Stage verified models/datasets under `$HOME/hf-releases/` (`WEIGHTS=0` in `expedition/`) and publish to public HF under **`ahrazzle/...`** via `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md`, `references/RESEARCH_MODEL_CARD_TEMPLATE.md`, & `scripts/publish_hf_artifact.sh` with inherited upstream licenses, atomic `SHA256SUMS` + receipt `file_sha256` resync, **0 internal expedition/swarm IDs** (`Track S*`/`EXP-Q*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#45xx`), mandatory NVML **Energy Efficiency & Power Profile** (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer, never fabricated), and `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (not bare `/usr/bin/python3` for `huggingface_hub`/`transformers`/`torch`).
10. **Standalone Repo Capture (`SOP-14`):** Promote standalone artifacts (`expedition/track-*`/`studies/`) into buildable, leak-scanned repos (`Moissanite-Labs`, `Foundation-0`, etc.) w/ receipts & Law-4 docs (**private team `isPrivate==true`:** push straight to repo immediately post fast hygiene/integrity per `SOP-11b` `[PRE-AUDIT / TEAM-OPEN]` + concurrent external audit; **public `isPrivate==false`:** blinded `PASS` pre-publish); check `gh api repos/<owner>/<repo>/code-scanning/default-setup --jq .state` pre-`codeql.yml` (`PATCH -f state=not-configured` on new repos or omit duplicate `codeql.yml` on PRs when `"configured"`).
11. **Per-Repo Open Breakthrough Tracker (`SOP-15`):** Maintain an open Breakthrough Tracker issue per active repo; post discoveries/obstructions immediately (`isPrivate==true`: `[PRE-AUDIT / TEAM-OPEN]` signpost per `SOP-11b`; `isPrivate==false`: post blinded `PASS`, `0` leaks, `[HYPOTHESIS]`/`[EXACT_PROVEN]`/`[SILICON_VERIFIED]`).
12. **Historical-Corpus Interposition (`SOP-16`):** Cross incoming portals against `Foundation-0/bayt-al-hikma`, `$HOME/hf-datasets/islamic-scientific-heritage-text/`, `Tracks S89–S90`, `Portal x/π`, `Foundation-0/fractals`, `Foundation-0/incentre-lattices`, & `Foundation-0/aletheia-corpus` via Law-5 operators/obstructions; archive verified historical certs to `bayt-al-hikma`.
13. **Zero-Waste Context & Worker Lifecycle (`SOP-17`):** Kill `[done]`/`>150K` idle workers; rotate high-churn roles between waves. Finish local prep once & park on `swarm_wait` (0 `ls`/`read_board` polls), keep large outputs on disk (`<=8L`/`<=1,500 B` posts w/ path+SHA-256+verdict), require workers to call `post_message` (`[done]`)+`swarm_wait` in the same final turn (after `update_steps`; 0 `tool_calls=[]`), & `/compact` pre-idle.
14. **Recursive Nested-Link Excavation (`SOP-18`/`CS-27`):** Follow outbound links (`depth 1->2->...`, cycle-safe, public-only, 0 CAPTCHA bypass) until exhausted (save DAG on disk), & scan BOTH public HF (`models`/`datasets`/`spaces`/`collections`) & GitHub (`repos`/branches/PRs).
15. **Turn-0 Domain-Stripped Interposition (`SOP-19`/`CS-28`):** Strip labels (`Stage A`), query RAG/index across ALL 7 pillars (Opt/Quant, Arch/Silicon, Math, Bio/Connectome, Physical, Verification, Heritage `SOP-16`), & log exact-operator transfer/obstruction per hit.
16. **Thin-Coordinator, Host Guard & Offload (`SOP-20`/`CS-29`):** NEVER inline verbose reads, multi-file edits, status sweeps, post-compaction `-c` scripts, `Traceback` loops, or `>40L`/`>4096 B` payloads in `@coordinator` (offload `QUICK_REFERENCE.md`/`aletheia diagnose`/`>40L` work to `thin-worker`). Bound checks (`pgrep -fa|cut -c1-160|head -n 4`, `head -n <=32`+`jq -c`, pipe wide logs through `|cut -c1-160|tail -n <=8`, chunk `>=3.6 KiB` files to `<=20L` `read_file` or `head -n <=20|cut -c1-160` `<4,096 B`, `jq 'select(.value.killed!=true)'` on `members.json`, prefer disk scripts over `-c`, 0 bare `grep -rn` w/o `-I --exclude-dir`, 0 root `audit-check .`, `manage_task kill` stale), serialize multi-GB loaders (`host_resource_guard.py`, `MemAvailable>=12 GiB`, `nvidia-smi<300 MiB`), keep `AGENTS.md` & `SKILL.md` `<24,000 B`, & use `$HOME`/relative paths in `BRIEF_*.md` (`0` `unix_home_path`).
17. **Rolling-Window Kaizen (`SOP-21`/`CS-30`):** Scan `[watermark+1..head]` via `scripts/kaizen_session_scanner.py` (`kaizen-vN`) across `K-01..K-06` (`CS-29` inline/`AGENTS.md`, `CS-26` `>150K`/unretired `[done]`, recurring boilerplate/`unix_home_path`, slow mutate/`cli_timeout_retry`/multi-delta/GPU/teardown churn, `CS-27`/`CS-28`, stalls/`429`/`systemd-oomd`/orphans). Back up (`--backup-files`), auto-apply fixes, verify `3x -I`+`audit-check --safety-scan`+`agy plugin validate --strict` (auto-`--rollback` on fail), advance `--watermark-file`, log 4-part card in `KAIZEN_CHANGELOG.md`, & retire (`SOP-17`).
18. **Recursive Forward-Unlock Horizon Exploration (`SOP-22` / `CS-31`):** Auto-trigger depth-1/depth-2 `U-1..U-5` expansion (`tools/forward_unlock_explorer.py` over `S178`'s `OPERATOR_CARD_V1` graph + `SOP-16` heritage) on `PROMOTE_TO_STAGE2`/`VERIFIED` findings: **`U-1`** compositional multiply, **`U-2`** parameter-free invariant generalization, **`U-3`** $N^*$ crossover break, **`U-4`** reverse/dual `LOCK x KEY` unlock, **`U-5`** depth-2 expansion bounded by Stage-1 kill gates, pure-$\mathbb{Q}$ Smith `EV/cost` priority (`S177`), and Law-5 anti-smuggling (`cartography/UNLOCK_FRONTIER.md` / `UNLOCK_TREE.json`).
    - **SOP-22b (Exhaustive Thread-Pulling & Multi-Thread Emergent Braiding):**
      - **Pull to Terminal End:** Never abandon a promising thread at `PROMOTE_TO_STAGE2`, first prototype, or a single-domain pass; pull each survivor to its **terminal end**: (a) exact formal theorem + verified HW/live prod deployment, or (b) tight minimal impossibility/obstruction cert (`Laws 3 & 4`).
      - **Multi-Thread & All-Together Braiding:** Braid surviving threads pairwise (`A×B`), triplewise (`A×B×C`), & **all-together** across pillars (`Law 5` `Stage A->B`, 0 smuggling) for **emergent higher-order invariants, failure-mode cancellations, & cross-domain value multipliers** under falsifiable kill gates, matched nulls, & **destructive-interference checks** (honestly kill clashing braids).
19. **Reciprocal Upstream Contribution (`SOP-23`/`CS-32`):** Contribute verified findings, bug/stub/vacuity catches, proofs, & compatible extensions to originating public repos (PR/issue matching `CONTRIBUTING.md`, style, & license) after verifying `isPrivate==false`, blinded verification `PASS`, Law-4 attribution, & `0` internal IDs/host paths/secrets.
20. **Transform-Before-Close Anti-Premature-Abandonment (`Law 2b` / `CS-34` — Formally Verified):**
    - NEVER close a promising, near-miss, or partial-regime hypothesis directly as `FALSIFIED` without first documenting at least one **Transformational Rescue Attempt** (`CoordinateOrGaugeSplit`, `HigherOrderDerivative` e.g. `vel->accel->jerk`, `ScaleOrKrylovThreshold`, `MultiPartCoupling`, `DualOrPreconditioner`) OR an **Explicit Mathematical Obstruction** (formally proved in Pure-`Init` Lean `4.36.0` `studies/aletheia_law2b_formal/Law2bTransformRescue.lean`, `11/11` theorems, literal `[]` axioms; enforced mechanically by `aletheia law2b-check` & `aletheia diagnose --check-law2b`).
    - **Honesty & Anti-Oversimplification:** If a transform rescue still fails matched controls, close cleanly as `FALSIFIED` (zero sunk-cost loops); when closing a multi-part biological/physical system purely from a `1`-DOF isolated ablation without a hard obstruction proof, explicitly flag **`SimplifiedModelScope`** rather than claiming full-system impossibility.

### Two-Lane Deployment Velocity: Push-First Team Collab vs Public Release Gates (`SOP-11b`)

- **Lane 1 — Private Team Collab (`isPrivate == true`):** Push verified raw data, scripts, proofs, & reports **straight to the team repo immediately** after fast hygiene/integrity checks (`0` secrets, `0` host paths, `WEIGHTS=0`, `3x -I` parity, `leanchecker RC=0` if Lean, `0` quarantined code). Tag commits/reports **`[PRE-AUDIT / TEAM-OPEN]`** and post a crisp 5–8L issue signpost for teammates. Run blinded external audits (`SOP-11`) **concurrently / post-push**, upgrading tags to **`[BLINDED PASS]`** as audits clear. **Anti-Bottleneck Rule:** NEVER hold team-collab waves locally waiting for R1->R2!
- **Lane 2 — Public Release / HF / Upstream PR (`isPrivate == false`, `SOP-13`, `SOP-14`, `SOP-23`):** Keep strict pre-publish gates: full independent verification `PASS` (`[BLINDED PASS]`), `SHA256SUMS` pinning, inherited licenses, & `0` internal IDs/host paths/secrets before posting publicly.
