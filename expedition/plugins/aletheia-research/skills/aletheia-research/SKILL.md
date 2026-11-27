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

Use this runbook to execute **The Aletheia Method** in either a **multi-agent swarm** or a **single-agent session**. It prevents the twin failure modes of AI research: *premature dismissal of new truths due to prototype bugs* and *hallucinated unity / repackaging of known parts*.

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
   - Never parks after Round 1. Mines raw sources into structured entry points AND a steelmanned `cartography/frontier_portals.md`.
   - Re-enters raw sources whenever any probe reports an anomaly, dimensionless coincidence, obstruction, or sharpness wall, deriving the sharpest next equation/experiment and routing it to peers.
2. **`<domain>-probe` (2–3 Domain Explorers):**
   - Test steelmanned hypotheses directly against real upstream equations, code, or data (zero synthetic proxy substitution).
   - Loop every surprise, exact cancellation, or obstruction back to `@portal-keeper` immediately.
3. **`synthesizer` (Cross-Domain Operator Architect):**
   - Tests whether structures across domains share exact algebraic/operator maps, dualities, or Schur complements (Law 5 / Gate 5: zero language smuggling).
4. **`verifier` (Adversarial Tomography Oracle $\mathcal{G}_{\mathrm{obs}}$):**
   - Writes zero-shared-code independent verifiers in `verification/checks/check_NNN_*.py` and logs every verdict (`VERIFIED`, `PARTIAL/FRAGILE`, `FALSIFIED`) permanently in `verification/AUDIT_LOG.md`.
   - When finding a defect, supplies both the minimal failing witness and—where the core truth holds—the exact hypothesis/gate repair.
5. **`peer-weaver` (Ecosystem & Compute Handoff):**
   - Reads actual peer PR diffs and full-text prior art so the swarm never duplicates `N0` work, maps uncharted seams, indexes verified Draft PRs, and packages portable Wave 2+ compute manifests (`aletheia handoff`).

**Branch-Spawning Rule:** Spawn a dedicated specialist theorem/experiment branch ONLY once (a) a core foundation has cleared `VERIFIED` audit, and (b) an explicit obstruction or sharpness proof pinpoints the higher-order object needed to push past it.

---

## 2. Single-Agent Execution Loop (Strict Phase Separation)

When working without a swarm, run four explicit phases rather than blending critique and invention in a single pass:

1. **Portal Phase (Unconcealment + Beyond-Language Lens):** Strip disciplinary nouns and arbitrary base-10/coordinate numerology (*Stage A*), compress perceived relational silhouettes into coordinate-, unit-, and radix-free exact invariants or zero-residual null-equivalences (*Stage B*), and record 3–5 steelmanned exact hypotheses in `cartography/frontier_portals.md`. Do not dismiss any rough lead before writing down its strongest repaired form.
2. **Probe Phase (Realization):** Implement one concrete hypothesis deterministically against real target equations/data; log anomalies and coincidences immediately.
3. **Tomography Phase (Clean-Room Audit):** Run an independent zero-shared-code verification script enforcing exact/null oracles, coordinate/basis/unit invariance, R1–R5 gates, and full-text prior-art checks; log the honest verdict in `verification/AUDIT_LOG.md`.
4. **Resonance Phase (Portal Re-Entry):** Feed every anomaly, counterexample, or sharpness wall back into the Portal Phase before moving to a new topic.

---

## 3. Executable CLI Workflow (`v2.0.0`)

```bash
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

Every verification script must use zero bare `assert`s on validation paths, LF-only line endings, and produce identical verdicts across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

---

## 4. Post-Compaction SOP Re-Anchor, Living Docs & Immediate Corpus Archival

Execute this exact checklist **on the first turn after every `/compact` or session restart**:

1. **Reload Methodology Ground Truth:** Reload `SKILL.md` and [references/QUICK_REFERENCE.md](references/QUICK_REFERENCE.md) (5 Laws, `R1–R7`, `CS-01..CS-31`, `OWN_TERMS_FIRST`, Law 2b), plus any machine-/workspace-local runbook and living ledger, via bounded `<= 40`-line slices or an ephemeral `thin-worker` offload per `SOP-20` (`CS-29`). Never assume a compaction summary preserved every SOP constraint.
2. **Audit for Compaction Drift (`CS-01` & `CS-13`/`CS-14`):**
   - Run `python3 -m aletheia diagnose <expedition-dir> --portals-path <expedition-dir>/cartography/frontier_portals.md`.
   - Check freshness of `cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, and any workspace living ledger; update stale entries immediately before launching new work.
3. **Actively Document on Disk (Zero Memory-Only State):**
   - Whenever a lead/anomaly appears, a track freezes, an obstruction or prior-art correction emerges (`CS-13`), or a PR/review ships, update `cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, and the living ledger, and run `aletheia audit-check <doc> --strict-ancestors --safety-scan` (`0` leaks, `0` `CYA-GAP` findings).
4. **Immediate-on-Suspected-Finding `aletheia-corpus` Sync (Data-Loss Protection):**
   - **Trigger:** Immediately whenever a new finding, anomaly, obstruction, or candidate theorem is **even suspected** — do not wait for a full wave to close — plus at every closed track/wave so raw reasoning traces and transcripts are immediately preserved against crashes or data loss.
   - **Verification & Isolation:** Compile via the secret-scrubbed corpus compiler excluding unrelated private repos/orgs and avoiding collaborator outside-check paths (`git merge-tree --write-tree RC=0`). Verify with `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` (`0` live secrets, `< 95 MiB` per file), and 3-mode `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tools/compile_aletheia_corpus.py --verify-only`.
5. **Re-Confirm Active Operational & Host-Local SOPs:**
   - Re-check any machine-local resource/concurrency limits in the workspace runbook, clean temporary verification snapshots immediately, and verify live `isPrivate`, `state`, `isDraft`, and `headRefOid` before every GitHub write.
6. **Mandatory Branch/PR Excavation & Author-Portfolio Expansion (SOP-9 & SOP-10):**
   - **Never stop at `main`:** On every repository portal (internal or external), inspect all non-`main` branches and open PRs (checking ancestry vs. `main`) to excavate unmerged research, datasets, harnesses, and fixes before writing new code.
   - **Expand the author graph:** For every high-signal repository portal, inspect the author/owner's other public repositories (`isPrivate == false` verified live) to discover adjacent codebases and sibling datasets that compound into the epistemic web.
7. **Mandatory External-CLI Verification & 13-Family Multi-CLI Council via `@council-router` (SOP-11 — Anti-Monoculture & Clean-Prompt Mandate):**
   - **HARD RULE — NO CLAUDE ON RL/INFERENCE:** **NEVER use ANY Claude model (hosted or standalone `claude -p`) for RL, post-training, ES/LoRA-ES, quantization, model-architecture, or inference-stack work or audits** — route ALL RL/inference work & external audits strictly to Gemini + non-Claude external families (`muse`, `vibe` `mistral-large-4-0`/`zai-glm-5-3`/`deepseek-v4-1-flash`, `qwen4-max`, `hermes`, `grok-4.7` when active).
   - **ALL independent adversarial verification MUST run through external non-Gemini model families/CLIs** (`muse` Muse Code, `qwen` Qwen Code `qwen4-max`, `vibe`, `grok`, `opencode`, `commandcode`, `hermes`, plus `claude` Claude Code strictly for non-RL/non-inference work) via **`@council-router`** — never accept same-family Gemini self-verification alone! Keep prompts 100% focused on the problem/files/criteria (**NEVER tell delegated agents their model, vendor, tier, or CLI harness**; record model provenance externally in `verification/reports/` & `AUDIT_LOG.md`).
   - Actively route research, design, hardcore engineering, offloaded delta tasks, and external-CLI adversarial audits across **all 8 live external CLI pathways & 13+ model families**:
     - **Antigravity Native Swarm (Gemini 4 — Build/Research/Orchestration):** Default **`gemini-4-neon-xhigh`**. Reserve **`gemini-4-carbon-high`** strictly as a **high-value ace card** for deep tech/math/science breakthroughs (shares pool with `neon` and depletes faster — never use casually!). Use **`gemini-4-hydrogen-xhigh`** for speed/routine operational roles (`@council-router`, `@monitor`, `@peer-weaver`, `@corpus-compiler`, `@session-cartographer`), and offload ~5–10% of non-RL coding/delta work outside Gemini onto standalone **Muse Code** / **Claude Code** (non-RL/non-inference only) CLIs via `@council-router` (NEVER `gemini-3.8-flash-*` or `argon`, NEVER downgrade Gemini tiers, and NEVER auto-switch swarm workers to Antigravity-hosted `claude-opus-5-5-*` / `claude-sonnet-5-5-*` on `[quota] <= 15%` — `100%` telemetry masks `429 RESOURCE_EXHAUSTED` `146h` lockouts; keep workers on `gemini-4-hydrogen-xhigh`).
     - **Claude Code CLI (`claude 2.1.332`):** Standalone **`claude -p --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence`** (Opus/Sonnet via `@council-router`, high allowance; avoids `300s` buffered `--output-format text` stalls) strictly for **non-RL/non-inference system design, clean architecture, offloaded fixes & independent PR/proof verification** (NEVER RL/post-training/ES/quantization/architecture/inference).
     - **Muse Code CLI (`muse 1.4.25`):** Standalone **`muse exec`** (`--prompt-file`, `--workspace`, `--reasoning-effort high`, high allowance via `@council-router`) for **independent cross-family verification, audits, and offloaded coding/delta work**.
     - **Qwen Code CLI (`qwen 0.28.4`):** Newly released **`qwen4-max`** (`xhigh`, `1M` ctx, `--approval-mode plan --chat-recording=false` for read-only audits or `--approval-mode auto` for read-only test execution) plus `deepseek-v4-pro-0813`, `glm-5.3`, `qwen3.8-max`, `deepseek-v4.1-flash`.
     - **xAI Grok CLI (`grok 1.0.92`):** Heavy **`grok-4.7`** (`--reasoning-effort high` — **hardcore physical/thermal/structural/manufacturing/bare-metal engineering**, `aska-physical/optifab` & silicon) & rapid **`grok-4.7-build-fast`**.
     - **OpenCode CLI (`opencode v2.4.1`):** **`opencode-go/gpt-6-luna`** (OpenAI), **`opencode-go/deepseek-v4-pro`** (DeepSeek heavy), **`opencode-go/qwen4-max`** (Alibaba), **`opencode-go/kimi-k3.1-pro`** (Moonshot), MiniMax M3, MiMo V2.6 Pro, Hunyuan 4.
     - **CommandCode CLI (`commandcode 1.93.3`, 105 models):** Live hosted **`thinkingmachines/inkling-2-mini`** + 100+ open/frontier models.
     - **Hermes Agent CLI (`hermes v0.23.4`):** Nous Research (`nous` / `krea-3` / `moa` Mixture-of-Agents).
     - **Mistral Vibe CLI (`vibe 3.1.4`, `$250` resetting budget):** Tier 1 **`mistral-large-4-0`**, Tier 2 **`zai-glm-5-3`**, Tier 3 **`zai-glm-5-3-flash`**, Tier 4 **`deepseek-v4-1-flash-1017`**. Always export `PYTHONDONTWRITEBYTECODE=1` on read-only CLI audits.
8. **Automatic PI Insight Capture & Zero-Drop Experimentation Queue (`SOP-12`):**
   - Whenever the user shares a new insight, hypothesis, or reframing, automatically steelman it into a falsifiable exact-operator experiment (explicit controls + kill gates), append it to `cartography/EXPERIMENTATION_QUEUE.md`, log a timestamped SHA-256 Preregistration Amendment in `verification/AUDIT_LOG.md` (never mutating an already-locked preregistration mid-flight), and queue/dispatch it onto the live execution pipeline automatically — never leave a novel user insight dangling for confirmation.
9. **Active Public Hugging Face Publishing (`SOP-13` — `aletheia-hf-publish` Skill):**
   - Proactively publish every verified quantized, fine-tuned, or newly designed model (and its strictly disjoint datasets) to public Hugging Face under **`ahrazzle/...`** by loading the global **`aletheia-hf-publish`** skill (`$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md`) and executing its fail-closed helper script (`scripts/publish_hf_artifact.sh`). Always stage under `$HOME/hf-releases/` (`WEIGHTS=0` inside `expedition/`), preserve exact inherited upstream licenses, pass pre-upload secret/path leak & SHA-256 checks, register in the appropriate `ahrazzle` HF collection, and record live URLs in the living ledger.
10. **Mandatory Standalone Repo & Artifact Capture (`SOP-14` — Zero Buried Breakthroughs):**
    - Never leave verified high-value standalone engineering artifacts (bare-metal CUDA/PTX/AVX-512 kernels, inference engines, compilers, or reusable tools) buried solely inside `expedition/track-*` or a `studies/` subdirectory. Promote them promptly to a dedicated, buildable, leak-scanned public repository under the appropriate organization (e.g., `Moissanite-Labs/silikernels` for bare-metal silicon kernels) with build/compile checks, receipts, and Law-4 scope documentation.
11. **Mandatory Per-Repo Open Breakthrough & Convergence Tracker Issue (`SOP-15` — Zero-Drop Idea Capture Across Compaction):**
    - Every active repository MUST have an open GitHub issue tracking breakthrough, novel, or promising ideas, cross-repo convergences, obstructions, and external collaborator insights (opening a dedicated new issue when a discovery is major). **Immediately** upon any "voila" moment or high-signal connection—before diving deeper into testing or hitting compaction—post it to the repo's Breakthrough Tracker issue with honest Law-4 status (`[HYPOTHESIS]`, `[EXACT_PROVEN]`, `[SILICON_VERIFIED]`) and zero private/secret leaks.
12. **Mandatory Historical-Corpus & Cross-Archive Interposition (`SOP-16` — Always Interpose New Portals With Our Historical & Foundational Corpora):**
    - Whenever ANY new incoming portal, paper, codebase, dataset, or PI insight arrives, ALWAYS run an explicit **Historical-Corpus & Cross-Archive Interposition Pass** crossing the incoming mechanism against our persistent historical/foundational corpora (`Foundation-0/bayt-al-hikma`, `$HOME/hf-datasets/islamic-scientific-heritage-text/`, `Tracks S89–S90`, `Portal x/π`, `Foundation-0/fractals`, `Foundation-0/incentre-lattices`, `Foundation-0/aletheia-corpus`). Transfer strictly via Law-5 exact operators, algorithmic recurrences, or provable obstructions (zero language smuggling), and actively capture every verified historical analysis, manuscript index, exact certificate, and Lean 4 formalization back into **`Foundation-0/bayt-al-hikma`** so zero historical value remains stranded.

13. **Zero-Waste Context, Cold-Cache & Ephemeral Worker Lifecycle (`SOP-17`):**
    - **Retire & Respawn Instead of Cold-Cache Reactivation:** Never wake a bloated (`>150K`-token) idle worker after prompt-cache expiry for an unrelated or delayed task (which bills the entire stale history as a cold cache miss!). Once a worker lands its work cleanly on disk (zero running background tasks), retire it (`swarm kill`) and spawn a fresh, zero-context worker for the next task or wave; rotate high-churn operational roles (`@council-router`, `@peer-weaver`, `@session-cartographer`, `@corpus-compiler`) between waves.
    - **External-File-In-Place & Concise Board Posts (`<= 12` Lines):** Keep large logs, manifests, diffs, and full reports on disk — read/edit in place via targeted line ranges and filtered commands, never dumping long raw blocks into session context or board posts (cite disk path + SHA-256 + 1-line verdict). Before long idle periods in interactive sessions, manually `/compact` to minimize cold-cache reload cost.

14. **Recursive Nested-Link Portal Excavation & Multi-Platform Author-Portfolio Expansion (`SOP-18` / `CS-27`):**
    - **Exhaust High-Signal Embedded Links Recursively:** Whenever a portal (post, paper, repo, thread) is adjacent to our work, extract its embedded links and recursively traverse high-signal nested portals (`depth 1 -> depth 2 -> ...`, cycle-safe, public-only, zero CAPTCHA bypass) until incremental mathematical/systems value is exhausted, recording the nested link DAG on disk.
    - **Symmetric Hugging Face + GitHub Portfolio Scans:** Whenever a Hugging Face model/dataset/Space (or GitHub repo) is high-signal, ALWAYS enumerate ALL public Hugging Face models, datasets, spaces, and collections by that author/org alongside their public GitHub repos, non-`main` branches, and open PRs (`SOP-9`/`SOP-10`).

15. **Mandatory Turn-0 Domain-Stripped Full-Portfolio Interposition (`SOP-19` / `CS-28` — Anti-Domain-Silo Gate):**
    - **Strip Labels & Query All Pillars at Turn 0 (Before Replying or Scoping):** Never silo an incoming portal by its title/venue. Immediately strip disciplinary vocabulary (`Stage A`) into raw mathematical primitives (covering/packing, affine whitening, LP/duality, signed graph cycles, transforms, sparsity, invariants), query the persistent RAG/index archive across ALL past tracks/portals/datasets, and force an explicit cross-portfolio check across **Optimization/Quantization (`SiliQuant`/`Weft`)**, **Architecture/Silicon (`HoloSphere`/`SiliKernels`)**, **Pure Math (`math0`/`quotient-lp-bounds`/`incentre-lattices`)**, **Bio/Connectome (`Track S102` MaleCNS)**, **Physical/Engineering (`OptiFab`)**, **Verification/Swarm (`Aletheia`)**, and **Historical Corpora (`Bayt al-Ḥikma` `SOP-16`)** — recording either an exact-operator transfer or an explicit obstruction for every hitting pillar.

16. **Mandatory Thin-Coordinator & Ephemeral-Worker Offload Discipline (`SOP-20` / `CS-29` — Razor-Thin Orchestrator Context):**
    - **Zero Verbose Payloads Inline:** NEVER run verbose tool calls, large file reads, multi-file edits, git/CI/status sweeps, data retrievals, or build/test logs directly inside `@coordinator`'s long-lived session when the raw output has no ongoing conversational relevance (every inline byte $B$ is re-read across all $T$ future turns at cumulative cost $T \cdot B \cdot c_{\text{hit}} + \text{compaction/cold-miss amplification}$).
    - **Pure-$\mathbb{Q}$ Crossover & Ephemeral `hydrogen-xhigh` Offload:** Offload whenever $T \cdot B \cdot c_{\text{hit}} > W_{\text{worker}} + T \cdot s \cdot c_{\text{hit}}$ (in practice, ANY multi-file read/edit, verbose CLI/API retrieval, status/CI sweep, or build/test log `> ~40` lines) to fresh `0`-context ephemeral `gemini-4-hydrogen-xhigh` workers that write artifacts/logs to disk, post a `<= 8`-line condensed summary + disk path + SHA-256, and are immediately `swarm kill`ed on `[done]` (`SOP-17`). Reserve `@coordinator` strictly for strategic steering, cross-track synthesis, concise decision state, and crisp user communication.
17. **Autonomous Rolling-Window Kaizen Self-Optimization (`SOP-21` / `CS-30` — Zero-Wait Cursor-Watermarked Loop):**
    - **Zero-Duplicate Rolling Window (`[watermark + 1 .. head]`):** Run `scripts/kaizen_session_scanner.py` via ephemeral `0`-context `kaizen-optimizer` (`kaizen-vN`) workers across board logs, transcripts, and `AUDIT-*.md` reports strictly after the persisted watermark cursor (`cartography/kaizen_watermark.json`) to quantify `K-01..K-06` (`CS-29` inline bloat, `CS-26` `>150K`/unretired `[done]`, `>= 2`-track recurring `O_NOFOLLOW`/`bool==int`/`UnicodeDecodeError`/stale-results/prose-drift boilerplate, `> 10 min` uncapped mutate/multi-delta churn, `CS-27`/`CS-28` depth-0/silo misses, and silent stalls/orphaned temp snapshots).
    - **Immediate Verified Auto-Fix, Fail-Closed Rollback & 4-Part Card:** Back up target files (`--backup-files`), immediately apply the best verified local fix without waiting for user confirmation, verify with `3x -I` parity + `aletheia audit-check --safety-scan` + `agy plugin validate --strict` (automatically restoring `--rollback` on any failure; never bypassing `SOP-11` external audit or mutating git history), advance `--watermark-file`, log to `cartography/KAIZEN_CHANGELOG.md` with the 4-part notification card (**Problem + Evidence**, **Fix + Verification + Rollback**, **Options B/C**, **Zero-Wait Active Status**), and retire `kaizen-vN` immediately (`SOP-17`).
18. **Recursive Forward-Unlock Horizon Exploration (`SOP-22` / `CS-31` — "What Does This Further Unlock?"):**
    - **Mandatory Auto-Trigger:** Never close a `PROMOTE_TO_STAGE2` or `VERIFIED` finding/convergence as a dead-end trophy (`CS-31`). Every verified breakthrough immediately triggers cycle-safe recursive depth-1/depth-2 `U-1..U-5` expansion via `tools/forward_unlock_explorer.py` coupled to `Track S178`'s `OPERATOR_CARD_V1` convergence graph (`975+` cards) and `SOP-16` heritage anchors.
    - **`U-1..U-5` Typed Expansion & Smith `EV/cost` Ranking:** Expand **`U-1`** compositional multiply ($A \circ B$), **`U-2`** parameter-free invariant generalization, **`U-3`** crossover-horizon $N^*$ regime break, **`U-4`** reverse/dual `LOCK x KEY` unlock across active pillars & `SOP-16` heritage corpora, and **`U-5`** recursive depth-2 expansion (`S -> M -> D`), rejecting Law-5 vocabulary-only decoys and transitive regime contradictions (`R5`), bounding every edge with a falsifiable Stage-1 kill gate, ranking paths by pure-$\mathbb{Q}$ Smith `EV/cost` priority (`Track S177`), and writing `cartography/UNLOCK_FRONTIER.md` and `cartography/UNLOCK_TREE.json`.
