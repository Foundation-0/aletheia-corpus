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

Every verification script must use zero bare `assert`s on validation paths, LF-only line endings, unconditional `PREREG` `--check` gate re-derivation (zero `if key in d:` optional-skip bypasses), per-subarm state resets (`reset_hyst2()`/KV cache), synced legacy-tier prose, and identical outputs across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

---

## 4. Post-Compaction SOP Re-Anchor, Living Docs & Immediate Corpus Archival

Execute this exact checklist **on the first turn after every `/compact` or session restart**:

1. **Reload Methodology Ground Truth:** Reload `SKILL.md` and [references/QUICK_REFERENCE.md](references/QUICK_REFERENCE.md) (5 Laws, `R1–R7`, `CS-01..CS-31`, `OWN_TERMS_FIRST`, Law 2b), plus any local runbook/living ledger, via bounded `<= 40`-line / `< 3.6 KiB` (`<= 20`-line on wide reports/briefs) slices or an ephemeral `thin-worker` offload (`SOP-20`/`CS-29`), and surface a concise 2–4 line visible re-anchor + active-portal retention receipt (`sha256sum` + `| cut -c1-160`) before parking on `swarm_wait`. Never assume compaction kept every constraint.
2. **Audit for Compaction Drift (`CS-01` & `CS-13`/`CS-14`):** Run `python3 -m aletheia diagnose <expedition-dir> --portals-path <expedition-dir>/cartography/frontier_portals.md`; refresh stale `cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, and living ledger entries before launching new work.
3. **Actively Document on Disk (Zero Memory-Only State):** Immediately persist new leads, frozen tracks, obstructions, prior-art corrections (`CS-13`), or shipped PRs to `cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, and the living ledger, verifying `aletheia audit-check <doc> --strict-ancestors --safety-scan` (`0` leaks/`CYA-GAP`).
4. **Immediate-on-Suspected-Finding `aletheia-corpus` Sync:** Whenever a finding, anomaly, obstruction, or candidate theorem is **even suspected** (and at every closed wave), compile into `Foundation-0/aletheia-corpus` excluding private repos and collaborator conflicts (`git merge-tree --write-tree RC=0`), verifying `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` (`0` secrets, `< 95 MiB`/file), and 3-mode `-I` parity on `tools/compile_aletheia_corpus.py --verify-only`.
5. **Re-Confirm Operational & Host Guardrails:** Enforce **Host CPU-RAM + GPU Single-Loader Serialization** (`time env ... python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 [--require-gpu-idle] [--timeout-seconds <N>] -- <cmd>`, placing shell builtin `time` BEFORE `host_resource_guard.py --exec --`, never after `--`; using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for PyTorch/GPU and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia` without `-I` for `aletheia 2.1.0`; `exec env` prevents outer `bash -c` ancestor self-collisions; guard exports `ALETHEIA_RESOURCE_GUARD_ACTIVE=1`, auto-defaults `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True` via `setdefault` on `--require-gpu-idle`, and holds `$HOME/.cache/aletheia-locks/heavy_model_loader.lock`, `MemAvailable >= 12 GiB`, PSI `< 25%`, `0` concurrent multi-GB CPU/GPU model loads, `nvidia-smi < 300 MiB`), enforce `profiles/probe.md`'s **1-Pass Live-GPU Preregistration Budget & Pre-Teardown Flush** (pre-flight tokenizer-BOS `ids[0]==bos` + full-scope AST undefined-name & verdict/report mock dry-run + `--torch-selftest` reader/attr/`sys.modules` reload/prod-dtype/`*_bench` smoke/1-chunk base-NLL/isolated-frame `memory_allocated(0)==0` teardown + 1-step micro-check + `< 30s` standalone `*_bench` throughput/overhead clearing before `--run-live-gpu` / `--verify-gpu`, `<= 2` combined GPU runs without iterating latency jitter via full runs; wrap compiled CUDA microbenches in `--timeout-seconds 60` / `timeout -k 5 60` + `NotificationTimeoutSeconds`, preferring CUDA Graph capture over barrier/persistent hangs; flush per-arm metrics incrementally and write `STAGE1_VERDICT.json` **BEFORE** helper-scoped `del ..., mod; torch.cuda.memory_allocated()==0` teardown w/o lingering `for blk/sub` loop vars — never `nvidia-smi` inside active CUDA Python; verify `nvidia-smi < 50 MiB` post-exit; no `/usr/bin/time`), contain external audit snaps inside `$HOME/.cache/aletheia-snaps/<track>_audit/` (reclaiming `r{N-1}` via `chmod -R u+w` before `rN` and deleting on verdict), and verify live `isPrivate`, `state`, `isDraft`, and `headRefOid` before any GitHub write. Keep worker context `< 350K` tokens (`cartographer`/`probe` use `wc -l`/`rg -n`/`tail -n <=60`/`jq -c` and `<= 80-150L` `read_file` slices vs bulk tracker/code dumps).
6. **Mandatory Branch/PR Excavation & Author-Portfolio Expansion (`SOP-9` & `SOP-10`):** Never stop at `main` — enumerate all non-`main` branches and open PRs (ancestry vs. `main`), and scan the owner's public repos (`isPrivate == false`) for adjacent codebases and sibling datasets.
7. **Mandatory External-CLI Verification & Multi-CLI Council via `@council-router` (`SOP-11`):**
   - **HARD NO-CLAUDE-ON-RL-OR-INFERENCE RULE:** **NEVER use ANY Claude model (hosted or `claude -p`) for RL, post-training, ES/LoRA-ES, quantization, model-architecture, or inference-stack work or audits** — route ALL RL/inference work & external audits strictly to Gemini + non-Claude external families (`muse`, `vibe`, `qwen4-max`, `hermes`, `grok-4.7` when active).
   - **ALL independent verification MUST run via external non-Gemini CLIs** routed through `@council-router` (zero Gemini-only sign-off; **NEVER reveal model/vendor/tier/CLI names inside prompts**; record provenance externally in `verification/reports/` & `AUDIT_LOG.md`; keep `@council-router` `< 300K` tokens via `wc -l`/`rg -n` CLI guides and targeted `<= 120`-line `read_file` cross-checks instead of bulk-reading multi-thousand-line sources):
     - **Antigravity Native Swarm:** Default **`gemini-4-neon-xhigh`**; reserve **`gemini-4-carbon-high`** strictly for deep breakthroughs (shared pool); use **`gemini-4-hydrogen-xhigh`** for routine roles (`@council-router`, `@monitor`, `@peer-weaver`, `@corpus-compiler`, `@session-cartographer`), offloading ~5–10% non-RL coding/audit work to **Muse Code** / **Claude Code** (non-RL only; NEVER `gemini-3.8-flash-*`/`argon`, tier downgrades, or hosted `claude-opus-5-5-*`/`sonnet-5-5-*` on `[quota]<=15%` — `100%` masks `429` `146h` lockouts; keep workers on `gemini-4-hydrogen-xhigh`).
     - **Claude Code (`claude 2.1.332`):** `-p --effort low --output-format stream-json --verbose --max-turns 24 --tools Read,Grep,Glob --no-session-persistence` strictly for non-RL/non-inference design, offloaded fixes & PR/proof audits (avoids `300s` buffered stalls).
     - **Muse Code (`muse 1.4.25`):** Prepend `"IMPORTANT EXECUTION CONSTRAINT: Work strictly as a SINGLE agent. NEVER invoke any workflow, subagent, delegation, or skill-reading tools."` at line 1 of the prompt file and pass `muse exec --model muse-wonder-full-1.0 --prompt-file <PATH> --workspace <PATH> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` + targeted section manifest (prevents `14`-agent `muse.workflow` hijacks & `240s`–`360s` `RC=124` timeouts).
     - **Qwen Code (`qwen 0.28.4`):** `qwen4-max` (`xhigh`, `1M` ctx, `--approval-mode plan --chat-recording=false` or `auto`), `deepseek-v4-pro-0813`, `glm-5.3`, `qwen3.8-max`, `deepseek-v4.1-flash`.
     - **xAI Grok (`grok 1.0.92`):** `grok-4.7` (`--reasoning-effort high` — physical/thermal/silicon & `optifab`) & `grok-4.7-build-fast`.
     - **OpenCode (`opencode v2.4.1`):** `opencode-go/gpt-6-luna`, `opencode-go/deepseek-v4-pro`, `opencode-go/qwen4-max`, `opencode-go/kimi-k3.1-pro`, MiniMax M3, MiMo V2.6 Pro, Hunyuan 4.
     - **CommandCode (`commandcode 1.93.3`):** Live hosted `thinkingmachines/inkling-2-mini` + 100+ models.
     - **Hermes (`hermes v0.23.4`):** `nous` / `krea-3` / `moa`.
     - **Mistral Vibe (`vibe 3.1.4`):** `mistral-large-4-0`, `zai-glm-5-3`, `zai-glm-5-3-flash`, `deepseek-v4-1-flash-1017` — default read-only audits to `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` + targeted section guide + parallel `read_file`-only batching prompt (`Read multiple files in parallel batches per turn via read_file ONLY; NEVER invoke bash/shell or write tools`, eliminating `300s`/`360s` `VIBE_RC=3` sequential-read/`turn_limit` timeouts). Export `PYTHONDONTWRITEBYTECODE=1` on RO audits.
8. **Automatic PI Insight Capture & Experimentation Queue (`SOP-12`):** Whenever the user shares a new insight, hypothesis, or reframing, steelman it in the same turn into a falsifiable exact-operator experiment (controls + kill gates), append to `cartography/EXPERIMENTATION_QUEUE.md`, log a timestamped SHA-256 Preregistration Amendment in `verification/AUDIT_LOG.md` (zero mid-flight mutation), and dispatch it onto the live pipeline.
9. **Active Public HF Publishing (`SOP-13`):** Stage verified models/datasets under `$HOME/hf-releases/` (`WEIGHTS=0` in `expedition/`) and publish to public HF under **`ahrazzle/...`** via `$HOME/.gemini/config/skills/aletheia-hf-publish/SKILL.md`, `references/RESEARCH_MODEL_CARD_TEMPLATE.md`, & `scripts/publish_hf_artifact.sh` with inherited upstream licenses, atomic `SHA256SUMS` + receipt `file_sha256` resync, **0 internal expedition/swarm IDs** (`Track S*`/`EXP-Q*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#45xx`), mandatory NVML **Energy Efficiency & Power Profile** (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer, never fabricated), and `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (not bare `/usr/bin/python3` for `huggingface_hub`/`transformers`/`torch`).
10. **Mandatory Standalone Repo Capture (`SOP-14`):** Promote verified standalone engineering artifacts (kernels, engines, compilers, tools) out of `expedition/track-*` / `studies/` into buildable, leak-scanned public repos under the fitting org (`Moissanite-Labs/silikernels`, etc.) with receipts and Law-4 docs; check `gh api repos/<owner>/<repo>/code-scanning/default-setup --jq .state` before pushing `.github/workflows/codeql.yml` (`PATCH -f state=not-configured` before pushing custom `codeql.yml` on new repos or omit duplicate `codeql.yml` on PRs when `"configured"` to prevent SARIF rejection).
11. **Per-Repo Open Breakthrough Tracker (`SOP-15`):** Maintain an open Breakthrough Tracker GitHub issue in every active repo and post high-signal discoveries/obstructions immediately (`[HYPOTHESIS]`, `[EXACT_PROVEN]`, `[SILICON_VERIFIED]`, zero private/secret leaks).
12. **Historical-Corpus & Cross-Archive Interposition (`SOP-16`):** Cross incoming portals against `Foundation-0/bayt-al-hikma`, `$HOME/hf-datasets/islamic-scientific-heritage-text/`, `Tracks S89–S90`, `Portal x/π`, `Foundation-0/fractals`, `Foundation-0/incentre-lattices`, and `Foundation-0/aletheia-corpus` strictly via Law-5 exact operators/obstructions, capturing verified historical artifacts back into `Foundation-0/bayt-al-hikma`.
13. **Zero-Waste Context, Cold-Cache & Ephemeral Worker Lifecycle (`SOP-17`):** Retire (`swarm kill`) workers once work is landed on disk (zero running tasks) or before waking idle `>150K`-token sessions after cache TTL expiry; rotate high-churn roles between waves. Finish independent local prep once and park on `swarm_wait` (never poll `ls`/`read_board` in loops for a peer artifact), keep large logs/manifests/reports on disk (`<= 12`-line board posts citing path + SHA-256 + verdict), require workers to call `post_message` (`[done]`) + `swarm_wait` in the same final turn (after any `update_steps`; NEVER end a worker turn with plain text `tool_calls=[]`), and manually `/compact` before long idle gaps.
14. **Recursive Nested-Link Portal Excavation & Symmetric Portfolios (`SOP-18` / `CS-27`):** Follow high-signal outbound links recursively (`depth 1 -> 2 -> ...`, cycle-safe, public-only, zero CAPTCHA bypass) until value is exhausted (save link DAG on disk), and scan BOTH public HF (`models`, `datasets`, `spaces`, `collections`) and public GitHub (`repos`, branches, PRs).
15. **Mandatory Turn-0 Domain-Stripped Portfolio Interposition (`SOP-19` / `CS-28`):** Before scoping/replying, strip labels (`Stage A`), query the RAG/index archive across ALL pillars (**Optimization/Quantization**, **Architecture/Silicon**, **Pure Math**, **Bio/Connectome**, **Physical**, **Verification**, **Heritage `SOP-16`**), and record an exact-operator transfer or obstruction for every hitting pillar.
16. **Mandatory Thin-Coordinator, Single-Loader Host Guard & Ephemeral Offload (`SOP-20` / `CS-29`):** NEVER inline verbose reads, multi-file edits, status sweeps, post-compaction inline `python3 -c` transcript-recovery scripts, JSON-schema `Traceback` loops, or `>40`-line/`>4096 B` payloads inside `@coordinator` ($T \cdot B \cdot c_{\text{hit}} > W_{\text{worker}} + T \cdot s \cdot c_{\text{hit}}$; offload post-compaction `QUICK_REFERENCE.md`/`aletheia diagnose` re-reads & `>40`-line work to fresh `0`-context `thin-worker`). Bound process/status checks (`pgrep -fa ... | cut -c1-160 | head -n 4`, `head -n <=32` + `jq -c`, pipe `grep`/`tail` over wide cartography/log rows `frontier_portals.md`/`EXPERIMENTATION_QUEUE.md`/`AUDIT_LOG.md` through `| cut -c1-160 | tail -n <=8` and chunk wide-line `*_REPORT.md`/`BRIEF_*.md`/`PORTALS_*.md`/`*VERDICT*.json` (`>= 3.6 KiB`) to `<= 20`-line `read_file` slices or `head -n <=20 | cut -c1-160` so tool previews stay `< 4,096 B` with zero `4,119`/`4,120 B` wrappers, `jq 'select(.value.killed!=true)'` on `members.json` instead of `4 KiB+` `swarm status` dumps, prefer disk scripts over multi-KB `-c` cmdlines, NEVER run bare `grep -rn` across `track-*` without `-I` + `--exclude-dir`, NEVER run `audit-check .` at `expedition/` root, and `manage_task` `kill` superseded background searches), serialize multi-GB CPU-RAM/GPU checkpoint loaders strictly 1 at a time (`host_resource_guard.py`, `MemAvailable >= 12 GiB`, `nvidia-smi < 300 MiB`), keep `rules/AGENTS.md` and `SKILL.md` `< 24,000 B`, and use `$HOME` / relative paths in `BRIEF_*.md` (`0` `unix_home_path` leaks).
17. **Autonomous Rolling-Window Kaizen (`SOP-21` / `CS-30`):** Scan `[watermark + 1 .. head]` via `scripts/kaizen_session_scanner.py` using ephemeral `kaizen-vN` workers across `K-01..K-06` (`CS-29` inline/python/traceback/headroom, `CS-26` `>150K`/unretired `[done]`, recurring audit/brief boilerplate incl. `unix_home_path`, slow mutates/`cli_timeout_retry`/multi-delta/probe GPU-rerun, wall-overrun, or teardown-abort churn, `CS-27`/`CS-28` misses, stalls/`429`/`systemd-oomd` host crashes/orphaned residue). Back up targets (`--backup-files`), auto-apply verified fixes immediately, verify `3x -I` parity + `aletheia audit-check --safety-scan` + `agy plugin validate --strict` (auto-`--rollback` on failure), advance `--watermark-file`, log the 4-part card to `cartography/KAIZEN_CHANGELOG.md`, and retire (`SOP-17`).
18. **Recursive Forward-Unlock Horizon Exploration (`SOP-22` / `CS-31`):** Auto-trigger depth-1/depth-2 `U-1..U-5` expansion (`tools/forward_unlock_explorer.py` over `S178`'s `OPERATOR_CARD_V1` graph + `SOP-16` heritage) on `PROMOTE_TO_STAGE2`/`VERIFIED` findings: **`U-1`** compositional multiply, **`U-2`** parameter-free invariant generalization, **`U-3`** $N^*$ crossover break, **`U-4`** reverse/dual `LOCK x KEY` unlock, **`U-5`** depth-2 expansion bounded by Stage-1 kill gates, pure-$\mathbb{Q}$ Smith `EV/cost` priority (`S177`), and Law-5 anti-smuggling (`cartography/UNLOCK_FRONTIER.md` / `UNLOCK_TREE.json`).
