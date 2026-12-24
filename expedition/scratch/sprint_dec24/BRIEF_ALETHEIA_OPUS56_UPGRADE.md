# Brief: `Opus 5.6` Deep Systems Pass — Improve, Optimize, Upgrade & Evolve the Aletheia System (`LPI-318`)

**Scope:** Systems Engineering & Research Infrastructure (`--scope systems`, ZERO ML/RL/neural training — 100% H4 compliant).
**Directive (PI):** "i want an opus5.6 pass on the aletheia system - improve, optimize, upgrade, evolve, it."

## 1. System Footprint to Audit (Read Before Editing!)
1. **Aletheia Plugin:** `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/`
   - `scripts/` (`ext_worker_run.py`, `host_resource_guard.py`, `kaizen_mechanical_sync.py`, `epistemic_health_check.py`, `reanchor_receipt.py`, `post_compaction_reanchor.py`, `crystal_formula_check.py`, `kaizen_session_scanner.py`, `select_pareto_model.py`, `worker_profile_loader.py`, etc.)
   - `hooks/` (all 6 hooks + hook tests!)
   - `tests/` (note: earlier run showed 8/9 test files pass, with `test_breakthrough_autopeel.py` failing 1/20 `test_surprise_baseline` due to a stale hardcoded `2026-12-19` fixture!)
   - `profiles/` & `plugin.json`
2. **Aletheia Velocity Engine (`aletheia` CLI):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine/` (and `[REDACTED_SECRET:unix_home_path]/.local/bin/aletheia`)
3. **Interposition & Knowledge Engines:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/caelis_interpose.py`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/forward_unlock_explorer.py`
4. **Today's Own Breakthrough Ready to Fold Into Aletheia:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/braid_schur_eig/SCHUR_EIG_BRAID_TREATISE.md` & `verify_schur_eig_braid.py` (`O(d^2)` **Answer-Directed Schur-EIG** cost-normalized experiment/probe gate router `argmax_j (1/(2 c_j)) log(1 + S_t(a_j))` with asymmetric noise-misspecification self-shielding!).

## 2. Hard Safety & Coordination Boundaries (CRITICAL!)
- **BACKUP FIRST:** Before modifying ANY file, copy originals to `$HOME/.cache/aletheia-kaizen/backups/lpi318-opus56-evolution/`.
- **DO NOT EDIT `rules/AGENTS.md`:** It is currently at `23,994 B` (`6 B` headroom under the `< 24,000 B` hard ceiling). Leave `AGENTS.md` untouched (or only edit if strictly reducing bytes!).
- **COORDINATE WITH SIBLING `LPI-316`:** A fast sibling worker is currently switching `hermes` from `openrouter` to `nous` portal in `data/model_pareto_db.json`, `select_pareto_model.py`, and the `hermes` block of `ext_worker_run.py`. Wait a moment or check `HERMES_NOUS_MIGRATION_RECEIPT.md` before touching those specific files (or avoid clobbering any Nous edits — check `git diff` / mtime before editing `ext_worker_run.py`!).
- **ZERO ML / ZERO GPU:** Pure Python/systems engineering only.
- **ZERO regressions:** Every change MUST pass:
  1. `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"` (`RC=0`, `0` errors, `0` warnings)
  2. ALL plugin test suites (`9/9` test files, `100%` PASS!)
  3. 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s in modified/new production scripts, `0` `__pycache__` left behind)
  4. `aletheia diagnose` (`HEALTHY`, `100.0`) + `reanchor_receipt.py` (`RC=0`) + `kaizen_mechanical_sync.py --self-test` (`RC=0`).

## 3. Mission: 4 Concrete Pillars of Improvement, Optimization, Upgrade & Evolution
Think like a principal systems architect + epistemic research engineer (NOT a cosmetic linter!):

### Pillar 1 — Fix Real Bugs, Flakes & Failure Modes
- Audit all `tests/` and scripts: fix `test_breakthrough_autopeel.py` (`test_surprise_baseline` hardcoded date vs relative clock, AND check whether `breakthrough_autopeel` itself has any date/clock/false-positive bugs!).
- Audit `host_resource_guard.py` + `ext_worker_run.py` for real race conditions, stale locks, zombie subprocess leaks, timeout cleanup, or K-06 admission edge cases (e.g., notice `pool_cap` dropped from `8` to `2` during local GPU runs; check if remote cloud-only commands or lightweight non-GPU CLIs were needlessly stalled or if lock cleanup is airtight!).
- Audit `hooks/` for latency overhead on every tool call (each hook fires on EVERY coordinator/worker turn — shaving 50–200ms per hook saves minutes per session!).

### Pillar 2 — Optimize Hot Paths (Measure Before & After!)
- Benchmark wall-clock latency of:
  - `reanchor_receipt.py`
  - `epistemic_health_check.py`
  - `aletheia diagnose`
  - `kaizen_mechanical_sync.py --skip-corpus` (delta scan + WebIdx + RAG rebuild + GitHub check)
  - `portal_ingest_interpose.py`
- Eliminate real `O(N)` filesystem scans, repeated JSON/SQLite full-table rebuilds, redundant subprocess calls, or uncached walks — just like your `93.5x` win on `compile_aletheia_corpus.py`! Report exact before/after timings!

### Pillar 3 — Upgrade & Evolve Aletheia's Research Intelligence (New Verified Capabilities!)
Pick the **2–3 highest-leverage, genuinely transformative new capabilities** and build + unit-test them cleanly (exact `Fraction` / deterministic stdlib, zero heavy deps):
1. **Answer-Directed Schur-EIG Experiment & Gate Router (`scripts/schur_eig_router.py` or integrated into `aletheia` CLI!):**
   - Implement the exact `O(d^2)` sequential Woodbury-Schur `D_s`-optimal active probe & experiment-gate selector (`SEIG-1..5` from `braid_schur_eig/`) directly as a working CLI tool (`python3 -I -B .../schur_eig_router.py --self-test` + JSON input/output for ranking candidate experiments/ablations/probes by cost-normalized answer-directed information gain `(1/(2 c_j)) log(1 + S_t(a_j))`, enforcing asymmetric low-`hat_sigma^2` self-shielding so it NEVER gets hijacked by nuisance variance!).
2. **Self-Healing / Zero-Friction Verification & Telemetry Upgrade:**
   - Look at what actually breaks or slows down real multi-agent research runs in this repo (check `KAIZEN_CHANGELOG.md`, `hooks/`, `ext_worker_run.py`, `epistemic_health_check.py`, `aletheia` CLI) and ship 1–2 high-leverage architectural upgrades (e.g., incremental WebIdx/RAG update instead of full rebuild on every sync, unified fast `aletheia health` / hook profiler, automatic stale-lock reaper, or stronger claim-to-witness ledger verifier!).

### Pillar 4 — Next-Horizon Architectural Evolution Proposal (`ALETHEIA_EVOLUTION_REPORT.md`)
Write a brutally honest, concrete engineering report (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ALETHEIA_EVOLUTION_REPORT.md`) covering:
1. **Measured Before/After Upgrades Shipped Today** (exact files, SHA-256s, benchmark timings, test results `9/9`, `agy plugin validate --strict`).
2. **Top Structural Bottlenecks Still Remaining** (exact `file:line`, why they limit research throughput or epistemic rigor).
3. **3 Bold Next-Generation Architecture Evolutions** for Raz to approve next (e.g., moving from text-file ledgers to transactional SQLite + content-addressed proof/artifact DAG, automated counterfactual falsification loops powered by Schur-EIG, continuous online calibration of external peer routing from real outcome telemetry, etc.) — concrete, honest, zero buzzwords!

## 4. Deliverable Receipt
Write a `<=35L` executive receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_ALETHEIA_OPUS56_UPGRADE.md`
with exact upgraded files + SHA-256s, before/after latency table, test suite pass counts (`9/9` + new tests), `agy plugin validate --strict` RC, backup location, and top 3 architectural next steps.
