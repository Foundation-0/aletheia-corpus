# Reshape & Ship Verified Memory Pillars PR to `Moissanite-Labs/weft` (LPI-321)

You are executing a clean, honest, zero-bloat reshape and PR for **`Moissanite-Labs/weft`** following:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/UNBOUNDED_WORK_TOPOLOGY.md` (reshape `weft` around clean `memory/fast_weights/` + `memory/py_gauge/` pillars alongside existing code without breaking any existing tests or links!)
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY for README updates, new module docs, and PR description!)

## Source Artifacts to Package Cleanly (Inspect First — ZERO Model Weights!)
1. **Pillar 1 — `memory/fast_weights/` (Streaming Ridge/RLS + Multi-Scale Decay Ablations):**
   - Source dirs:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1_ridge_rls/` (especially `PR_PLAN.md` if present, code, receipts, `SOP27_WHY_PEEL_STRIKE1_RIDGE_RLS.md`)
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike1b_ridge_repair/` (`SUMMARY_STRIKE1B_RIDGE_REPAIR.md`, `STAGE1B_VERDICT.json`, `SOP27_WHY_PEEL_STRIKE1B_RIDGE_REPAIR.md`, clean `.py` modules)
   - Key verified findings to preserve honestly (ZERO inflation!):
     - Multi-scale per-head decay `gamma_h = (0.25, 0.70, 0.96)` **keeping RoPE** reduced pure ridge from `3.171` to **`2.7470 BPB` mean** (`-0.424 BPB`, clearing `2.770` on 2/3 seeds), whereas removing RoPE regressed pure ridge (`+0.342` to `+0.545 BPB` isolated effect).
     - Correlated identifier recall (`cos=0.80`, 48 identifiers, queries `2049–4095`): Hybrid hit **`99.49%`** vs Window-512 `0.39%` and DeltaNet `0.86%` (`0.43%` on shuffled definitions).
     - Chunk-boundary `C=128` ridge cut latency `3.5x` at `L=8192` (`22.1 ms -> 6.27 ms`, `3.8x` faster than DeltaNet; still `1.55–1.77x` Flash due to Python chunk-loop launch overhead despite `~8x` fewer FLOPs).
     - Document both what passed (`G1b-3`, isolated `gamma`+RoPE win) and what failed (`G1b-1` combined NoPE arm, `G1b-2` 1/3 seeds on CPython, `G1b-4` latency target) with full transparency.
2. **Pillar 2 — `memory/py_gauge/` (Act 5 Confound Controls + Gauge-Safe L2 + Act 6 Pitman-Yor Gauge):**
   - Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike2_act6_pygauge/` (`SUMMARY_STRIKE2_ACT6_PYGAUGE.md`, `STAGE1_VERDICT.json`, `SOP27_WHY_PEEL_STRIKE2_PYGAUGE.md`, clean `.py` modules: `codec.py`, `gauge.py`, `experiment.py`, `receipts.py`, `report.py`, `verify.py` — EXCLUDE huge raw `logs.json` if >2 MB or corpus dumps; keep compact summary JSON receipts & `SHA256SUMS`!).
   - Key verified findings to preserve honestly (2 PASS / 2 FAIL overall, ZERO inflation!):
     - **Beyond-Window MTF Confound Control (PASS):** `+0.2396` English / `+0.3599` CPython BPB over stride-1 `Static_8192`; equal-byte unrelated-cache swap collapsed the sliding advantage (`-0.367 / -0.144 BPB`), decomposing `89.80%` English / `73.20%` CPython as genuine document-specific memory (`10.20% / 26.80%` generic prior).
     - **Gauge-Safe L2 (PASS):** Barrier translation `stream.translate({i: END for i in barriers(closed)})` before pair counting resolved the CPython sign flip in both scopes (`-0.0766 / -0.0332` -> `+0.0621 / +0.0217`, preserving English `+0.0929 / +0.0598`).
     - **Pitman-Yor Gauge (`PY-Gauge`, Gates 3 & 4 formal FAIL with exact decomposition):** Beat both full-document baselines across all length strata (`2.4145 / 1.9755` vs `Static_8192` `2.6965 / 2.4084` and `DocScope_MTF_L2` `2.4779 / 2.0787`; per-document paired `p = 8.94e-72` English and `p = 1.54e-28` CPython), while missing the CPython ceiling by `0.0045 BPB` (`1.9755` vs `1.971`), failing the 3-seed (`df=2`, `t_crit=31.60`) `p<0.001` gate, and showing an honest English cold-start T2 embedding-budget trade-off (`19.59%` tied `V=2048` vs `69.46%` `Static_8192`).

## Strict Engineering, Repo Hygiene & `apros` Rules
1. Clone `Moissanite-Labs/weft` freshly into `/tmp/weft_memory_pillars`, inspect its current tree, existing tests, CI workflows, and open PRs first! Do NOT break or delete any existing `weft` tests, modules, or workflows.
2. Create feature branch `feat/memory-pillars-fast-weights-py-gauge` from `main`.
3. Add clean `memory/fast_weights/` and `memory/py_gauge/` directories with:
   - Clean, self-contained Python code (`0` `/home/<user>` paths, `0` model weights `WEIGHTS=0`, `0` huge raw logs/corpora >1 MB, `0` `__pycache__`).
   - Fast CPU-only deterministic unit/oracle tests (prefix causality, barrier-safe L2 merge rejection, exact receipt cross-checks — run under `CUDA_VISIBLE_DEVICES=""` with 3-mode R4 parity `python3 -I -B`, `-I -O -B`, `-I -B -W error`!). Verify ALL pre-existing `weft` tests also pass!
   - Clear top-level `README.md` update + `memory/README.md` explaining the reshaped `memory/fast_weights/` and `memory/py_gauge/` structure cleanly.
4. **MANDATORY `apros` Gate:** Audit ALL new/modified Markdown (`README.md`, `memory/README.md`, module docs, and PR body) with `apros`! **ZERO** em dashes (`—`), **ZERO** internal IDs (`Strike *`, `Wave *`, `LPI-*`, `SOP-*`, `K-0*`, `AUDIT-*`, `EXP-*`, `G1b-*` internal jargon unless cleanly defined in-table as plain benchmark gates), **ZERO** `/home/<user>` paths, **ZERO** model/CLI/vendor names!
5. Push branch and open PR on `Moissanite-Labs/weft` (`gh pr create`), wait/check GitHub CI status, verify clean fresh-clone CPU test replay, and delete `/tmp/weft_memory_pillars` (+ replay dir) afterward.

## Deliverable
Write a concise `<=35`-line receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_WEFT_MEMORY_PILLARS_PR.md`
with: PR URL, branch & commit SHA, CI status, CPU test & 3-mode R4 verification counts, file count/size (`WEIGHTS=0`), and `apros` audit result.
