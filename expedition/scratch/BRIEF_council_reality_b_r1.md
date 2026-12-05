# Brief: Blinded Tier-P1 R1 Audit — Wave-B Reality Spelunking (`R8..R13`) + Master Atlas

## Objective
Run an independent, adversarial **Blinded Tier-P1 Multi-Arch Council (R1)** on all Wave-B Reality Spelunking (`R8..R13`) artifacts and `cartography/REALITY_SPELUNKING_ATLAS.md` produced in `#6745` BEFORE merging any cards or claiming any `N1` theorem (`SOP-11`, `H4` 0-Claude, `$0`).

## Targets to Snapshot & Audit
Locate the exact files referenced in `#6745` (`cartography/REALITY_SPELUNKING_ATLAS.md`, `scratch/REALITY_SPELUNKING_WAVEB_DEC05.md`, `REALITY_WAVEB_DAG.json`, `REALITY_WAVEB_INTERPOSE.json`, `CARDS_REALITY_WAVEB_CANDIDATES.json`, `PREREG.json`, `verify_waveb_operator.py`, `STAGE1_RECEIPT.md`, and any sibling test/JSON files in that Wave-B directory — verify exact SHA prefixes `8920ee98`, `3d12a5bb`, `ee5102f6`, `5aca356c`, `8fe60d01`).
Stage a clean, read-only blinded snapshot in `$HOME/.cache/aletheia-snaps/reality_b_r1_audit/` (0 vendor/model/CLI names in audit prompts!), and delete + `rmdir` the snapshot before exit (`SNAP_GONE=1`).

## Blinded Panel (`H4` 0-Claude, Tier-P1, `$0` via `scripts/ext_worker_run.py`)
1. **Reviewer 1:** `hermes` -> `deepseek/deepseek-v4.1-flash-1017`
2. **Reviewer 2:** `vibe` -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only)
*(Follow `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` and `AGENTS.md` Rule 11 strictly; keep zero model/vendor/CLI names inside reviewer prompts!)*

## Adversarial Audit Checklist (Zero Mercy!)
1. **Planted Oracles / Tautologies / Degenerate Inputs (`T1..T9`):** Check whether ANY test (`R8` lesion, `R9` `S^T S=I_6`/SSH, `R10` `DZ+LZ` vs ES/cocktail, `R11` CET, `R12` Burgers/holonomy bifurcation `T4`, `R13` `mu=1` LP / Murray `r^3` / Katifori loop / `Al-Kashi` bracket `T5`) hides a planted oracle, `f(x)-f(x)=0` tautology, trivial identity map, unfair/crippled baseline, or silent fallback.
2. **Claimed `N1` Theorems (`T4` Critical Holonomy-Density Bifurcation & `T5` `Al-Kashi` Conductance Bracket):** Check exact algebra, hypotheses, domain of validity, counterexamples, and whether `N1` is genuinely justified vs `N0` known literature (Law 4!).
3. **Law-5 Anti-Smuggling & Card Integrity (`CARDS_REALITY_WAVEB_CANDIDATES.json`):** Check every card for fabricated status tags (`PROVED_LEAN`, `BLIND_15_SEED`, etc.), keyword-smuggled `cancels_locks`, overclaimed scope, or missing falsification criteria.
4. **R5 Negative Controls & Exact-$\mathbb{Q}$ AST Hygiene:** Verify ALL `16/16` R5 controls fire on real domain-valid corruptions on the real verifier (0 `require_ok(False)` self-throws, 0 early-masking bad params); verify 0 `float`/`Div`/`Pow`/`assert`/banned imports; check strict JSON & determinism.
5. **Host Verification Gates (run directly by coordinator-router, `$0`):**
   - `5x -I -B` determinism check on `verify_waveb_operator.py` -> confirm bit-exact SHA-256 matches `72283311` / `f52f33dd`!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan` on each target script, JSON, Atlas, and your audit report (1 path per call!).
   - Confirm `PYCACHE=0` and `0` mutations to target files or `cartography/*`.

## Deliverables
- Adjudicate every reviewer finding directly against host code/execution (promote real issues, refute false positives with line-level proof).
- Write structured audit report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_REALITY_WAVEB_R1_DEC05.md` and raw critiques to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_REALITY_WAVEB_R1_CRITIQUES.md`.
- Append concise verdict row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Delete snapshot (`SNAP_GONE=1`). In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` verdict (`PASS` or `REVISE_STAGE1`, exact `P0 | P1 | P2` counts, top findings, report path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
