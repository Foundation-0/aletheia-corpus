# Track S201 (`EXP-Q102a` + `BACKFILL-L3` Guard Fusion) — `aletheia/research_dag.py` & `aletheia research-verify` (CPU-Only)

## Mission
Build and rigorously verify a zero-dependency pure-stdlib upgrade for `Foundation-0/aletheia` in `$HOME/Projects/expedition/track-s201-research-dag/` unifying:
1. **`P244a` (`google-gemini/demolab` + `gemini-skills` + `gemini-fullstack-langgraph-quickstart` + `demolab#3` RTL):** Read `$HOME/Projects/expedition/scratch/PORTALS_P244_DEMOLAB_NVCLOCK.md` (`<=120L` slices) for the exact `EXP-Q102a` specification (`N1`, zero `N0` duplication over existing `P_CTW`/`R1-R7`/`epistemic_rag`).
2. **`BACKFILL-L3` (`pequalnp-proofs` audit guards from `$HOME/Projects/expedition/scratch/PORTALS_SOP10_BACKFILL_W22.md`):** Fuse `runner-strips` (forbid claiming pass when verification harness stripped core checks), `rejudge-from-main` (canonical baseline hash anchoring), and `outside-guard` (reject out-of-tree / symlink escape references).
3. **HARD RULES:** CPU-only (zero GPU/PyTorch/Claude), pure Python stdlib (`int`/`Fraction`/stdlib only — zero third-party deps), zero bare `assert`s on trust paths, zero `unix_home_path` leaks, zero edits to `frontier_portals.md`/`EXPERIMENTATION_QUEUE.md`/`AUDIT_LOG.md`.

## Exact Scope & Modules (`track-s201-research-dag/`)
1. `research_dag.py`:
   - Typed immutable specs for multi-branch deep-research DAGs: `SubTrackBudget` (`3..5` default fan-out, `<=12` step ceiling, configurable bounds rejected if invalid), `CitationSpan` (reverse-offset UTF-8 byte/char span anchored to primary document SHA-256 — explicitly rejects snippet-only numeric claims without primary hash & valid span!), `ConflictNode` (enforces explicit `Unresolved` conflict gates — never silent majority override), and `GapHandoff` (`STRAGGLER_CANCELLED` / `PARTIAL_BUDGET_EXHAUSTED` explicit structured gap preservation).
   - Pure-stdlib `verify_research_dag(manifest, primary_docs)` returning deterministic JSON + exact `Fraction` coverage ratios (no floats!) + `PASS`/`FAIL` gate reasons.
   - `check_rtl_bidi_safety(text_or_css)` (`demolab#3` bridge for `bayt-al-hikma` / Arabic+RTL Pages): detects unmatched BiDi directional isolates/overrides (`U+202A..U+202E`, `U+2066..U+2069`, trojan-source spoof risk) and missing `dir="rtl"` / logical CSS properties on RTL blocks.
   - `verify_proof_harness_integrity(...)` (`BACKFILL-L3` bridge): `runner-strips` check, `rejudge-from-main` baseline OID/SHA check, and `outside-guard` `O_NOFOLLOW` + canonical path containment check.
2. `test_research_dag.py` + `run_s201_check.py`:
   - Full R1–R5 test suite including **explicit R5 must-fail adversarial controls**: (a) snippet-only numeric claim without primary SHA-256 -> MUST FAIL, (b) silent dropped straggler without `GapHandoff` -> MUST FAIL, (c) unresolved primary contradiction marked `VERIFIED` -> MUST FAIL, (d) step-budget overflow (`>12`) -> MUST FAIL, (e) Trojan-Source BiDi override `U+202E` -> MUST FAIL, (f) `outside-guard` symlink/path traversal -> MUST FAIL, (g) `runner-strips` stripped-gate tamper -> MUST FAIL, (h) clean valid multi-branch DAG -> MUST PASS.
   - Verify `3x -I` execution parity (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical stdout/verdict SHA-256!
   - Verify `STAGE1_VERDICT.json` (`rederived == verdict` via `--check`) & `STAGE1_REPORT.md` + `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS (`0` findings)!
   - Also check integration point against `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` (read-only inspection — DO NOT mutate upstream repo yet; stage clean patch readiness report for external non-Claude audit first!).

## Handoff
Post a `<= 12`-line `@coordinator [done]` summary with verdict, R5 must-fail counts, `3x -I` SHA-256, `audit-check` PASS, and SHA-256s, AND call `swarm_wait` in the same final turn!
