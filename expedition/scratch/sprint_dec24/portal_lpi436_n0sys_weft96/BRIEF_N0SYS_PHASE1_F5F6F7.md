# Strike O-2 (`C-01`): `n0sys` Phase 1 Fixtures (`F5/F6/F7`) & Exact Adjudication Verification Suite

You are building **Phase 1** of `n0sys` (Epistemic Verification Systems — extending the R4-sealed Phase 0 baseline without modifying Phase 0 in place) inside a clean new working directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_work/`

## Strict Non-Regression & Cleanliness Rules
1. **NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase0_work/`!** Copy its clean public files into `n0sys_phase1_work/` (EXCLUDING `docs/SOP27_CONSTRAINTS.md` and `.swarm_briefs/`, which contain internal tracking IDs — resolve `PHASE0_REPORT.md`'s coordinator note cleanly so `n0sys_phase1_work/` is 100% public-PR-ready!).
2. **100% Python stdlib only**, CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero `float`/`complex`, zero `/` true division (strict `fractions.Fraction` / `int` exact arithmetic), zero bare `assert` statements, zero `__pycache__`/`*.pyc` (`PYCACHE=0`).
3. **Zero internal IDs or host paths** anywhere inside `n0sys_phase1_work/` (no `LPI-*`, `SOP-*`, `ASTRA-*`, `OPUS-*`, `AUDIT-*`, `EXP-*`, `CS-*`, `K-*`, no `/home/<user>`, no model/vendor/CLI names, no em/en dashes in prose). Check with an AST-folded cleanliness scanner in `run_r4.py`!
4. **Zero Phase-0 regression:** Every single one of Phase 0's `65` checks (`F1..F4` + schema/closure/adjudication invariants) and `79` mutants MUST continue to pass with zero weakening!

## Exact Phase 1 Deliverables (Read Phase 0 `INTERFACE_CONTRACT.md`, `fixtures/known_answers.py`, `n0sys/`, and `PHASE0_REPORT.md` First!)
Add **three exact canonical JSON fixtures** + deterministic baseline comparison harness + independent zero-shared-code recomputation (`independent_checks.py`) + prose-bound `PHASE1_REPORT.md` & `README.md`:

1. **`fixtures/F5_singleton_vs_contested_72.json` (72-Chain Singleton vs. Contested Adjudication Benchmark):**
   - `72` claim chains built strictly on `n0sys` `schema_version "0.1.0"`:
     - `52` weak closure-valid singletons carrying exact rational confidence `{"num": 1, "den": 4}`,
     - `20` strong closure-valid singletons (e.g. `{"num": 3, "den": 4}` or `{"num": 7, "den": 8}`),
     - contested claim pairs (where an invalid competitor has exact rational score `{"num": 1, "den": 2}` and the valid winner has `{"num": 3, "den": 4}`),
     - revoked singletons carrying transitive `retracts` edges (must resolve to `status = "refuted"` regardless of raw score!).
   - Prove via exact deterministic evaluation harness:
     - Any single global rational threshold $\tau \in \mathbb{Q}$ achieves AT MOST `20/72` valid singletons whenever it correctly separates contested pairs (`72/72` contested -> `<= 20/72` singletons), OR fails contested pairs whenever it accepts the `52` weak singletons!
     - `n0sys`'s split protocol (`closure eligibility -> contested arbitration`) achieves **`72/72` on valid singletons AND `100%` on contested arbitration** while rejecting **100%** of transitively revoked singletons (`status = "refuted"`).
2. **`fixtures/F6_pairwise_impossibility_G1_G2.json` (Pairwise-Indistinguishability & 4-World Probe Impossibility Witness):**
   - Minimal 3-node / 2-edge pair `G1` (`A -> B` binding) vs `G2` (`A -> B` + `C retracts A`) carrying **byte-identical local pairwise feature tuples** `(src, dst, statement)` on edge `(A, B)`, yet **distinct `dependency_closure_hash`** and **opposite adjudication verdicts** (`verified` in `G1` vs `refuted` in `G2`).
   - Include the exact **4-world $\le 2$-probe impossibility witness**: across all 4 symmetric worlds with $\le 2$ local pairwise edge probes, any deterministic pairwise-only decision rule is bounded above by exact rational ceiling `<= 1/4` (or exact proved upper bound across the 4 worlds — derive and verify exhaustively over ALL deterministic 2-probe decision trees with exact `Fraction`!).
   - **Kill Gate:** If ANY pairwise-only classifier separates `G1` from `G2` using only local `(src, dst, statement)` features, FAIL loudly!
3. **`fixtures/F7_threshold_impossibility_quarter_half_threequarters.json` (`1/4 < 1/2 < 3/4` Exact Non-Separability Witness):**
   - Three claim nodes with exact rational scores:
     - `1/4` = valid singleton,
     - `1/2` = invalid contested competitor,
     - `3/4` = valid contested winner.
   - Exhaustive exact rational-cutoff sweep across every interval partition induced by `{1/4, 1/2, 3/4}` (`< 1/4`, `= 1/4`, `(1/4, 1/2)`, `= 1/2`, `(1/2, 3/4)`, `= 3/4`, `> 3/4`) proves **`0` single global thresholds** achieve `3/3` accuracy (both `<` and `<=` conventions!), whereas split global closure+arbitration achieves exact **`3/3`**.
4. **Anti-Self-Seal R4 Verification Suite (Built In From Day 0!):**
   - `independent_checks.py` (zero imports from `n0sys/` or `fixtures/known_answers.py`!) independently parsing `F5/F6/F7` raw JSON and re-deriving every claimed count (`52`, `20`, `72`, `1/4`, `1/2`, `3/4`, `0` separating thresholds, byte-identical `(src, dst, statement)` on `G1` vs `G2`, distinct closure hashes, exhaustive 4-world probe ceiling).
   - `PHASE1_REPORT.md` & `README.md` with prose-bound exact numbers/table verification (editing any bound claim or formula in `PHASE1_REPORT.md` fails BOTH `--check` AND a fresh `--write`!).
   - `run_r4.py --write --jobs 2` AND `run_r4.py --check --jobs 2`:
     - All 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout,
     - Full Phase 0 (`>= 65` checks, `>= 79` mutants) + Phase 1 (`F5/F6/F7` checks + source-logic mutants + fresh-write refusal tests on false bundles!), `0` survivors, `0` misattributions, `0` exception-only,
     - AST-folded cleanliness check across ALL tracked files (`0` internal IDs, `0` home paths, `0` bare `assert`, `0` `float`/`complex`, `0` `/` true division in core/verifier),
     - `sha256sum -c SHA256SUMS.txt` 100% OK, `PYCACHE=0`.

## Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/N0SYS_PHASE1_RECEIPT.md` (outside `n0sys_phase1_work/`) containing exact R4 counts, Phase 0 non-regression proof, `F5/F6/F7` exact verified numbers & kill-gate results, cleanliness check, and full `SHA256SUMS.txt`.
