Perform a blinded independent verification audit of the sealed deliverable at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401_hybrid_det_graph_layer/deliverable/` and write your structured verdict to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401_hybrid_det_graph_layer/AUDIT_FLASH_VERDICT.md`.

## Strict Audit Rules
- NEVER modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401_hybrid_det_graph_layer/deliverable/`.
- Copy the deliverable into an isolated SSD snapshot `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi401_hybrid_graph/pkg/` (NOT `/tmp`) and execute ALL builds, Lean replays, and Python checks ONLY inside that snapshot. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi401_hybrid_graph` completely before exiting.
- Set `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4` for all commands.
- Note on Python runtime: check if the scripts use pure Python stdlib or NumPy; if NumPy is needed, use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""`), otherwise standard `python3`. Document which interpreter was used.
- **CRITICAL SAFETY RULES:** NEVER run `leanchecker --help`! NEVER run `pkill` or `killall`!
- Keep verdict prose blinded (ZERO AI model, vendor, or CLI names).

## 7 Mandatory Checks
1. **Pre-Audit Checksums + Isolated Copy:** Run `(cd .../deliverable && sha256sum -c SHA256SUMS)` (must be `24/24 OK`), verify zero `.lake/`, `__pycache__/`, or `.pyc` files exist, and copy to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi401_hybrid_graph/pkg/`.
2. **Static Hygiene Scan:**
   - AST-check ALL `.py` files (`arms.py`, `check_modes.py`, `data.py`, `graph.py`, `sequence.py`, `stress.py`, `verify_exact_oracle.py`) for zero bare `assert` (`ast.Assert`).
   - Scan all 24 files in `pkg/` for forbidden leaks: `/home/`, personal usernames, internal shorthand (`V6`..`V13`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), em-dash (U+2014), or AI model/vendor/CLI names (`leanchecker` in `check.sh`/`lean_replay.txt` is an expected Lean tool reference).
3. **3-Mode Python Parity & Oracle Integrity:**
   - Inside `pkg/`, run `verify_exact_oracle.py` and `check_modes.py` (check `README.md` for exact replay commands!) across all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`): confirm exit 0, empty stderr, byte-identical stdout matching `oracle_replay.txt` / `mode_checks.json`, and verify `PREREGISTRATION.sha256` matches `PREREGISTRATION.json`!
   - Confirm parameter-count parity (`480` coefficients across all 8 arms) and frozen-upgrade weight immutability (exact SHA-256 check in code/results).
4. **Lean 4 Formal Verification (`Init`-Only + Fresh Kernel + Independent Axiom Audit):**
   - Inspect `pkg/lean/Highway.lean` and `pkg/lean/Audit.lean` to confirm `Init`-only (zero Mathlib) and ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
   - Run `pkg/lean/check.sh` once inside `pkg/lean/` (verify exit 0, zero warnings, `leanchecker --fresh` passes).
   - Write and run your OWN independent `#print axioms` audit script scanning EVERY `theorem` and `lemma` declared in `pkg/lean/Highway.lean` and `pkg/lean/Audit.lean`: confirm total declared == total checked (`45` or exact count), EVERY theorem uses ONLY standard axioms (`[propext, Classical.choice, Quot.sound]` or subset), zero `sorryAx`, zero custom axioms!
5. **Independent Zero-Shared-Code Statistical & Results Spot-Audit:**
   - Write a standalone Python script (importing NOTHING from `pkg/`) reading `results.json` and `stress.json` from scratch to independently verify:
     - All 32 headline cells in `FINDINGS.md` (`8 arms x 4 suites`: A /1024, B /1024, C /1152, D /1024) match `results.json` exactly;
     - All 8 primary two-sided exact binomial sign tests (16 paired seeds) and Holm-Bonferroni step-down adjusted p-values (`G1` B match `p=1`, split vs addition `14W/1L/1T -> p=1/512`; `G2` 5 primary controls each `16/16 -> p=1/4096`; `G3` 768/768 contradictions + 256/256 incomplete rejected, `0/1024` decoy false fires, win over blind routing `p=1/4096`);
     - Exploratory stress results in `stress.json` (`958` two-linear-rules+graph; consistent decoys `1024/1024` writes dropping accuracy to `523`).
6. **External Prose Gate (`--dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py pkg/README.md pkg/FINDINGS.md pkg/HYBRID_DETERMINISTIC_GRAPH_LAYER_REPORT.md --dupes --strict` (must be `0` failures, `0` warnings).
7. **Cleanup & Post-Audit Checksums:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi401_hybrid_graph` completely (`ls` confirms gone).
   - Re-run `(cd .../deliverable && sha256sum -c SHA256SUMS)` confirming `24/24 OK` and source untouched.

Write `AUDIT_FLASH_VERDICT.md` starting with `## VERDICT: PASS` or `## VERDICT: FAIL` (or `CONDITIONAL PASS`), a complete 7-row check table with exact counts/exit codes, spot-audit summary, and `## Pre-ship fixes` (`None.` if clean).
