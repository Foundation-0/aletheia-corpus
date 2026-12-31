# Final Polish (`OPUS-73C`): Close 1 P1 + 3 P2 Items From Delta Audit (`spin3-chirality-f2-homology`)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/AUDIT_OPUS73B_DELTA_VERDICT.md` (especially §3, lines 115–149) and apply the four exact surgical fixes to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/opus73_spin3_chirality_homology/`:

## The 4 Exact Fixes (ZERO Mathematical Theorems Withdrawn, ZERO Float/Assert/Leaks)
1. **P1 — Complete Prose-to-Computation Binding (`MANUSCRIPT.md:13–29` + `STUDY_REPORT.md:66`):**
   - In `verify_spin3_homology.py` (`theorem_statements`), template and verify **ALL 17 rows** of the manuscript overview (`MANUSCRIPT.md:13–29`), deriving the `l <= 4` computational cutoff directly from the checked couplings rather than leaving `M:16–19, 23, 25–28` on digest-only coverage!
   - Also template and verify the standalone quartic correction sentence at `STUDY_REPORT.md:66` directly from both computed quartic facts (`U - 3P` vs `U - 4P`).
   - Add explicit perturbations in `mutate_spin3_homology.py` for BOTH edits (`M:18` `l <= 4 -> l <= 5` AND `S:66` swapping `U - 3P` / `U - 4P`) requiring failure strictly at `theorem_statements` (BEFORE `reviewed_text` digest comparison!), AND add at least one of them to the fresh-write refusal suite (updating pinned exact perturbation & fresh-write counts cleanly!).
2. **P2 #2 — Odd-Sum Hypothesis in Manuscript Summary (`MANUSCRIPT.md:20`):**
   - Add `"odd"` to the repeated-degree vanishing summary at `MANUSCRIPT.md:20` and its matching template in `verify_spin3_homology.py:2550` (matching Theorem 7 at `M:131` and `S:15`, since even triple `{+-e_3}` gives `I_222 = -1,179,648 != 0`).
3. **P2 #3 — Top-Level Filesystem & Pre-Commit Failure-Path Guard (`run_r4.py`):**
   - Before replacing ANY seal in `--write`, verify the `R4_FAILURE.json` path is usable (not an existing directory or unwritable non-regular path — fail cleanly with exit 1 BEFORE modifying either seal if a directory occupies `R4_FAILURE.json`!).
   - Wrap top-level input-read (e.g., missing `MANUSCRIPT.md` raising `FileNotFoundError`), staging, and post-commit cleanup errors in structured failure handling so a missing input leaves seals untouched and writes `R4_FAILURE.json` cleanly, and any failure when `R4_FAILURE.json` is itself unusable reports a clear structured diagnostic to stdout/stderr without corrupting seals.
4. **P2 #4 — Theorem 8 Generic Orbit Cardinalities / Multiplicity Convention (`MANUSCRIPT.md:149–153` & `STUDY_REPORT.md`):**
   - Clarify `"generically"` (and state the multiplicity convention for the polynomial identities) for the `4`, `6`, and `12`-point families in Theorem 8 (`O(1,0,0)` has 2 distinct points, `d=0` axial extension has 5, `T(1,1,1)` has 4; polynomial identities hold with multiplicity). Update any matching bound template cleanly.

## Mandatory Cleanliness & Independent Verification
- ZERO private/project/vendor word lists in `run_r4.py` or any file inside `opus73_spin3_chirality_homology/` (only generic format checks; AST-folded clean!).
- Run:
  ```bash
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
  sha256sum -c SHA256SUMS.txt
  ```
- Also explicitly test both P2 #3 failure scenarios on a temporary copy under `/tmp/test_opus73c_fs/` (missing `MANUSCRIPT.md` -> writes `R4_FAILURE.json` + seals untouched; directory at `R4_FAILURE.json` -> exits 1 BEFORE touching either seal!), then delete `/tmp/test_opus73c_fs/` completely!
- Verify `PYCACHE=0` (`find . -name __pycache__ -o -name '*.pyc' | wc -l == 0`).

## Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/OPUS73C_POLISH_RECEIPT.md` (outside `opus73_spin3_chirality_homology/`) with item-by-item closure of all 4 findings, new pinned R4 counts, filesystem-guard test proof, and full `SHA256SUMS.txt`.
