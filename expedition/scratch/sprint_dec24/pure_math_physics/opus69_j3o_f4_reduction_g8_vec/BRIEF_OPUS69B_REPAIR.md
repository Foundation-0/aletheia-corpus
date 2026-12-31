# Surgical Repair & Independent Verification Brief — F_4 81D->29D Reduction & Glennie G_8 Vector Supremum

## Working Directory & Scope
- CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus69_j3o_f4_reduction_g8_vec`
- Target files to inspect and repair:
  - `AUDIT_OPUS69_VERDICT.md` (independent blinded audit: `VERDICT: FAIL | P0: 6 | P1: 3 | P2: 10`)
  - `MANUSCRIPT.md`
  - `verify_f4_glennie_reduction.py`
  - `mutate_f4_glennie_reduction.py`
  - `run_r4.py`
  - `OPUS69_MATH0_523_REPORT.md`
  - `SHA256SUMS.txt` and `R4_RECEIPT.json` (regenerated via `run_r4.py --write`)

## Non-Negotiable Scientific Discipline (Verify Everything From First Principles)
1. Read `AUDIT_OPUS69_VERDICT.md` in full.
2. **NEVER trust any auditor claim, counterexample, or suggested replacement formula blindly.** Independently test and prove or disprove EVERY single item (`P0.1..P0.6`, `P1.1..P1.3`, `P2.1..P2.10`) using exact first-principles computation (`Fraction` / `int` / exact Jordan and Lie algebra) before modifying any theorem or code.
3. If any auditor claim or formula is incorrect or imprecise, produce an explicit exact counterexample and exact proof in `REPAIR_OPUS69B_RECEIPT.md`. For every confirmed defect, repair it cleanly, completely, and rigorously across `MANUSCRIPT.md`, `OPUS69_MATH0_523_REPORT.md`, `verify_f4_glennie_reduction.py`, `mutate_f4_glennie_reduction.py`, and `run_r4.py`.
4. All headline sharp constants (`8/81`, `4/27`, `2/27`, `8/9`, `8/27`, `2`), orbit classifications, universal Gram inequalities, and completeness of the 29D reduction were confirmed by the audit; preserve and strengthen their exact proofs and verification coverage.

## Required Repair Checklist
- **P0.1 (Double-eigenvalue stabilizer table & disjointness):** Independently test the auditor's real-block alignment counterexample (`(21, 3)` vs `(14, 0)`). Repair the stabilizer table and classification proof (splitting by the two spinor projections after block diagonalization and making the `v = 0` row strictly disjoint from the 1-slot/diagonal rows), AND add exact Lie-algebraic stabilizer dimension verification tests in `verify_f4_glennie_reduction.py` covering every single row/branch of the corrected table (including both `(21, 3)` and `(14, 0)` witnesses).
- **P0.2 (Rank-2 bound normalization):** Fix the missing norm-normalization hypothesis (require squared norms `2` or explicit scale factor `n_A^3 n_B^3 n_C^2`) and test both the normalized bound and an unscaled counterexample check in `verify_f4_glennie_reduction.py`.
- **P0.3 (Scalar locus `c = c_3`):** Restrict the `Spin(9)` stabilizer and smooth 9D normal bundle statement strictly to `c != c_3` (where `c = c_3` has full `F_4` stabilizer / singular collision locus), and state/prove the polynomial continuation to the scalar locus cleanly.
- **P0.4 (Wedge factoring vanishing condition):** Fix the false claim that factoring through the wedge forces vanishing at zero input (`F = 1` counterexample); state the exact hypothesis (positive `C`-degree or outer function vanishing at `0`).
- **P0.5 (Spin-label ambiguity / residual kernel):** Replace the false `"Without it, nothing does"` claim with the exact residual kernel calculation (explicitly accounting for `n - 3m = 1, 2` and what remains unfixed).
- **P0.6 (Common zeros of `Q_8` and `G_9`):** Fix the false `"No common zeros"` claim (simultaneously diagonal spin-1 triples are common zeros); state accurately that some zeros of `Q_8` satisfy `G_9 != 0` (and cite explicit witnesses for both common zeros and separating points).
- **P1.1 (`SU(3)` quotient uniqueness & continuous descent):** Add the full 2-sign division uniqueness proof and continuous descent through the closed `SU(3)` quotient.
- **P1.2 (Theorem 7 & parity rule zero polynomial):** Explicitly exclude the zero polynomial in Theorem 7 and the parity rule.
- **P1.3 (`n = m = 0` gradient case):** Separate `n = m = 0` (zero gradient) from `m >= 1` by polynomial continuation so no negative (`-2`) exponent occurs at `m = 0`.
- **P2.1..P2.10 (All 10 polish, coverage, CLI, citation, and hash items):**
  - `P2.1`: Explicit `U_{X,Y}` definition and exact scalar consistency with the verifier.
  - `P2.2`: Clarify allowed shears and singular Gram matrices.
  - `P2.3`: Clarify `SU(3)` bijection scope and `((d_1-d_2)/2, a_3)` notation.
  - `P2.4`: Fix radial coefficient, orbit-span wording, and `273` reference precision.
  - `P2.5`: Clarify product-obstruction gauge scope and Peirce norm.
  - `P2.6`: Clarify Hermitian plane perpendicular to `iK` and equality scope.
  - `P2.7`: **Close ALL 6 surviving fresh adversarial mutation classes** identified in the audit by strengthening exact checks in `verify_f4_glennie_reduction.py` (pinning argument permutations, distinct phases, transverse coordinates, all 6 unordered pairs, polynomial powers) AND adding matching targeted mutants in `mutate_f4_glennie_reduction.py` with strict group-local attribution (`0` survivors, `0` misattributed).
  - `P2.8`: Catch `ValueError` on invalid/non-ASCII `--jobs` values (such as `--jobs ²`) so the CLI exits cleanly with status code `2` and zero traceback; add a regression check verifying exit code `2`.
  - `P2.9`: Eliminate stale embedded SHA-256 hashes in `OPUS69_MATH0_523_REPORT.md` (reference `SHA256SUMS.txt` and `R4_RECEIPT.json` cleanly, or ensure every embedded hash of other files matches `SHA256SUMS.txt` with zero self-referential circularity).
  - `P2.10`: Cite Fox's earlier sharp sectional bound accurately and keep all novelty/priority claims rigorously provisional.

## R4, Resource, and Blinding Requirements
- Use at most `--jobs 4` when running `verify_f4_glennie_reduction.py`, `mutate_f4_glennie_reduction.py`, or `run_r4.py` so local CPU load stays moderate.
- Zero bare `assert` statements in any `.py` file (maintain strict `-I -B`, `-I -O -B`, and `-I -B -W error` parity).
- Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write` followed by `python3 -I -B run_r4.py --check` and `sha256sum -c SHA256SUMS.txt` (all must exit `0`).
- Verify `0` `__pycache__` directories or `.pyc` files exist anywhere in the directory.
- **Zero model/vendor/CLI name leaks:** Ensure NONE of `astra`, `codex`, `opus`, `claude`, `gemini`, `mistral`, `vibe`, `qwen`, `gpt-6`, `openai` appear anywhere inside `MANUSCRIPT.md`, `verify_f4_glennie_reduction.py`, `mutate_f4_glennie_reduction.py`, `run_r4.py`, or `R4_RECEIPT.json` (so the forthcoming blinded delta audit snapshot has `BLIND_LEAKS: 0`). Also avoid `/home/<user>` host paths inside `MANUSCRIPT.md` and `.py` files.

## Deliverable
Write `REPAIR_OPUS69B_RECEIPT.md` (`<= 120` lines) in the working directory summarizing:
1. An item-by-item table for all 19 findings (`P0.1..P0.6`, `P1.1..P1.3`, `P2.1..P2.10`) with independent verdict (`CONFIRMED_FIXED` or `AUDITOR_ERR_DISPROVED`), exact verification witness/proof, and exact `file:line` edits.
2. Exact final verifier check/item counts, mutation test kill counts (`killed/total`, `0` survivors, `0` misattributed, including the new mutants closing all 6 fresh mutation classes), CLI `--jobs ²` exit-2 test result, `run_r4.py --check` exit status, and exact `SHA256SUMS.txt` table.
