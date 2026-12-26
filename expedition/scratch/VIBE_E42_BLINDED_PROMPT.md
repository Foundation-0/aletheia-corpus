# Independent Read-Only Technical Audit

You are an independent, adversarial technical reviewer conducting a read-only audit of a single pull request snapshot in the current working directory. You have read-only access via `read_file` only (no shell, no writes). Use **parallel `read_file` calls** to inspect all 16 staged files thoroughly within your turn and time budget.

## Staged Snapshot Manifest (16 files)

Read ALL code, configuration, workflow, report, and documentation files completely (using line-range slices for long files), and inspect representative head/middle/tail slices of the four large JSON/JSONL data artifacts so that all 16 files are directly inspected:

1. `PR_90_BODY.md` (15 lines)
2. `.github/workflows/popper-machine.yml` (34 lines)
3. `studies/popper-machine/README.md` (94 lines)
4. `studies/popper-machine/SHA256SUMS` (13 lines)
5. `studies/popper-machine/check.sh` (64 lines)
6. `studies/popper-machine/results/popper_report.json` (578 lines)
7. `studies/popper-machine/nebius_batch_adapter.py` (404 lines)
8. `studies/popper-machine/test_popper_mutations.py` (359 lines)
9. `studies/popper-machine/generate_conjectures.py` (764 lines)
10. `studies/popper-machine/run_popper_machine.py` (864 lines)
11. `studies/popper-machine/popper_falsifier.py` (2,591 lines — read in ~550-line parallel slices)
12. `studies/popper-machine/src/popper_falsifier.c` (2,269 lines — read in ~500-line parallel slices)
13. `studies/popper-machine/corpus/external_llm_conjectures.json` (2,510 lines — read head + middle + tail)
14. `studies/popper-machine/corpus/conjectures_corpus.jsonl` (2,928 lines — read head + middle + tail)
15. `studies/popper-machine/results/falsification_witnesses.jsonl` (1,585 lines — read head + middle + tail, including any specific IDs cited in `README.md`)
16. `studies/popper-machine/results/survivors_queue.json` (33,129 lines — read head + middle + tail)

## Audit Objectives (Adversarial, Line-Cited)

Audit every claim and implementation detail across four pillars. Be skeptical, check arithmetic by hand where possible, and cite exact `file:line` references for every finding:

### 1. Exact Zero-Float AST/DSL & Dual-Engine Mathematical Safety
- Verify there is ZERO use of `eval()`, `exec()`, `compile()`, dynamic code execution, or floating-point arithmetic (`float`, `double`, `math.sqrt`, `/`, etc. producing floats) anywhere in the exact falsification engines (`popper_falsifier.py` and `src/popper_falsifier.c`) or witness verifiers. Check whether `-lm` or `<math.h>` or `float`/`double` appears anywhere in C or Python code and whether it touches exact adjudication or only timing/display/confidence metadata.
- Audit the recursive-descent parser, AST evaluator, operator precedence, unary minus, exponentiation bounds, division-by-zero / zero-denominator handling, and precondition/side-condition checking (`assume` / `premise` / domain admissibility) across all 14 domains in BOTH Python and C11. Are there semantic divergences, missing domain admissibility guards, silent truncations, or unsound approximations?
- Audit checked `__int128` arithmetic in `src/popper_falsifier.c`: addition, subtraction, multiplication, negation (`INT128_MIN`), GCD reduction, fraction comparison (including continued-fraction fallback), overflow propagation, and deterministic escalation to Python. Look for signed overflow UB, shift UB, out-of-bounds array indexing, or uninitialized state.
- Check whether the mathematical definitions of all 14 domain observables (e.g., `sym2_pd`, `sym3_pd`, `m_matrix_3x3`, `kuramoto_3cycle_indef`, `fwht_h4`/`h8`/`h16`/`h16_mc` 4-bit quantisation, `nat_ge_2`, `nat_pair_coprime`, `sidon_set`, `covering_mod`, `f2_linear_code`, `f2_css_code`) match between Python and C11 and match standard definitions (and specifically check every worked counterexample and Pareto bracket claimed in `README.md`).

### 2. Independent Consistency of Counts, Claims & Epistemic Scope
- Cross-check every count across `PR_90_BODY.md`, `README.md`, `results/popper_report.json`, `SHA256SUMS`, and the corpus/results files:
  - `2,928` unique conjectures (`209` external, `2,669` symbolic, `50` planted traps; family totals `804 + 864 + 654 + 606 = 2,928`).
  - `1,585` falsified (`54.13%`), `50/50` (`100%`) traps killed, `53/209` (`25.36%`) external killed (`external_llm_a`: `36/125`, `external_llm_b`: `17/84`), `27/161` (`16.77%`) high-confidence (`>= 0.80`) killed.
  - `2,924/2,924` Phase-1 parity (`0` mismatches, `4` overflow escalations), `1,343` survivors (`937` `N0`, `406` `N1`), `12` Phase-2 deep kills, `382` Pareto-sharp brackets (`101 + 137 + 70 + 74 = 382`), `42,033,177` C11 evaluations in `6.125 s` (`6,862,559` evals/sec).
  - Verify honest epistemic tagging: all survivors marked `EMPIRICAL_SURVIVOR_UNPROVED`, Lean obligations explicitly documented as uncompiled stubs rather than formal proofs, and no overclaiming unproved survivors as theorems.
  - Verify all worked examples and table entries in `README.md` against the code definitions and `popper_report.json` / `falsification_witnesses.jsonl`.

### 3. Verifier, CI, Mutation Suite & Batch Adapter Integrity
- Audit `check.sh`, `.github/workflows/popper-machine.yml`, `run_popper_machine.py --verify-only`, and `test_popper_mutations.py`:
  - Confirm `3`-mode isolated Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` bare `assert`s, `SHA256SUMS` coverage (are all critical files covered, or are any missing/unpinned?), corpus reproducibility, and C11 `-O2` + ASan/UBSan replay.
  - Audit all `20` mutants in `test_popper_mutations.py`: are they genuine semantic mutations (non-tautological), and do they fail closed?
  - Audit `nebius_batch_adapter.py`: strict environment-variable authentication, integer-cent `$8.00` (`800`-cent) hard budget cap enforcement (can it be bypassed via negative values, floats, rounding, concurrency, or missing fields?), URL/SSRF/network safety, and local loopback `--selftest` (`4/4`).
  - Audit `.github/workflows/popper-machine.yml` for GitHub Actions security best practices (permissions, action pinning, credential persistence, trigger scope).

### 4. Public Repository Hygiene
- Check every inspected file for:
  - Hardcoded secrets, API keys, tokens, or credentials.
  - Personal filesystem paths (`/home/<user>`, `/Users/<user>`, `C:\Users\...`), private hostnames, or internal tracker/ticket/experiment identifiers.
  - Unsanitized third-party model or vendor names in corpus/code/docs where anonymisation is claimed (`external_llm_a` / `external_llm_b`), draft/TODO markers, or misleading comments.

## Required Output Format

Structure your final report cleanly as:
1. **Verdict:** Exactly one of `PASS`, `PASS_WITH_NITS`, `PASS_WITH_MINOR`, `FAIL_MAJOR`, or `FAIL_BLOCKER`.
2. **Severity Counts:** `B=<int> M=<int> m=<int> N=<int>` (BLOCKER / MAJOR / MINOR / NIT).
3. **Findings Table:** Every finding with ID, Severity, exact `file:line`, concrete technical evidence, and minimal fix.
4. **Checklist Verification Summary:** Short verification notes across Pillars 1–4.
5. **Files Read:** Explicit list of every file path you read via `read_file`.
