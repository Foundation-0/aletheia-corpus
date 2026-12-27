# NANO SHIP RECEIPT: LPI393 avian continuum latency study

## PR

* URL: https://github.com/Moissanite-Labs/weft-loom/pull/62
* Number: 62
* Repo: Moissanite-Labs/weft-loom (base: main)
* Branch: study/avian-continuum-latency-compute
* Commit SHA: ac08ec7a4a40ac25e342c15e980b0bd0ab221b80
* Title: Add avian minimal-latency continuum and compute operator study
* Target directory: studies/avian-continuum-latency-compute/
* File count: 11 files (7 at the top level of the study directory, 4 under lean/)

Files shipped:

* AVIAN_CONTINUUM_REPORT.md (renamed from AVIAN_CONTINUUM_WHY_PEEL_REPORT.md)
* FINDINGS.md (reference updated to the new report name)
* README.md (new, plain-spoken scope and reproduction commands)
* SHA256SUMS (regenerated, covers all 10 other files, sorted LC_ALL=C)
* lean/AvianContinuumLatency.lean
* lean/lake-manifest.json
* lean/lakefile.lean
* lean/lean-toolchain
* results.json
* run_benchmarks.py
* verify_exact_oracle.py

## Pre-ship fix applied

* Renamed AVIAN_CONTINUUM_WHY_PEEL_REPORT.md to AVIAN_CONTINUUM_REPORT.md inside the clean clone at /tmp/ship_lpi393_avian (deliverable source was never edited).
* Updated the report reference in FINDINGS.md.
* Added README.md.
* Regenerated SHA256SUMS over every file in the directory except itself.

## Verification results (all run inside the clean clone before commit)

* sha256sum -c SHA256SUMS: all 10 files OK, exit 0.
* Bare assert scan on *.py (rg '^\s*assert\b'): 0 hits.
* Forbidden string scan (/home/, shahid, LPI-, SOP-, Track S, CS-, EXP-Q, AUDIT-, WHY_PEEL): 0 hits.
* Em-dash scan (U+2014) across all files: 0 hits.
* 3-mode Python parity with CUDA_VISIBLE_DEVICES="" and PYTHONDONTWRITEBYTECODE=1, interpreter with NumPy 2.5.5 / SciPy 1.18.1 / PyTorch 2.15.0:
  * python3 -I -B verify_exact_oracle.py: exit 0
  * python3 -I -O -B verify_exact_oracle.py: exit 0
  * python3 -I -B -W error verify_exact_oracle.py: exit 0
  * stdout byte-identical across all three modes: "PASS exact algebra, counterexamples, numerical residuals, gradients, result integrity and Holm"; stderr empty in all modes.
* apros gate (verify_apros_gate.py --dupes --strict) on shipped markdown:
  * README.md: PASS, 0 failures, 0 warnings
  * FINDINGS.md: PASS, 0 failures, 0 warnings
  * AVIAN_CONTINUUM_REPORT.md: PASS, 0 failures, 0 warnings

## PR body gates

* Local draft /tmp/pr_body_lpi393_avian.md: PASS, 0 failures, 0 warnings (after splitting one list to clear a paragraph-length warning).
* Live read-back (gh pr view 62 --json body): PASS, 0 failures, 0 warnings; content identical to the local draft except a trailing newline added by GitHub; exactly one "Automated posting by agentic team with human oversight." line present.

## CI checks (gh pr checks 62)

All 8 checks pass:

* Analyze (actions): pass, 41s
* Analyze (c-cpp): pass, 38s
* Analyze (javascript-typescript): pass, 42s
* Analyze (python): pass, 1m4s
* CodeQL: pass, 3s
* audit-ledger-tooling: pass, 6s
* indexes: pass, 10s
* siliconcordat-cut-bundle: pass, 15s

## Cleanup

* /tmp/ship_lpi393_avian removed.
* /tmp/pr_body_lpi393_avian.md removed.
* /tmp/live_pr_body_lpi393_avian.md removed.
* Temporary 3-mode output files removed.
* Confirmed absent after cleanup.

## Notes

* The deliverable source directory was not modified; all edits happened in the clean clone.
* No pkill/killall and no leanchecker --help were run.
* Lean file stats: 29 theorems, zero sorry, zero custom axioms, toolchain leanprover/lean4:v4.37.1 (build not re-run in this session; fresh replay was recorded in the deliverable).
