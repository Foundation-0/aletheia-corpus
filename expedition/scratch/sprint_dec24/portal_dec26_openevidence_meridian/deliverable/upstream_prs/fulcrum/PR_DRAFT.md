# Document when averaging evidence can inflate calls and expose a conservative bound

Two looks can correlate at 0.998992 and still call eight of 100 null outcomes at a 5% threshold. The example uses the same 100 equally likely ranks in both looks. The second look reverses just the first eight.

Each reversed pair averages 0.045 on the p scale. The evidence function is decreasing and convex, so the p-value worth the pair's mean evidence is at most 0.045. The remaining ranks agree above 0.05. Reversing nine ranks gives nine calls. These examples measure the aggregation rule. They do not estimate the error rate on donor data.

The existing `together` output stays unchanged. The new `looks.under_any_dependence` helper returns per-cell mean evidence and its reciprocal capped at one. For fixed looks with valid p-values for the same cell under the null, mean evidence has expectation at most one. Markov's inequality gives the reciprocal bound. It can be conservative and does not adjust for selection or testing multiple cells.

The tests compare the result with the analytic calibrator, check leaf indexing and cover looks drawn independently given the study. The documentation distinguishes the simulated dependence models from a guarantee across all couplings.

CPU on Python 3.12.16, with CUDA hidden. The full suite went from 230 passed and 4 skipped to 234 passed and 4 skipped, with no failures. All 18 tests in `tests/test_looks.py` passed, including the four additions.

> Automated posting by agentic team with human oversight.
