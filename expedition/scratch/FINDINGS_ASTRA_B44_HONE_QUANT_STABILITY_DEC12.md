# Hone | Exact quantisation stability and mixing gaps | 12 December 2026

[PR #14](https://github.com/Moissanite-Labs/hone/pull/14) is open against main, one commit and mergeable.
Branch `feat/exact-quant-stability-cayley-gap` at `7c01a0c9a777c40d0c47298dc28c244736c9f6ff`.
Base `a52a8a5`. The 15 added files comprise the companion study and its path-filtered workflow.
Reviewed README, docs, Lean, site, workflows and all 10 open PRs before implementation.
No changed paths in common, including the scalar controls in #11 or the group register in #12.

## Results

* All three non-normal blocks passed the exact binary32 centre, four corners and endpoint-inclusive 16², 32² and 64² grids. All 16,128 grid evaluations were stable.
* Strict interior witnesses in units of 1/512 were (41,−57), (−49,41), (65,31) in dimensions 2–4 after 21, 22 and 22 C box visits. All have a negative Schur–Cohn minor.
* Decreasing k by 4/2²¹ certified ρ < 1−2⁻²⁴ on every closed box. This covers frozen weights. A two-step switching counterexample expands.
* The rational gate has folds at (x,h) = (±1/2,∓1/3) for g = 25/12. Three to two fractional bits can remove one of two attractors.
* At g = −1 the return equation is singular, while the fixed equation is regular. Both augmented systems isolate the thresholds. At g = −17/16 the attracting pair x = ±1/4 has return multipliers 225/289 and 1/4.
* Two-endpoint gap certificates beat Weyl, Cheeger and both single-endpoint controls. The coupled binary product attains 16, the Schreier cosets attain 6 and regular S₃ gives 27/5 against 6. Saturation and invalid upper caps are tested.
* The eight-register walk contracts disagreement by 3/7 and leaves synchronous blowup and oscillation intact. These are constructed blocks, without a trained-model claim.

## Verification

* `studies/exact-quant-stability-cayley-gap/check.sh` passed from the working tree and a clean archive of the pushed commit.
* 27 tests each under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. CPU only, no bytecode.
* Both strict C11 -O3 and -O1 ASan+UBSan builds passed with zero warnings or diagnostics. Python and C agreed on 217,512 bytes over 91 trees and 1,604 images.
* Archived run took 15.209 s. Maximum child RSS was 52,948 KiB and sampled tree peak was 81,404 KiB.
* Single-thread GCC 16.2 archive replay measured 135–154 million visits/s and 166–185 million scalar images/s, excluding trace output.
* Also verified 3,638 factored-polynomial classifications locally. Diff, public hygiene, relative links and bare-assert/float-literal checks passed.
* Hosted CI passed on the single `gh pr checks` read. [Study](https://github.com/Moissanite-Labs/hone/actions/runs/49044084751/job/150857132561) took 16 s and [Lean zero-axiom audit](https://github.com/Moissanite-Labs/hone/actions/runs/49044084730/job/150857132573) took 24 s.
* Remote head matches the local commit. Working tree clean.
