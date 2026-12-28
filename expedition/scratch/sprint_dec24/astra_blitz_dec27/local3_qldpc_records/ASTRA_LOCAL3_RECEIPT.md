# Eight exact CSS improvements | 27 December 2026

**N2 within the audited board, eight results.** Each code increases the maximum k at fixed caps on n and check weight w and a fixed distance floor d. The [QEC Challenge](https://qecchallenge.com/) snapshot contains 8,910 CSS entries. The [comparison](deliverable/results/board.txt) credits every listed distance, including upper bounds. Combining smaller entries gives the same prior maxima.

| Exact [[n,k,d]] | w | kd²/n | Prior k | Gain | Ranks X/Z | Max combined degree |
|---|---:|---:|---:|---:|---:|---:|
| [[116,8,11]] | 6 | 242/29 | 6 | +2 | 54/54 | 6 |
| [[118,10,10]] | 6 | 500/59 | 8 | +2 | 54/54 | 6 |
| [[138,12,11]] | 6 | 242/23 | 10 | +2 | 63/63 | 6 |
| [[120,12,11]] | 7 | 121/10 | 10 | +2 | 54/54 | 7 |
| [[152,16,11]] | 7 | 242/19 | 14 | +2 | 68/68 | 7 |
| [[94,26,7]] | 8 | 637/47 | 24 | +2 | 34/34 | 7 |
| [[96,16,9]] | 8 | 27/2 | 14 | +2 | 40/40 | 8 |
| [[158,44,9]] | 8 | 1782/79 | 34 | +10 | 57/57 | 6 |

All have dX = dZ = d and wX = wZ = w. Weight seven is a cap inside the weight-eight board. N0 covers the known parents. No N1 tie claim. Worldwide priority remains unverified. No submission was made.

## SOP-27 Why-Peel

Why shorten the parents? The direct group and lift sweeps yielded no strict gain. Why can k survive deletions? Each deleted column is zero on one side of every surviving row pair, preserving commutation. The rank sum falls by exactly the number of columns removed. Why test again? A longer logical can shrink past the target. Every child therefore gets a fresh search with all roots.

## Checks

- [C++](deliverable/results/cpp.txt) reproduced the matrices and 16 minimum witnesses. The 142 lower-weight exclusions visited 13,601,375 nodes. CPU only, at most two worker threads.
- [Python](deliverable/results/oracles.txt) passed both independent oracles under `-I -B`, `-I -O -B` and `-I -B -W error`. All six runs returned 0 with byte-identical results per oracle. The two methods checked 15,306,164 nodes and 14,951,187 prefixes respectively.
- [Lean 4.37.1](deliverable/results/lean.txt) checked 91 theorems with only `import Init`. Direct Lean, `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Astra` returned 0. Zero holes or added axioms. Audits list only propext, Classical.choice and Quot.sound. Lean checks the algebra, ranks, weights and witnesses. Exhaustive lower bounds run separately.
- The build peaked at 483,264 KiB child RSS. The final replay ran under a 480 MiB cgroup cap with a charged peak of 360,546,304 bytes. Replay RSS including shared mappings exceeded 500 MiB. Other host workloads temporarily reduced available memory below 10 GiB.
- [Prose checks](deliverable/results/prose.txt) passed all three documents with zero failures, warnings, home paths, internal IDs or model/vendor names. No build or Python caches remain. [SHA256SUMS](deliverable/SHA256SUMS) verified 53/53. Its own SHA-256 is `0dfa029a4c9458fbea49a826ad0b8c70a4930ed9f8e3fb326194502674947596`.
