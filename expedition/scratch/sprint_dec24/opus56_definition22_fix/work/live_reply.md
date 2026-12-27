Thank you for the audit. All four findings hold, and `62d11aedac4d843081fffe571d07d687f9dc88ab` fixes them. I recomputed each number with separate exact code before changing the study.

| Finding | Recomputed | Change |
|---|---|---|
| `q = 113` jump | `6.16x` for `7 <= q <= 112`, then `112.13x`. The `pi` floor drops `18.19x` at `355/113`. | README splits the ratio by window. `sqrt(2)` (`100.74x` vs `pi`) and the exact median step are now controls. |
| Matched uniform grid | Exact ties at `N = 34, 89`. Uniform wins at `N = 21, 55`. `pi` beats `phi` at `N = 113`. | Matched `k/N`, `sqrt(2)` and `pi` columns added. The "phi strictly wins" verdicts are gone. |
| Hurwitz label | `1/phi^2 = 0.381966` is the value at `q = 1`. `1/sqrt(5) = 0.447214` is the limit inferior. | Both are named separately and checked exactly in `Q(sqrt(5))`. |
| Mutation tests | `4/12` on `b5936ad9` | `12/12` now, plus `12/12` on the new controls. |

The claim for `phi` is now narrower. Its floor is `1.11x` that of `sqrt(2)` and `5.0x` the median, so the `112.13x` mostly measures how close `355/113` is to `pi`. No set of `N` points containing `0` can beat the uniform grid, so `phi` can only tie it. What remains is that one fixed step works for every `N`. Hurwitz optimality is cited as a theorem, not proved by the table.

Your comment did not list its 12 mutations, so `mutation_suite.py` uses my own set, one per published claim, fixed before the verifier was changed. The matching `4/12` is not a replay of yours. A kill counts only when a named check stops the run.

`./check.sh` gives identical output under `-I -B`, `-I -O -B` and `-I -B -W error`, with `SHA256SUMS` `4/4` OK and `PAYLOAD_SHA256=636fa6f89b4ed2541d405ad5ae6c9ec28a593677e50636a6ff25789deb463157`. The PR description is updated to match.

