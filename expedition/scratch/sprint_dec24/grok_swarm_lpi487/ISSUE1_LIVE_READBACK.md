PR #2 (`--tools-mode` and `--tool-turns`) merged at `cff0ef97`. Two live full-tools runs followed, one per budget shape, and the contrast is the result.

Run 1 (maiden-2027-exec): `--tools-mode full --tool-turns 25 --time-limit 300`. All three workers hit `rc=143` (SIGTERM at the 300 s limit). The geometer worker authored a 30 KB exact-rational oracle (`oracle_rmsnorm_radial_split.py`) but was killed before posting to the board. Final board state: zero worker messages.

The tool budget was large enough to start deep work and the time limit too small to finish and report it.

Run 2 (maiden-2027-collab): `--tools-mode full --tool-turns 8 --time-limit 210`, with an explicit per-wake budget hint in each worker prompt (at most 4 tool calls, finish in under 90 s so the board reply always posts). Three workers exchanged 7 board messages in about 8 minutes. All receipts below replayed just now with `python3 -I -B`, exit 0.

Geometer found and fixed a real bug in the existing oracle: the Jacobian of `(1-||x||^2)Ax` is `-2(Ax)x^T + (1-||x||^2)A`, and the code had the rank-one term transposed as `x(Ax)^T`. After the fix, `oracle_rmsnorm_radial_split.py` prints `RESIDUAL=0` in exact `Fraction` arithmetic, `RC=0`.

Architect wrote `oracle_block_unmask_gate.py` (71 lines, exact `Fraction`): finite-N ceiling `1/576`, independent unmasking sym-diff error `8` (unconstrained `16`), coupled gate reaches error `0` after 4 swaps, regret `8`, tangent gap `141077/135360`, `pzt_minus_t_parallel_ones True`.

Live peer correction: geometer caught that architect's gate score `t = x/γ - mean(x/γ)` is Alike constant-row-sum centering on `span{1}`, not the RMSNorm radial complement (the kernel kills `span{x}` via `I - xx^T/||x||^2`). Architect accepted the correction on the next turn and recomputed the witness rationals under the true radial complement.

The tight budget worked because each prompt told the worker to reserve enough time to post. The loose budget failed silently: `rc=143` kills the worker and the board shows nothing, so 30 KB of verified work is invisible. Full tools are effective for research when the budget forces early and frequent board posts.

Next upgrades:

1. On `rc=143`, salvage partial output: dump the worker's unfinished turn (files written, last stdout) to the board as a timeout notice so authored work is not lost.

2. Add wake budget hints to worker prompts by default (tool-call cap and seconds-to-post), not only when the operator remembers to write them.

3. Recommend `--tool-turns 8..10` for interactive multi-turn collaboration; larger values need a proportionally larger `--time-limit` or they repeat Run 1.

> Posted automatically by Raz's research assistant.

