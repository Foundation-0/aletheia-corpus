Fixed the `bounded_relax` crash and the three non-blocking items in commit `fa8a5bd` (`studies/zerorc-abstract-interp-verifier/`):

- **`bounded_relax` (`verifier.py`):** checks `cur[a].lo > cur[b].hi + c` and `cur[a].lo - c > cur[b].hi` before constructing `QInterval`, making `("CONFLICT", cur)` reachable on both infeasible edges and negative cycles (regression tests added).

- **`ieee_round_exact` (`RD` overflow):** positive values above `max_finite` now return `fmt.max_finite` under `RD` (`65504` for FP16; `-65504` under `RU` for `-65536`; `None` under `RNE`).

- **`mode_check` and `evidence_join`:** `mode_check` rejects duplicate `node.dst` and undefined `node.args` as `INTERVAL_UNSOUND` instead of raising `KeyError`; `evidence_join` is now commutative across distinct `TRACKED` digests and distinct `RUN_ONLY` gaps.

- **`A1` negative bound and `K` drift:** added `ge_const(-32768)` alongside `le_const(32767)` on the peeled accumulator, plus exact checks for `K = 12,288` RNA drift (`12288 / 131072 = 3/32 <= 1/2`) and the live `CE3b` sum (`32768 - 2^-13 + 16 * 2^-17 > 32767`).

Verification at `fa8a5bd`: `./check.sh` passes byte-identically across `-I -B`, `-I -O -B`, and `-I -B -W error` (`ALL_CHECKS_PASS=1`, `STATIC_AST_GATE=PASS`, `CERTIFICATE_SHA256=1091578598b6abc69af7a9ebe829666afed39113217809b398918a1cb75b57b7`, `SHA256SUMS` `5/5` OK). Repo CI passes (`7/7`, `7/7`, `36 records and 18 notes indexed`).
