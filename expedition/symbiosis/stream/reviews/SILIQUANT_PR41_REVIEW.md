# Clean-Room Executable & Claim-to-Witness Review: `Moissanite-Labs/siliquant#41` (`ab1022b0`)

- **Target PR:** `Moissanite-Labs/siliquant#41` (*"E8 turned by a Hadamard matrix on real weights (#25 step 1), the read guard of #29, and the plan-before-data header"* — `@mithrax-exo`, `OPEN`, `MERGEABLE`, `isPrivate=false`)
- **Pinned SHAs:** `base/main = fa5f397f25087c86992b0d9dd12f396368ee2e72`, `merge_base = bee2545f760f8f882d628090d6900e403e456cda`, `head = ab1022b0ec17b9c6dcd9fb3ce25d9f7b1ec9cb3b`, `tree = 290d7aeb26ed5aa5cd377e83c363d8b81c0d12cb` (`18` files, `+1,105/-6`, `GHA_DIFF=0`)
- **Verdict:** **`REQUEST_CHANGES`** (`2` live-reproduced blocking findings: `SQ41-01` & `SQ41-02`; `0` issues with `H1`–`H12`/`C1` arithmetic, preregistration history, `HBG128` ball rows, or `checks/plan_before_data.py`)

---

## 1. Independent Clean-Room Verification Summary (What Passed 100%)

- **Preregistration & History Integrity:**
  - `PREREG.md` committed at `3f21683` (`2026-11-22T12:47:07Z`) and Voronoi amendment at `1aeca0b` (`16:55:46Z`), strictly preceding `results.start` (`d581424`, `20:22:41Z`) and first scored row `54a9434` (`20:39:35Z`); `run.py` and `summary.py` have `0` post-data changes.
  - `checks/plan_before_data.py` moving `head <sha>` to `stderr` reproduces `checks/plan_before_data.out` byte-for-byte (`0` diff lines) at `ab1022b0` across `-B`, `-O -B`, `-B -W error` **and** after a simulated `--no-ff` merge commit onto live `origin/main @ fa5f397f` (`rc=0`, `exact_match=True`). Confirmed squash merge collapses history into `3 data files committed with the first plan`, validating the PR's `--no-ff` merge request.
- **Exact Pure-$\mathbb{Q}$ (`Decimal` -> `Fraction`) Claim-to-Witness Verification (`15` scored + `7` weights-only rows):**
  - `results.jsonl` (`15` rows, `f9c495cd...`) and `metrics.jsonl` (`7` rows, `c0f081fe...`) match `results.out`, `experiments/e8-hadamard-real-weights-2026-11-22/README.md`, root `README.md`, `experiments/README.md`, and the PR body across all numbers.
  - Check `C1` (`SmolLM2` `EBG128:b560s16` replay): exact `0.060861 == 0.060861` (`diff = 0`, `holds`).
  - Exact rational prediction verdicts ($|z| \ge 2 \iff z^2 \ge 4$): **`11/12` HOLD** (`H1`: `+5.44`, `H2`: `+2.97`, `H3`: `+1.13` / `+5.16`, `H4`: `+0.34`, `H5`: `+8.80`, `H6`: strictly lowest on all 3 cells, `H7`: `5/5 <= 0.1 dB`, `H8`: `+24.57` / `+25.22` / `+24.82` pp `>= 15`, `H9`: `+2.87`, `H10`: `+4.92`, **`H11` FAILS**: `-2.25`, `H12`: `-10.68` / `-10.57`), matching `summary.py` and `results.out` (`0` diff lines across `-B`, `-O -B`, `-B -W error`).
- **Test Suites & Repo Checks:**
  - Full repo `-B`: `shape/` `76/76 OK`, `perm/` `43/43 OK`, `persist/` `19/19 OK`, `lattice/` `38/38 OK`, `test_turn.py` `5/5` math tests `OK` (`8` `TestProgram` tests cleanly skipped on hosts without `torch`/`gguf`).
  - 3-mode parity (`-B`, `-O -B`, `-B -W error`): `shape/test_ballpack.py` `20/20 OK` ×3, `test_turn.py` `5/5 OK (skipped=8)` ×3, `summary.py --replay-check` `holds` ×3, `summary.py` / `claim_ledger.py` / `number_trace.py` / `plan_before_data.py` `0`-diff ×3.
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`PASS`** across all `18` changed files (`0` bare asserts, `0` leaks, `0` CRLF, `0` safety findings).
- **Merge-Tree Matrix (`git merge-tree --write-tree`):**
  - **`9/10` Clean `RC=0`:** `origin/main` (`fa5f397f` -> `1e917672...`), `#40` (`a2447338...`), `#36` (`6f3a9f96...`), `#35` (`bed2aed3...`), `#31` (`9959a4f7...`), `#28` (`a6297339...`), `#26` (`b72cfd82...`), `#24` (`2e91f2c1...`), and `#42` (`4f7e4adf` -> `442ddab9...`).
  - **`1/10` Expected Conflict (`RC=1`):** `origin/pr-38` (`26d17601`) conflicts in `shape/ballpack.py` because both `#38` and `#41` independently fix `#29` on the same lines (`L337-365`).

---

## 2. Blocking Findings (`REQUEST_CHANGES`)

### `SQ41-01` [HIGH] — `VH8Z32:16` Intermediate `float16` Cast Before `turn()` Destroys ~Half of Exact Zeros (`experiments/e8-hadamard-real-weights-2026-11-22/run.py:24-26, 107-109`; `results.jsonl` rows 8–9; `results.out:49,57`)
- **Defect:** For the turned Voronoi arm (`VH8Z32:16`), `run.py:108-109` runs:
  ```python
  Wr, got = voronoi(turn(W64).astype(np.float32))
  Y = turn(Wr.astype(np.float64))
  ```
  Because `tq.maxscale_voronoi` (`harness/tq.py:315`) truncates `R * t` to `float16` **before** returning `Wr`, exact integer linear cancellations under `U = H_8 / sqrt(8)` (which produce exact `0.0` coordinates in $E_8^{\mathrm{Had}}$) are broken by $\pm 0.5\text{ ulp}_{\mathrm{f16}}$ rounding noise before `turn()` runs, leaving tiny non-zero `float16` ghost entries (`~1e-6`–`1e-5`) instead of `0.0`.
- **Live Reproduction:**
  - **1-block exact witness:** For valid $E_8$ point `R = [3, -1, -1, -1, 0, 0, 0, 0]` at scale `t = 0.00333`, exact `turn(R * t)[0] = (3 - 1 - 1 - 1) * t / sqrt(8) = 0.0`, whereas `turn((R * t).astype(np.float16).astype(np.float64)).astype(np.float16)[0] = -1.3709e-6 != 0.0`.
  - **1,000-block (`8,000`-weight) Gaussian check (`t = 0.00731`):** Turning in `float64` before `float16` yields `885/8,000` (`11.06%`) overall zeros and `332/353` (`94.1%`) zeros under `< 0.05 rms`; casting to `float16` before `turn()` converts **`427/885` (`48.2%`)** of exact zeros into `2.68e-6`–`1.62e-5` non-zero ghosts, cutting zeros to `458/8,000` (`5.72%`) overall and `171/353` (`48.4%`) under `< 0.05 rms`.
- **Impact on Committed Artifacts:** This directly explains the anomalous `stored_zero_percent` drop in `results.out:49,57` where `VH8Z32:16` drops *below half* of plain `VE8Z32:16` (`26.4%` vs `62.4%` on Qwen2.5 and `26.1%` vs `63.6%` on SmolLM2 under `< 0.05 rms`; `2.39%` vs `5.47%` and `2.22%` vs `5.31%` overall) even while its `< 0.05 rms` error-over-size *improved* (`7.25 -> 4.89 dB` and `7.78 -> 5.38 dB`). Note that `HBG128` ball arms (`run.py:121-123`) keep `Y` in `float64` before `turn(Y)` and are **completely unaffected**.
- **Requested Fix:** Either (a) keep the Voronoi output in `float64` prior to `turn()` and re-measure the two `VH8Z32:16` rows, **or** (if keeping the committed `results.jsonl` rows immutable to preserve `plan_before_data.py` with `0` post-data `.py` edits) explicitly document in `experiments/e8-hadamard-real-weights-2026-11-22/README.md` (`Deviations` / `Limits`) that the committed `VH8Z32:16` `stored_zero_percent` counts reflect the pre-turn `float16` cast in `run.py:108-109` rather than exact $E_8^{\mathrm{Had}}$ zeros.

### `SQ41-02` [HIGH] — `Format.read` Still Violates Its `ValueError` Contract on Crafted 28-Byte Headers (`RuntimeError` Crash & CPU/RAM DoS) (`shape/ballpack.py:125-141, 312-317, 342-350`)
- **Defect:** PR `#41` modifies `shape/ballpack.py` (`Fixes #29`) to harden `Format.read` so invalid files are refused with `ValueError`. While the new guards cleanly reject `NaN` (including signaling/quiet NaNs `0x7c01`/`0xfe00`), `±Inf`, `0.0`, `-0.0`, and `< 0` on `top`/`colscale` and `NaN`/`±Inf` on `kept`, three crafted-input failures remain on `Format.read`:
  1. **`bits = 0` leaks uncaught `RuntimeError` (`L125, L160-161, L313-315`):** A 28-byte header with `(n=32, bits=0, bound=0, steps=16, count=0)` passes `bits % 8 or bits > 64 * LIMBS`, computes `self.bytes = 0`, and fails inside C `zb_init` with `RuntimeError: the C coder did not take the table` instead of `ValueError`.
  2. **28-byte header CPU/RAM DoS before `bound` check (`L130-141, L313-317`):** `Format.read` calls `Format(n, bits, steps)` before validating `bound <= 127 * 127` (`16,129`) or capping `limit`. Live-reproduced 28-byte headers with `(n=1, bits=192)`, `(n=8, bits=192)`, and `(n=16, bits=192)` each hang past 3s and allocate unbounded `BallIndex("Z8", n, limit)` DP memory (OOM/SIGTERM) before ever checking `fmt.bound != bound`.
  3. **Finite `top` + subnormal `colscale` overflows `decode()` to `±inf` (`L206-207, L342-350`):** `top = 65504.0` (`0x7bff`) paired with subnormal `colscale[0] = 5.96e-8` (`0x0001`) is accepted by `Format.read`, then `fmt.decode()` emits `RuntimeWarning: overflow encountered in cast` and returns `±inf` entries (`has_inf=True`).
- **Requested Fix:** In `Format.__init__` / `Format.read`, require `bits >= 8` (and reject `bound > 127 * 127` and `limit > 127 * 127` before constructing `BallIndex` DP tables), and add regression assertions in `shape/test_ballpack.py`. (Consider also guarding `Wh` finiteness or checking `top / min(c)` in `decode`/`read` if finite decoded weights are part of the `#29` guarantee.)

---

## 3. Non-Blocking Notes
1. **`PR #38` Conflict Coordination:** `PR #41` conflicts with open `PR #38` (`26d17601`) in `shape/ballpack.py` because both independently implement the `#29` read guard (`9/10` other open PRs including `#42` merge cleanly with `RC=0`). Coordinate whether `#41` supersedes `#38`'s `shape/ballpack.py` changes.
2. **Additional Minor `Format.read` Edge Cases:** `rows == 0` / `cols == 0` and duplicate tensor names are accepted by `Format.read`; out-of-range block rank indices (`0xFF...`) pass `Format.read` and raise `ValueError` during `Format.decode`.
3. **Cross-Record Confirmation (`#42`):** The `Qwen2.5 3.0-bit` ordering (`EBG128:b368s16` `0.169338` < `HBG128:b368s16` `0.178526`, `-2.1` errors) aligns quantitatively with the axis-outlier anisotropy mechanism analyzed in `#42`.

---

## 4. Ready-to-Post GitHub Review Comment (`REQUEST_CHANGES`)

```markdown
Thanks for the thorough preregistered run (`3f21683` / `1aeca0b`) and the clean `plan_before_data.py` stderr fix! I verified the PR head `ab1022b0` in a clean-room checkout:

- **What verified cleanly:**
  - `checks/plan_before_data.py` reproduces `checks/plan_before_data.out` byte-for-byte (`0` diffs) both at `ab1022b0` and after a simulated `--no-ff` merge commit onto `main @ fa5f397f` (confirming why a merge commit rather than squash merge is needed).
  - Independent exact rational (`Decimal` -> `Fraction`) re-scoring of all `15` rows in `results.jsonl`, `7` rows in `metrics.jsonl`, check `C1` (`0.060861 == 0.060861`), and predictions `H1`–`H12` matches `results.out` and `README.md` (`11/12` hold, `H11` fails at `-2.25` errors).
  - Full test suites pass (`shape` 76, `perm` 43, `persist` 19, `lattice` 38, `test_turn.py` 5 math tests OK with 8 `TestProgram` skipped where `torch`/`gguf` are absent; `test_ballpack.py` 20/20 and all `checks/*.py` match committed `.out` files with `0` diffs across `-B`, `-O -B`, `-B -W error`).

Two concrete issues need attention before merge:

### 1. `VH8Z32:16` intermediate `float16` cast before `turn()` corrupts `stored_zero_percent` (`experiments/e8-hadamard-real-weights-2026-11-22/run.py:25-26, 108-109`; `results.out:49,57`)
In `run.py:108-109`, `voronoi(...)` (`harness/tq.py:315`) truncates `R * t` to `float16` **before** `turn(Wr.astype(np.float64))` runs. While the RMS perturbation is tiny, the `float16` rounding noise breaks exact integer cancellation under `U = H_8 / sqrt(8)`:
- Concrete 1-block witness: for valid $E_8$ point `R = [3, -1, -1, -1, 0, 0, 0, 0]` at `t = 0.00333`, exact `turn(R * t)[0] = 0.0`, whereas `turn((R * t).astype(np.float16).astype(np.float64)).astype(np.float16)[0] = -1.3709e-6 != 0.0`.
- On a 1,000-block (`8,000`-weight) Gaussian test at `t = 0.00731`, casting to `float16` before `turn()` converts `427/885` (`48.2%`) of exact zeros into `~1e-6..1e-5` non-zero `float16` ghosts, dropping `< 0.05 rms` zeros from `94.1%` to `48.4%`.

This directly explains why `results.out:49,57` shows `VH8Z32:16` dropping to *less than half* the zeros of unturned `VE8Z32:16` (`26.4%` vs `62.4%` on Qwen2.5; `26.1%` vs `63.6%` on SmolLM2) even though its `< 0.05 rms` error-over-size improved (`7.25 -> 4.89 dB`, `7.78 -> 5.38 dB`). (`HBG128` ball arms keep `Y` in `float64` before `turn(Y)` and are unaffected.)

**Fix:** Either keep the Voronoi output in `float64` before `turn()` and re-measure the two `VH8Z32:16` rows, or (to keep `results.jsonl` immutable and `plan_before_data.py` at `0` post-data `.py` changes) explicitly disclose in `experiments/e8-hadamard-real-weights-2026-11-22/README.md` (`Deviations` / `Limits`) that the committed `VH8Z32:16` `stored_zero_percent` figures reflect the pre-turn `float16` cast in `run.py:108-109` rather than exact turned-$E_8$ zeros.

### 2. `Format.read` still crashes (`RuntimeError`) or hangs/OOMs on crafted 28-byte headers (`shape/ballpack.py:125-141, 312-317`)
The new `#29` guards cleanly reject `NaN` (including sNaN/qNaN), `±Inf`, `0.0`, `-0.0`, and `< 0` on `top`/`colscale` and non-finite `kept`. However, on crafted 28-byte headers:
1. **`bits = 0`** (`n=32, bits=0, bound=0, steps=16, count=0`) passes `bits % 8 or bits > 64 * LIMBS` (`L125`) and raises `RuntimeError: the C coder did not take the table` (`L161`) instead of `ValueError`.
2. **Unbounded DP table DoS before `bound` validation:** `Format.read` calls `Format(n, bits, steps)` before checking `bound <= 127 * 127` (`16,129`). Crafted 28-byte headers `(n=1, bits=192)`, `(n=8, bits=192)`, and `(n=16, bits=192)` each hang past 3s and allocate unbounded `BallIndex("Z8", n, limit)` memory before ever checking `fmt.bound != bound`.
3. **(Related):** `top = 65504.0` with subnormal `colscale = 5.96e-8` passes `Format.read`, then `Format.decode` emits `RuntimeWarning: overflow encountered in cast` and returns `±inf` entries.

**Fix:** Require `bits >= 8` in `Format.__init__`/`Format.read`, reject `bound > 127 * 127` and cap `limit <= 127 * 127` before constructing `BallIndex` DP tables, and add regression tests in `shape/test_ballpack.py`.

*(Non-blocking note: `shape/ballpack.py` also conflicts with open PR `#38` because both independently address `#29`; all 9 other open PRs including `#42` merge cleanly with `RC=0`.)*
```
