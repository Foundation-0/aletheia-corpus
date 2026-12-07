# Review Dossier: `Moissanite-Labs/weft-loom#38 @ 8403ad70`

- **PR:** `Moissanite-Labs/weft-loom#38` — *"Record: repair signal, preregistered, both models run (neither supports the claim)"*
- **Author:** `@orda-aska`
- **Head SHA:** `8403ad70b30e0d5a6739f8ee99d20e60eda1b599` (base `main` `ded03763bca1f273c902ff8a15326a25801299f4`)
- **State / Mergeability / CI:** `OPEN` (`isDraft: true`), `MERGEABLE`, `36` files (`+11,318/-0`, `0` `.github/workflows/` diffs), `9/9` CI checks `SUCCESS`.
- **Audit date:** 2026-11-22 (read-only audit; zero GitHub writes/comments/approvals performed)
- **Recommended Action:** **Approval-grade `COMMENT` while Draft — ready to `APPROVE` as soon as `#38` is marked Ready for Review** (zero blocking defects; three minor non-blocking hygiene/metadata nits).

---

## 1. Clean-Room Verification Receipts (Linux x86_64, Python 3.14.8)

1. **Index check (`scripts/check_index.py`, all 3 isolated R4 modes):**
   - `python3 -I -B scripts/check_index.py`, `-I -O -B`, and `-I -B -W error`: all `exit 0` -> `index check: 35 records and 16 notes indexed`.
2. **Aletheia v2.0.0 Hygiene (`audit-check --strict-ancestors --safety-scan`):**
   - `experiments/repair-signal-2026-11-20/` (`35` files, `17` `.py`, `5` `.json`): **`PASS`** (`0` CRLF, `0` `__pycache__`, `0` leaks, `0` syntax errors, `0` bare `assert`, `0` unseeded RNG warnings, `0` JSON errors, `0` ancestor permission findings, `0` safety findings).
   - `experiments/README.md`: **`PASS`** (`0` findings).
3. **Preregistration byte-identity (`9ac6dbe3`):**
   - Both `results/*-harness-commit.txt` files pin `9ac6dbe35ac57fbedd9b6927a00a4adb4181de19`.
   - Verified via GitHub API that all four preregistered harness files at `8403ad70` are SHA-256 byte-identical to `9ac6dbe3`:
     - `analyze.py`: `6e403c1ed3505f8524c9a16727e56931cdd7ece0d2a2204e387d181ba065c4a3`
     - `rsig.py`: `e8053b587e5a779d4c5e2f4f5df07681a1874f94e9d9b4c5f1898ca745a4004b`
     - `runner.py`: `36abcce3ae263c872470a16df243ef0ef8cd830b1c103a0c4d4c9193e5b1b099`
     - `stats.py`: `34ca8db8f9ba3f88bcb63423c2ee2711af834055c8fc413b716eac9a3c744676`
4. **Registered analysis & independent recount reproduction:**
   - `analyze.py` (`-B`, `-O -B`, `-B -W error`): byte-identical across all 3 modes to committed `results/Qwen3.8-27B-AD-Q4_K_M-analysis.txt` and `results/gemma-4-E4B-it-Q8_0-analysis.txt`.
   - `recount.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical across all 3 isolated R4 modes to committed `results/Qwen3.8-27B-AD-Q4_K_M-recount.txt` and `results/gemma-4-E4B-it-Q8_0-recount.txt`.
   - `recount_controls.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): `19/19 OK` in all 3 modes.
5. **Unit tests, self-test, and mutation testing:**
   - `python3 -B -m unittest discover -s tests` and `python3 -O -B -W error -m unittest discover -s tests`: **`59/59 OK`**.
   - `selftest.py` (`-O -B -W error`, `-I -B`, `-I -O -B -W error`): **`PASS`**, byte-identical JSON output across all modes.
   - `python3 -B mutate.py`: **`52 mutations, 0 survivors`** (`40` killed in unit tests, `12` killed in `recount_controls.py`).
6. **Outside check (`outside-check-pr42/`) & Gemma R1 departure audit:**
   - `outside-check-pr42/HELDOUT-PLAN.txt` SHA-256: **`d015dc129860e989cbfbde0b9769dc7e54e2cd42f9930638170234005623bab7`** (exact match to `CHECK.md:90`).
   - `outside-check-pr42/check_pr42.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical across all 3 R4 modes (`sha256: cccbcf733f8a3a722fe1c8145c2b196b84047198a44806873cfd34e72a4e074e`); every cited count, p-value, quantile, and lenient-parse figure in `README.md:209-241` and `CHECK.md` verified verbatim.
   - `outside-check-pr42/check_pr42_controls.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`controls run: 29, failed: 0`** in all 3 R4 modes.
   - Independent JSONL inspection of `gemma-4-E4B-it-Q8_0` confirmed the exact `6/200` differing round-1 instances (`100072` on S; `200020`, `200038`, `200049`, `200077`, `200085` on M): `B == C == D` and identical 4-arm round-1 verdict on all `6`, with only `200038` affecting `B vs A` (`B` alone solved), matching `README.md:129-131` verbatim.

---

## 2. Cross-Check & Reconciliation with `Moissanite-Labs/weft-loom#42`

The two-pass review in `outside-check-pr42/CHECK.md` is rigorous, fair, and completely reproducible. Both independent codebases agree byte-for-byte on every underlying integer and rational statistic:

- **No Simpson's paradox — post-treatment mediation (`CHECK.md:63-69`):** On Qwen S, conditioning on whether the arm itself had an unreadable round gives `56/86` (`C`) vs `44/67` (`D`) with no escape — an exact rational difference of **`56/86 - 44/67 = -16/2881`** (`-0.00555...`) — and `13/14` vs `33/33` after an escape, with `69/100` vs `77/100` overall. Because `D >= C` in both strata and overall, and the split variable is post-treatment, no stratum reverses. We concur completely with dropping the "Simpson's paradox" label in `#42` in favor of **post-treatment mediation via open-reasoning escapes + compute-budget crossover** (`C 56 vs D 44` at `<=30s`, `C 69 vs D 77` unbounded, crossing near `90s`).
- **Observed principal stratum (`CHECK.md:86`):** In this deterministic `T=0` paired design with identical round-1 replies across `C` and `D` (`100/100` on Qwen S), the `66`-instance never-escaper set `{i : not esc(C,i) and not esc(D,i)}` is a genuinely observed joint potential-outcome principal stratum free of post-treatment selection bias, giving `44/66` (`C`) vs `43/66` (`D`) (`C only 3, D only 2`, exact `p = 1/2`).
- **Lenient-parse insight (`CHECK.md:73-74`, `README.md:226-232`):** Finding that `7/9` of Qwen S round-2 `C`-only passes had `D` already producing a satisfying assignment inside its `54.5–86.0s` unreadable reply (flipping any-format R2 solves to `C 5 vs D 14`) sharpens the interpretation cleanly: `D`'s penalty on Qwen S is format-escape latency (`1.736x` compute; `20 vs 0` S / `17 vs 1` M escapes), not inability to solve.
- **Held-out small-model (`gemma-4-E4B-it-Q8_0`) results & shared follow-up lead:** With open-channel escapes closed by design, `C` beats `D` `16 vs 4` (`p = 0.0059` one-sided, `0.0118` two-sided) on S, and `check_pr42.py` surfaces a sharp Tier M round-2 summed-excess lead (`C < D` on `54 vs 25` of `99` both-readable instances, exact one-sided `p = 0.000733`) that pairs directly with the next preregistered design sketched in `README.md:242-253`.
- **Acknowledged `#42` script items (`CHECK.md:47-49`):** We accept both script/prose catches flagged on `#42` (an observed-value assertion labeled as a negative control, and per-arm vs shared-45 rate wording) for cleanup in `#42`.

---

## 3. Non-Blocking Polish Nits (Zero Touch to Preregistered Harness Files)

1. **`selftest.py:46` temporary-directory cleanup:** When invoked standalone (`tmpdir=None`), `tempfile.mkdtemp(prefix="rsig-selftest-")` creates a temp directory and never removes it on exit (`3` leftover `rsig-selftest-*` directories from 3 standalone runs, plus `13` more during `mutate.py`). Wrapping self-created `tmp` in `try/finally: shutil.rmtree(tmp, ignore_errors=True)` avoids temp-directory accumulation without altering any of the four preregistered harness files (`rsig.py`, `runner.py`, `analyze.py`, `stats.py`).
2. **`mutate.py:119,124` unclosed file handles:** `open(path).read()` and `open(path, "w").write(...)` emit `ResourceWarning` if run under `python3 -B -W error mutate.py`. Using `with open(...)` context managers makes `mutate.py` clean under `-W error`.
3. **PR `#38` description commit table:** The `## Commits` table stops at `e7b3b9f` and omits the two later commits (`5d09b99`, `8403ad7`) that added `outside-check-pr42/`, `tests/test_selftest_need.py`, and decimal-reader controls (already described in the prose below it). Easy refresh when moving `#38` out of Draft.

---

## 4. Draft Review Comment (Event: `COMMENT` while Draft; Ready to `APPROVE` once Ready for Review)

> Independent clean-room rerun and audit at `8403ad70` (Linux x86_64, Python 3.14.8): **approval-grade — zero blocking findings; ready to `APPROVE` as soon as `#38` is marked Ready for Review.**
>
> ### Verified Receipts
> - **Preregistration integrity:** All four registered harness files (`analyze.py`, `rsig.py`, `runner.py`, `stats.py`) are SHA-256 byte-identical to pre-run commit `9ac6dbe3` (`results/*-harness-commit.txt`).
> - **Byte-exact reproduction across interpreter modes:**
>   - `scripts/check_index.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): `35 records and 16 notes indexed` (`PASS`).
>   - `analyze.py` (`-B`, `-O -B`, `-B -W error`): byte-identical to both committed `results/*-analysis.txt`.
>   - `recount.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical to both committed `results/*-recount.txt`.
>   - `recount_controls.py` (3 isolated `-I` modes): `19/19 OK`.
>   - `unittest discover -s tests` (`-B`, `-O -B -W error`): `59/59 OK`.
>   - `selftest.py` (`-O -B -W error`, `-I -B`, `-I -O -B -W error`): `PASS`, byte-identical JSON output.
>   - `mutate.py`: **`52 mutations, 0 survivors`** (`40` killed in unit tests, `12` in recount controls).
>   - `outside-check-pr42/HELDOUT-PLAN.txt` SHA-256 matches `CHECK.md:90` (`d015dc12...`); `check_pr42.py` byte-identical across all 3 `-I` modes (`sha256: cccbcf73...`); `check_pr42_controls.py`: `29/29` (`0` failed) across all 3 `-I` modes.
>   - Independently verified all `6/200` differing Gemma round-1 instances (`100072`, `200020`, `200038`, `200049`, `200077`, `200085`): `B == C == D` and identical 4-arm round-1 verdict on all six, with only `200038` touching `B vs A`, matching `README.md:129-131` verbatim.
> - **Hygiene:** `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` **`PASS`** on `experiments/repair-signal-2026-11-20/` (`35` files, `17` `.py`, `5` `.json`) and `experiments/README.md` (`0` leaks, `0` CRLF, `0` bare `assert`, `0` safety findings); `0` `.github/workflows/` diffs; `9/9` CI checks green.
>
> ### Reconciliation with `#42` (`outside-check-pr42/CHECK.md`)
> Appreciate the thorough two-pass check in `CHECK.md` — every underlying count matches between both codebases. We concur with all three substantive corrections to `#42`:
> 1. **No Simpson's paradox:** `56/86 - 44/67 = -16/2881` on Qwen S confirms `D >= C` in both strata and overall, and escape status is a post-treatment mediator; the right framing is **post-treatment mediation via open-reasoning escapes + compute-budget crossover**, with the `66`-instance observed principal stratum (`44/66` vs `43/66`, `p = 1/2`) cleanly establishing no direct fast-channel gap on Qwen S (`CHECK.md:86`).
> 2. **Lenient-parse latency insight:** `7/9` of Qwen S round-2 `C`-only passes had `D` already containing a satisfying assignment inside its `54.5–86.0s` unreadable reply (`C 5 vs D 14` any-format).
> 3. **Script catches (`CHECK.md:47-49`):** Observed-value assertion labeled as a negative control and per-arm vs shared-45 wording will be cleaned up in `#42`.
>
> The `gemma` Tier M round-2 summed-excess lead (`54 vs 25`, exact one-sided `p = 0.000733`) is a concrete lead for the follow-up preregistered design in `README.md` (`What comes next`).
>
> ### Three Non-Blocking Polish Nits (Optional, Zero Impact on Registered Harness)
> 1. **`selftest.py:46`:** `tempfile.mkdtemp(prefix="rsig-selftest-")` is never cleaned up when `tmpdir is None` (leaves `1` temp dir per standalone run and `13` during `mutate.py`). Wrapping self-created `tmp` in `try/finally: shutil.rmtree(tmp, ignore_errors=True)` fixes it cleanly.
> 2. **`mutate.py:119,124`:** `open(path).read()` and `open(path, "w").write(...)` are unclosed file handles (`ResourceWarning` under `-W error`); `with open(...)` fixes `-W error` parity.
> 3. **PR body `## Commits` table:** Stops at `e7b3b9f` and omits `5d09b99` and `8403ad7` — easy refresh when undrafting.
