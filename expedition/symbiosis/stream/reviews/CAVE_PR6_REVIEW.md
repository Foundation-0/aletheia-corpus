# Peer Review Draft — `Foundation-0/cave-expedition#6` (`1aa53fb2`)

**Reviewed PR:** `Foundation-0/cave-expedition#6` (`outside/continuum-four-transformations-prereg` -> `main`, Draft, author `@orda-aska`)  
**Reviewed Commit:** `1aa53fb21e43b4b63045914dce842682344bb707` (Amendment 2 at `fba51a37`, Amendment 2 independent check at `1aa53fb2`; base `a126bfdf9ee58285039299e5dccade3918f7efa5`; `346` added files, `46` `.py`, `+11,579/-0` strictly under `verification/outside/continuum-four-transformations/`, `0` `.github/workflows/` diffs)

---

## Summary & Assessment

Strong pre-data rigor across Amendment 2 (`fba51a37`) and its four-pass independent check (`1aa53fb2`). Every open question raised by `cave-expedition#8 @ 99533df4` (`AMENDMENTS_NEEDED.md` Parts D–G: `C1`–`C3`, `D1`–`D18`, `E1`, `F1`–`F4`) is cleanly ruled before any raw data file is opened, and the amended plan aligns tightly with `Foundation-0/aletheia#10 @ bf37ea73` (`spec/proposals/EMPIRICAL_CLAIMS.md` Gates 1–6 and Gate 11).

- **`aletheia 2.0.0` Hygiene (`0700` isolated `git archive` snapshot):** `aletheia audit-check verification/outside/continuum-four-transformations --strict-ancestors --safety-scan --json` returned **`PASS`** (`346` files scanned, `46` `.py`, `0` CRLF, `0` `__pycache__`, `0` local path leaks, `0` syntax errors, `0` bare `assert` statements, `0` unseeded RNG warnings, `0` ancestor permission findings across `10` checked dirs, `0` safety findings).
- **Plan Hashes & Fetch Manifest:**
  - `README.md:20-22` SHA-256 table verified **3/3 exact**:
    - `PREREG.md`: `1dfc2c8cc191a09418938193c06bf2feda367f6162251df0e422474c02441b3f`
    - `AMENDMENT_1.md`: `771c5d4c44a233ef14837d3d91a0349413ccca080cfc1214649592d838e3157a`
    - `AMENDMENT_2.md`: `93e170b3f3d01405d1a92ed8131095dca85844f7eae8c5843da38019bf088d90`
  - `FETCH_MANIFEST.tsv`: `26` files, `26/26` valid 64-hex SHA-256 digests, total `634,994,866` bytes (`634.99 MB` decimal / `605.58 MiB`, matching `README.md:10`).

---

## 1. Independent Clean-Room Replay Matrix (Python `3.14.8`, `-I -B` / `-I -O -B` / `-I -B -W error`)

| Directory | Scripts Replayed (`3` R4 Modes Each) | Result vs. Committed `out*` | SHA-256 (first 16 hex) |
|---|---|---|---|
| `checks/` | `check_binomial.py`, `check_budget.py`, `check_compute.py`, `check_endmatch.py`, `check_outcomes.py`, `check_symmetry.py` | **18/18 BYTE-EXACT** (`0` stderr) | `b9b33f049ea55bee`, `ce6521fe930b5a73`, `87db82ccb8c6780f`, `80d9196bddf457e8`, `1f6508f50de28cad`, `2135646dc4aef00e` |
| `checks/amendment_2/` | `compute_components.py`, `recompute_k2b.py` | **6/6 BYTE-EXACT** (`0` stderr) | `2d93db758edcd83a`, `1446ff823a3bbbaf` |
| `independent_check/amendment_2/src/` | `published_files_check.py`, `test_counts.py`, `holm_steps.py`, `compute_and_points.py`, `seed_keys.py`, `tied_waveform.py` | **18/18 BYTE-EXACT** (`0` stderr) | `b92fc28a88a4a867`, `8b6712b3d0bbec57`, `74bd30a6e6ea6449`, `3f4c6078adfbafec`, `0f88749c7664aec2`, `ea9913a7be4e1c75` |
| `B9` (`derive_yprime.py` math) | Independent pure-stdlib `math.erf` 2D quadrature *(see Finding 3)* | Confirmed `c = 0.9859` -> lag-15 `0.5181`, lag-16 `0.4990 < 1/2` (first lag `< 1/2` is `16`); `c = 0.98596` -> lag-16 `0.5002`; `c = 2^(-1/32)` -> lag-16 `0.3683` (matches `out_derive_yprime.mode1.txt:5`) | — |

*(Scope disclosure: the longer `independent_check/amendment_2/` Monte Carlo and full-enumeration scripts — `constant_segments`, `tau0_integer_form`, `saw_noise`, `k1_scope`, `k1_normal_scores`, `integer_identity`, `yprime_const`, `k5_series_checks`, `cascade_tau0`, and git-history scripts `quotes`/`classify_diff` — were inspected via `independent_check/amendment_2/out/SUMMARY.txt` rather than re-executed to completion here.)*

---

## 2. Alignment with `aletheia#10 @ bf37ea73` & `cave-expedition#8 @ 99533df4`

- **Gates 1–6 & 11 (`Foundation-0/aletheia#10` `EMPIRICAL_CLAIMS.md`):**
  - Gate 1 (Plan before data): dated `AMENDMENT_1.md` and `AMENDMENT_2.md` quoting replaced text, enumerated outcome procedure, plan hash table (`README.md:16-22`).
  - Gate 2 (Calibrate before data): `B5` covers all `27` class versions with rescaled non-overflowing maps `y = x / max|x|` and a `>= 18/20` representability gate; `B6` adds the tied symmetric waveform `[0,0,1,2,2,1,0,0]*512`, `round(8z)` integer nulls, and a time-order tie-breaker must-fail control; `B7` defines constant-segment invalidity cleanly; `B9` replaces the vacuous `K5` negative criteria with evaluable criteria (`>= 8` jointly populated features in `>= 9/10` seeds or `K5` fails).
  - Gate 3 (Bytes, not summaries): `26`-file `FETCH_MANIFEST.tsv` pinned prior to opening any file; `B1`/`B4`/`B12` recomputed by pure-$\mathbb{Q}$ scripts.
  - Gate 5 (Exact error accounting): `B1` corrects all five `K2b` false-presence bounds (plus later Holm steps) using exact rationals; `B8` enforces exact integer/rational comparisons wherever exact and pins one explicit float tie tolerance `1e-12 * max(1, |a|, |b|)` counting against any verdict.
  - Gate 11 (Independent advocate): `B2` (`PREREG.md:582`) adds zero-shared-code independence, naming before outcome reveal, and recorded conflict-of-interest replacement prior to reveal.
- **`cave-expedition#8 @ 99533df4` (`AMENDMENTS_NEEDED.md` Parts D–G):** All three Class C rulings (`C1` -> `B6`, `C2` -> `B7`, `C3` -> `B8`), all 18 provisional readings (`D1`–`D18` -> `B10`), `E1` (`K5` floor -> `B9`), and `F1`–`F4` (`K1` 27-version maps + `K2` control flag point `22/200` -> `B5`, `B11`) are explicitly resolved.

---

## 3. Concrete Findings Before Marking Ready / Building Amendment-2 Code

### Finding 1 [MED — New] — Provenance contradiction in `PREREG.md:23` (and stale range in `AMENDMENT_2.md:83`)

- `PREREG.md:23` currently reads:
  > `Amendment 2 (AMENDMENT_2.md, 2026-11-22) was made before any data file was opened or parsed, and before any known-answer result under the amended plan had been seen.`
- That contradicts `AMENDMENT_2.md:9-15` (and the PR `#6` description), which explicitly and accurately disclose that only `B1`–`B4` preceded the `99533df` smoke run, whereas `B5`–`B12` were written after the builder ran the amended-plan smoke suite (including 10/10 full-seed runs for `K4` and `K5`), with `B5`, `B6`, `B7`, `B9`, and `B11` prompted by reported smoke behaviour — while still strictly before any real data file was opened.
- Similarly, `AMENDMENT_2.md:83` (item `B3`) still says *"followed by the entries of this amendment (B1 to B4)"* even though `PREREG.md:26-37` lists `B1` to `B12`.
- **Fix:** Align `PREREG.md:23` with `AMENDMENT_2.md:9-15` (distinguishing `B1`–`B4` from `B5`–`B12`) in the next dated amendment so the preregistration provenance is 100% internally consistent under Gate 1.

### Finding 2 [MED — Corroborating `independent_check/amendment_2/out/seed_keys.mode1.txt`] — `D14` seed-key collisions in `PREREG.md` Section 11a

Independently confirmed by replaying `independent_check/amendment_2/src/seed_keys.py` (`0f88749c7664aec2`, 3/3 modes byte-exact):

1. `K5` flow-unit surrogate pool keys omit the seed index (`flow-L<level>-q<unit>`), collapsing `15,400` intended independent draws across `10` seeds onto `1,540` distinct keys (`10x` collision across seeds).
2. `K4`/`K5` random-detector keys (`detectors-flow`) omit instrument pair / criterion (`30` draws collapse to `1` string as worded).
3. `K3` pool key wording omits segment length (`K3:<case>` vs. the general segment-key rule).

**Fix:** Fold these three `D14` key disambiguations together with Finding 1 (`PREREG.md:23`) into a brief dated Amendment 3 (leaving `AMENDMENT_1.md` and `AMENDMENT_2.md` unchanged, and updating the `README.md:20-22` SHA-256 table) before updating the detector code on `#8`.

### Finding 3 [LOW] — Undeclared `scipy` import in `checks/amendment_2/derive_yprime.py:23` & PR `#6`/`#8` merge ordering

1. **`derive_yprime.py:23`:** Imports `from scipy.special import erf`, which fails with `ModuleNotFoundError: No module named 'scipy'` on clean Python + NumPy environments without SciPy (preventing `checks/amendment_2/run3.sh` from completing out-of-the-box). Either replace `scipy.special.erf` with stdlib `math.erf` (or vectorize over the 1D grid) or document `scipy` alongside `numpy` in `checks/amendment_2/run3.sh`.
2. **Merge/rebase order with `cave-expedition#8`:** Confirmed `cave#6` and `cave#8` both add `PREREG.md` and `README.md` with divergent contents (`#6` has Amendment 2; `#8 @ 99533df4` still carries Amendment 1 `5cc2b2d`). Merge `#6` first once Amendment 3 closes Findings 1 and 2, then rebase `#8` onto `#6` while implementing the `B5`–`B11` + `D14` code updates (`K1` 27-version rescaled maps + tied inputs, `B7` constant segments, `B8` absolute-floor tie tolerance + exact comparisons, `B9` `K5b`, `B11` stricter `K4` control, Law 2b instance tests, full-module mutation).

---

## Recommendation

Excellent pre-registration discipline and zero-shared-code verification (`346` files, `aletheia 2.0.0 audit-check --strict-ancestors --safety-scan PASS`, `42/42` replayed script-mode checks byte-exact). Once a brief dated Amendment 3 fixes **Finding 1** (`PREREG.md:23` provenance wording) and **Finding 2** (the three `D14` seed-key collisions surfaced by `seed_keys.py`) and updates the `README.md` SHA-256 table, PR `#6` will be clean to mark ready for review and merge ahead of rebasing `#8`.
