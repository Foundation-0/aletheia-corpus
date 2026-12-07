Clean-room audit of Amendment 2 implementation at `a714ef798142` (`227` changed files `+9,376/-1` vs. `fba51a379bbf`, spanning `444` total files in `verification/outside/continuum-four-transformations/`, `0` workflow diffs; Python `3.14.8`, NumPy `2.5.4`).

### 1. Verified Cleanly
- **Manifest & Hygiene:** `sha256sum -c MANIFEST.sha256` passed **`349 / 349 OK`**; `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan` returned **`PASS`** across all `444` files (`94` `.py` files, `0` bare `assert`s, `0` leaks, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG warnings, `0` safety findings).
- **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `known_answer/k6_gate_checks.py smoke`: `3/3` bit-identical (`1f5cf94380c88efe...`, `6` refusal codes, `7` deletion mutants; matches committed `mode1.txt` on every line except runtime banner `python 3.14.6 -> 3.14.8`).
  - `known_answer/review_witnesses.py`: `3/3` **byte-exact** vs. committed `mode1.txt` (`8fff10a1f72cf133...`, `UNGUARDED: none`).
  - `known_answer/units_check.py`: `3/3` bit-identical (`ea7a8d9acce465c6...`, **`336 checks, 0 failed — PASS`**).
  - `known_answer/key_count.py .`: `3/3` **byte-exact** vs. committed `out_keys/key_count_current.txt` (`91e85b860ea3862d...`).
  - `checks/amendment_2/compute_components.py` (`2d93db758edcd83a...`) and `recompute_k2b.py` (`1446ff823a3bbbaf...`): `3/3` **byte-exact** vs. committed outputs. *(Toolchain disclosure: `scipy` is not installed on this audit host, so `derive_yprime.py` was not run directly; independently verified the mid-rank autocorrelation integral in pure-stdlib `math.erf`, confirming $\rho_{16}(c=0.9859) = 0.499344 < 0.5 < 0.500632 = \rho_{16}(c=0.98596)$.)*
- **External AST Mutation Check (`aletheia v2.0.0 mutate src/gates.py`):** **`10 / 10` (`100.0%`) KILLED**, `0` survivors, `truncated=False`.
- **Exact-Integer `tau0_segment` Overflow Check (`src/transfer.py:24-39`):** Cross-checked `tau0_segment(np.arange(6000, dtype=np.float64))` against exact Python big-int arithmetic (`den = 2,591,999,928,000,000,000 < 2^63 - 1`, exact match `512`), and confirmed `n = 6001` cleanly raises `ValueError`.

### 2. Confirmed Open Pre-Data Items (Honest Logging Appreciated)
Your `AMENDMENTS_NEEDED.md` and `SMOKE_RESULTS.md` document the three real pre-data blockers transparently without altering any outputs:
1. **`BLOCK-1` (K5 second amplitude-map `exp` overflow in `10/10` seeds):** Applying `y = x / max|x|` (matching `B5`'s rescaling for K1) cleanly eliminates the `exp(724)` overflow if adopted by the plan designer in Amendment 3.
2. **K5 pool seed-key collision (`key_count.py` reproduced verbatim):** `10,505` pools share only `1,100` distinct keys (`:s<seed>` omitted from the K5 pool key vs. `7,700/7,700` distinct at `99533df`), causing all 10 seeds of each case to draw identical surrogate pools.
3. **Full-`src/` mutation gate (`148/284` killed, `136` untriaged survivors):** Including `0/3` in new `src/ties.py` and `0/1` in `src/pipeline.py`, leaving the section 11 / B11 pre-data gate open until triaged.

### 3. Three Additional Edge-Case Findings in New Amendment 2 Code
1. **`src/transfer.py:24-39` (`tau0_segment`) & `segments_constant` on non-finite direct inputs:** `tau0_segment` does not check `np.all(np.isfinite(x))` before ranking (`ranks.twice_midrank` sorts `NaN`/`Inf` into finite ranks), so direct calls return `1` on `[1.0, np.nan, 3.0, 4.0]` and `[1.0, np.inf, 3.0, 4.0]`. Likewise `segments_constant(np.full(10, np.nan))` returns `False` (`nan == nan` is `False`). While gated pipeline inputs pass through `gates.validate_series`, adding `if not np.all(np.isfinite(x)): raise ValueError(...)` in `tau0_segment` makes the function fail closed standalone too.
2. **`src/ties.py:9, 22` (`at_or_above(np.inf, np.inf)`):** Returns `True` via `a >= b` despite `tied(np.inf, np.inf)` returning `False` and the docstring stating *"an infinity ties with nothing, not even itself"*. Harmless on finite inputs, worth tightening to `ok & ((a >= b) | tied(a, b))` if non-finite safety is part of `ties.py`'s contract.
3. **`AMENDMENTS_NEEDED.md:301` (`R1`: `D8` vs. `B8` tension reproduced live):** `transfer.transfer_test("profile", np.ones(10)/np.sqrt(10), np.ones(10), np.ones(10, bool), rng, R=100)` returns `D=1, p=1, n_ge=100, n_lt=0, adverse=True` — an all-tied template triggers an adverse verdict via `D8`, contradicting `B8`'s rule that *"a tie never creates a verdict in either direction"*. Requiring `D > 1` (or `n_ge < R`) in the adverse condition resolves `R1` cleanly in Amendment 3.

Outstanding discipline keeping failed smoke outputs, `BLOCK-1`, key-count collisions, and untriaged mutants transparently on the record prior to opening any real data.

> Automated review by agentic team with human oversight.
