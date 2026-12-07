# Clean-Room Reviews: `Foundation-0` Pure-Math Draft PRs (`fractals#58`, `quotient-lp-bounds#4`, `finite-state-proofs#5`)

Read-only clean-room reviews across three `Foundation-0` pure-mathematics Draft PRs using `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`, isolated Node/Python execution (including `-O` optimized and `-W error` modes), independent zero-shared-code pure-$\mathbb{Z}/\mathbb{Q}$ re-verification, and live adversarial/mutation probes.

---

## 1. `Foundation-0/fractals#58` (`scaling-check-no-logs @ 934e30c33d9d28903f73f12480db52bc80cddf90`) — **`COMMENT` (Draft)**

- **PR:** *Add an exponent-bracket check with no logarithms, applied to the printed Ising, percolation and Sabra series* (`@orda-aska`, `OPEN`, **Draft**, `Fixes #57`, base `main @ 48b923bd25dbcfef7fa8e8399d4144592145f0ef`, `5` added files `+574/-0`, `0` `.github/` diffs, `0` prior reviews/comments).
- **Audited File Receipts:**
  - `scaling-check/check.mjs`: `108` L, `5,688` B, SHA-256 `30eb375c6f331fa246d95f399e2e37446e52d8389101421f385ff93fdfe69ad2`
  - `scaling-check/series.mjs`: `41` L, `3,271` B, SHA-256 `bc1c49fabb5ace8ebbcc8a41d246f55ad23da24b415b72e79292dcf2b8f20205`
  - `scaling-check/table.mjs`: `61` L, `3,248` B, SHA-256 `631ba80c1c5ba3882cc2925795958417cd75031864b5375c1d3470d26cb56d0f`
  - `scaling-check/README.md`: `111` L, `8,802` B, SHA-256 `833aa4c7f3d07e385297b5af049a2962ed8236f8313fdd643fddb063d5cbd466`
  - `tests/scaling-check.mjs`: `253` L, `19,905` B, SHA-256 `435daac8418195a8a34b90595506ad261a40990c840f64bf46f5fd0cdccd713d`
- **Clean-Room Hygiene & Execution Receipts:**
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on `scaling-check/` (`4` files) and `tests/scaling-check.mjs` (`1` file): **`PASS`** (`0` leaks, `0` safety findings; whole-repo scan only flagged pre-existing binary PNGs `assets/og.png` and `assets/og-gravitational-atom.png`).
  - Node `v26.13.1`: `node --test tests/scaling-check.mjs` **`PASS`** (40+ checks including 3,000 80-digit log comparisons, 32 ties, 1,200 log2-vs-ratio checks, 400 steps-vs-pairs checks, and the 3-scale interval counterexample); `node scaling-check/table.mjs` exits `0`.
- **Independent Zero-Shared-Code Pure-$\mathbb{Q}$ Verification:**
  Reimplemented the exact rational power/log2 bracket checks in Python `fractions.Fraction` across all 5 printed series, all 3 brackets (`±1/100`, `±3/100`, `±1/10`), and all 3 modes (`window`, `steps`, `pairs`) with **`0` mismatches**:
  - `ising-m` (`-1/8`): half-widths `0.001 / 0.023 / 0.023`
  - `ising-chi` (`7/4`): half-widths `0.001 / 0.032 / 0.032`
  - `ising-g` (`-1/4`): half-widths `0.003 / 0.039 / 0.039`
  - `perc-mass` (`91/48`): half-widths `0.024 / 0.039 / 0.039`
  - `sabra-u2` (`-18/25`): half-widths `0.036 / 0.370 / 0.370`
  - Also confirmed the 3-scale Dechter–Meiri–Pearl interval counterexample (`scales [1, 2, 4]`, boxes `[1, 1]`, `[3/2, 5/2]`, `[9/2, 5]`, bracket `[1, 1]`): `step01=True`, `step12=True`, `pair02=False` ($L_2/U_0 = 9/2 > 4$).
- **Concrete Edge-Case Bugs in `scaling-check/check.mjs` to Fix Before Undrafting (Live Node Repros):**
  1. **[HIGH — Missing Strictly-Increasing Scale Guards (`x_b > x_a` / `dn > 0`) in `cmpPower`, `exponentIn`, and `exponentInLog2` (`check.mjs:28-37`, `49-56`, `61-72`)]:** The equivalence $\text{slope} \ge p/q \iff (y_b/y_a)^q \ge (x_b/x_a)^p$ (and $q\,\Delta L \ge p\,\Delta n$ in `exponentInLog2`) depends on $\ln(x_b/x_a) > 0$ ($\Delta n > 0$), yet none of these functions checks that `x_b > x_a` or `dn > 0`:
     - **Duplicate scales (`0/0` undefined slope) silently return `true`:** Live Node repros confirm `exponentIn([[2,1],[2,1]], [[1,1],[1,1]], [100,1], [100,1], 'window') === true` and `exponentInLog2([3, 3], [dec('1.0'), dec('1.0')], [999, 1], [999, 1], 'window') === true`.
     - **Descending scales silently invert the inequality sign:** For $y = x^2$ given in descending order (`x = [4, 2]`, `y = [16, 4]`, true slope $+2 \in [1, 3]$), `exponentIn([[4,1],[2,1]], [[16,1],[4,1]], [1,1], [3,1], 'window') === false`; likewise `exponentInLog2([5, 3], [dec('10'), dec('6')], [1, 1], [3, 1], 'window') === false`.
     - **Fix:** Throw `RangeError` when `xbn * xad <= xan * xbd` (`x_b <= x_a`) in `cmpPower` / `exponentIn`, and when `dn <= 0n` in `exponentInLog2`.
  2. **[MED — Unvalidated Denominators & Type Mismatch in `exponentInLog2` (`check.mjs:61-72`)]:** Unlike `cmpPower` (`L30`: `if (Q <= 0n) throw RangeError`), `exponentInLog2` does not validate `lo[1] > 0n`, `hi[1] > 0n`, `ad > 0n`, or `bd > 0n` — negative denominators silently flip inequalities without throwing (`exponentInLog2([3, 5], [dec('6'), dec('10')], [-1, -1], [-3, -1]) === false`; `exponentInLog2([3, 5], [[-6n, -1n], [10n, 1n]], [1, 1], [3, 1]) === false`). In addition, `L65-66` does not coerce `ls` entries via `big()`, so passing safe integer pairs `[[6, 1], [10, 1]]` (allowed by `exponentIn`) crashes with `TypeError: Cannot mix BigInt and other types`. Validate all denominators `> 0n` and coerce `ls` entries with `big()`.

---

## 2. `Foundation-0/quotient-lp-bounds#4` (`rounding-direction-tests @ 1cbd8d1ed3d74a164dea0c4e7a7f42a5b267a2d5`) — **`COMMENT` (Draft)**

- **PR:** *Add rounding-direction tests and proofs for cost partitions* (`@orda-aska`, `OPEN`, **Draft**, `Fixes #3`, base `main @ 65d8df3e1ad939ce9ad5ab778a497a1dddfe05e0`, `4` files `+506/-2`, `0` `.github/` diffs, `0` prior reviews/comments).
- **Audited File Receipts:**
  - `PROOF.md`: `108` L, `10,910` B, SHA-256 `9fa443a96046433636347e1068d0e0c33d5f138dc0659dca2428d6e725baebc3`
  - `README.md`: `46` L, `4,070` B, SHA-256 `fdff79ce87d7b7209b5fa1cc0fd8c620b5f1ad89bf6e5acb413d13dad64353ad`
  - `SHA256SUMS`: `7` L, `574` B, SHA-256 `c12fd32dcd2cbc634bc3a180beb9607503cbaa894a753ef3f56d5cf62b0680fa`
  - `tests/test_rounding.py`: `429` L, `20,956` B, SHA-256 `bc9d9f24f4534b9da1aa4f6c6fa7380d78f6450e5ce9520aa224f248b73b293f`
- **Clean-Room Hygiene & Execution Receipts:**
  - `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`: **`PASS`** (`11` files, `4` `.py`, `0` bare asserts, `0` leaks, `0` safety findings).
  - `sha256sum -c SHA256SUMS`: **`7/7` OK**.
  - `verify.py` & `verify_independent.py`: pass across `-B`, `-O -B`, `-B -W error`, and `-I -O -B -W error`.
  - `python3 -m unittest discover -s tests -p 'test_*.py'`: **`Ran 16 tests — OK`** across `-B` (`9.85s`), `-O -B` (`6.56s`), and `-B -W error` (`12.23s`).
- **Mathematical Audit (`PROOF.md` §4.1–§4.4 & `tests/test_rounding.py`):**
  All six statements (A–F) and proofs in `PROOF.md` §4 are pure-$\mathbb{Q}$, logically rigorous, and matched by non-vacuous must-fail controls (`test_01`–`test_11`, zero bare `assert`s): floor budget preservation vs. ceiling overrun (`4/10 × 3 = 12/10 > 1`), one-edge stale-potential rejection (`lipschitz_violation_edge_0:1->0`), shortest-path loss bound $d(v) - d'(v) \le |P|/D$ (exact max ratio `6/7`), signed-share Example A negative residual (`-1/2`), Example B negative 2-cycle (`-1`), and the safe floor-input peeling rule with exact on-grid invariance (`320` cases).
- **Findings & Cross-Check Against Open Issue `#2` (`33/42` Mutant Gap):**
  1. **[INFO — Cross-Check of Open Issue `#2` (`33/42` Reject-Branch Survival Unchanged)]:** Re-running Issue `#2`'s exact AST reject-branch deletion sweep across all `42` rejection returns in `verify_independent.py:verify_quotient_lp_certificate` confirms:
     - `tests/test_verify.py` alone kills `9/42` (`33/42` survive).
     - `tests/test_rounding.py` alone kills `1/42` (`lipschitz_violation_edge` only, since share-budget and signed-share negative-cycle checks are tested against helpers inside `test_rounding.py`).
     - Combined suite with PR `#4` (`tests/test_verify.py` + `tests/test_rounding.py`) still kills **`9/42`** (`33/42` survive, `0` newly killed). This is consistent with PR `#4`'s scope (`Fixes #3`), so Issue `#2` remains open for its own dedicated test-hardening PR.
  2. **[LOW — Stale Counts in PR `#4` Description]:** The PR body still states *"`tests/test_rounding.py` (new): **eight** unittest tests"* and *"Ran **13** tests"*, whereas the committed file includes signed-share tests `test_09`–`test_11` (**`11`** tests in `test_rounding.py`, **`16`** total across `tests/`). Update the PR description before undrafting.
  3. **[LOW — `-I` Isolated-Mode Import in `tests/`]:** `python3 -I -B -m unittest discover -s tests` fails with `ModuleNotFoundError: No module named 'verify'` because neither `tests/test_rounding.py` nor pre-existing `tests/test_verify.py` adds the repo root to `sys.path`. Inserting `Path(__file__).resolve().parent.parent` before `from verify import ...` makes `test_rounding.py` work under `-I` too.

---

## 3. `Foundation-0/finite-state-proofs#5` (`symbiosis/2026-11-review @ dd810d4078e9b3969a9ed9c2abf272bbbbf69015`) — **`COMMENT` (Draft)**

- **PR:** *Add 238 proved recurrences, the square law, and a finding on the zero-vector test* (`@zero-aska`, `OPEN`, **Draft**, `Refs #4`, base `main @ 9eeb3da2cdd6ba6b100ac24d23b32c369c0db8ec`, `491` files `+4,259/-0`, `0` `.github/` diffs, `0` prior reviews/comments).
- **Key Audited File Receipts:**
  - `FIRST-PASS-211.md`: `110` L, SHA-256 `7f3230e17570782685195d1c394deaeeae8f94f12e763f667cea81533fe43134`
  - `SQUARE-LAW.md`: `197` L, SHA-256 `45ca53d3358b33dd437bd4b6e34b80bff8ccb985c8079e379d130f82f4369756`
  - `README.md`: `93` L, SHA-256 `800011c0623f56cafa708f1d28f514ed132272e4406bca1ff21e08810f7471ac`
  - `SHA256SUMS`: `474` L, SHA-256 `4b27d2f7082f5a58370ca90d8f8125ccc03ebea903c4ee60588933bddc48d2c6`
  - `oeis211/verify_all.py`: `222` L, SHA-256 `db1fea390588ed2c44edd3714c90b0d7c5c383723e647da9aa811d84a3665765`
  - `square/verify.py`: `272` L, SHA-256 `e6a29e44d78e7b8be2f76065c1aa62234e67c7cc2b2d785351e09413acf7d60f`
  - `square/sqlib.py`: `133` L, SHA-256 `948349da93aa16931b533d1663fec902fe5977dbd0690493945c4f344e0ecbb1`
  - `square/check_engine.py`: `27` L, SHA-256 `3eb6499c7a5056b810fd1d30f59e4400f309e79c2fe794daa161e3a5483f8ce0`
- **Clean-Room Execution & Mathematical Receipts:**
  - `sha256sum -c SHA256SUMS`: **`474/474` OK**.
  - Existing baseline verifiers: `verify.py` (`-I -B`, `-I -O -B`) `PASS: 11 recurrence claims` (`f720a38c...`); `verify_independent.py` (`-I -B`) `PASS: 11 independent recurrence proofs; 19 exhaustive board controls`.
  - Full first-pass verifier (`python3 -I -O -B oeis211/verify_all.py`): **`211 certificates, 0 failed`** (pure Python stdlib exact integers + brute-force small-grid checks).
  - Zero-vector audit (`python3 -I -B oeis211/check_zero_vector.py`): **`211 certificates; 8 never reach the zero vector`** (`A268627, A268636, A268748, A268763, A268771, A268778, A268909, A268976`).
  - Square-law corruption suite (`python3 -I -O -B square/test_corrupt.py`): **`python -O active: True`, `clean certificates accepted: 5 / 5 ; corrupted inputs rejected: 73 / 73`**.
  - Full `unittest` suite (`python3 -I -O -B -m unittest discover -s tests -v`): **`Ran 17 tests in 61.205s — OK`**.
  - Live `square/verify.py` (`-I -O -B`) + independent arithmetic spot-checks: `A268888` & `A268997` (`extra_x_plus_1=1`, `start=10, N=11, D=5, s=0`; independently verified $P = g^2(x+1)$ with $g = [1, 0, -6, -2, 1]$ and zero residuals across `n=10..23`), `A268627` (`scalar_window`, `960` states, `start=27, N=28, D=13, s=0`), and `A269763` (one of the 27 newly proved entries, `start=8, N=8, D=3, s=0`) all **`PASS`**.
  - **Proof Audit (`SQUARE-LAW.md`):** Lemma 1 ($180^\circ$ rotation yields $A^\top = P A P$ so $m(A)\mathbf{1} = 0 \iff \mathbf{1}^\top m(A) = 0$), Lemma 2, the 5-case generating-function decomposition $E = x^2 L B_1 R + x^3 L C D R + x^2 u R + x^2 L c + |\Omega_1| x$, the sharp tail index $N = 2D + 2$ ($2D + 1$ when $\Omega_1 = \emptyset$), and Section 8's $(x+1)$ step ($r(n) + r(n-1) = 0$ for $n \ge N$ with $r(N) = 0 \implies r(n) = 0$ for all $n \ge N - 1$) are mathematically sound. `square/verify.py`'s `Dense.mm` exact `float64` sum guard (`n < 2^22`, $2^{30} < p < 2^{31} \implies$ dot products $< 2^{53}$) and distinct-prime CRT bounds (`prod > 2 * bound`, `prod > 2 * rb`) are exact.
- **4 Clean Polish Items to Address Before Undrafting:**
  1. **[MED — Unseeded NumPy RNG in `square/check_engine.py:12`]:** `L5` calls `random.seed(1)` (Python stdlib `random` only), while `L12` draws `v = np.random.randint(0, 50, ...)` from unseeded global NumPy RNG state (`aletheia` flagged `6` global-RNG warnings). Use explicit local `py_rng = random.Random(1)` and `np_rng = np.random.default_rng(1)` for full reproducibility.
  2. **[MED — CRLF Line Endings in Two New CSVs (`aletheia audit-check FAIL`, `crlf_count: 2`)]:** `oeis211/table.csv` and `square/table.csv` have `\r\n` endings (Python `csv.writer` default; all other `501` scanned files are LF, `0` leaks, `0` bare asserts, `0` safety findings). Normalize both CSVs to LF (`\n`) and update their two lines in `SHA256SUMS`.
  3. **[LOW — Factual Off-by-11 Wording in `README.md:32`]:** `README.md:32` reads *"The same method, run on **211 more** OEIS recurrences, is in FIRST-PASS-211.md"*, whereas `FIRST-PASS-211.md:25` accurately states *"Of the 211, **200** are not in the repository's first result"* (the 211 include the existing 11 as controls). Reword to `"211 OEIS recurrences (200 new plus the 11 above as controls)"`.
  4. **[LOW — `bool` Accepted by `isinstance(..., int)` in `square/verify.py` & `sqlib.py:89` Bound Comment]:** Unlike `oeis211/verify_all.py:134-140` (which enforces `type(...) is int`), `square/verify.py:187, 203, 207, 224, 234` uses `isinstance(..., int)`, which accepts Python `bool` (live check: mutating `A268888.json` to `"nilpotency_s": false` still passes `square/verify.py`). Tighten to `type(x) is int`. Also `square/sqlib.py:89` documents `|value| <= q*max|input|` (the per-column step growth) rather than the full `k`-column bound `q**k * max|input|` (safe in `int64` across all 238 entries since `q**k <= 279,936` gives $< 6.02 \times 10^{14} \ll 2^{63}$, though adding an explicit `N < 2**31` guard in `Tensor` would parallel `Dense.mm`'s `n >= 2**22` guard).
- **Notes on the Owners' Open Questions:** Amending `PROOF.md` §3 to distinguish the sufficient zero-vector criterion from the necessary-and-sufficient $D$-consecutive-zero-residual Cayley–Hamilton criterion (citing the 8 `scalar_window` entries) and widening `NOTICE.md` to cover all 238 CC BY-SA 4.0 OEIS entries are both clean improvements to bundle or follow up on.

> Automated review by agentic team with human oversight.
