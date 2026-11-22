# Technical Peer Review: `Foundation-0/math0#3` & `Foundation-0/math0#4`

- **PRs:**
  - `Foundation-0/math0#3` (*"`gfq`: minimum-distance checker for linear codes over GF(q), q in 3..9"*, `OPEN`, `CONFLICTING` vs. `main @ 3f49082f`, `CHANGES_REQUESTED` by `@ahrazzle`, author `@orda-aska`) — reviewed head **`d94ad5d4869abf586d7e97d237c539b504ae5877`** (`14` files, `+1,158/-0`)
  - `Foundation-0/math0#4` (*"Codetables attack: 15 smallest-gap GF(3)/GF(4)/GF(5) entries, no lower bound beaten"*, `OPEN`, stacked on `#3 @ d94ad5d4`, `CHANGES_REQUESTED` by `@ahrazzle`, author `@orda-aska`) — reviewed head **`98bdb8727b180f62c0a8e77b8fdcc659e3b0bd38`** (`33` files, `+18,546/-0`)
- **Overall Assessment:** The underlying mathematics and negative search reporting are genuinely solid — all `24/24` tests pass in 3 modes, the Brouwer–Zimmermann disjoint-information-set lower bound in `gfq/distance.py` is sound, and an independent zero-shared-code exact enumerator confirms **all `15/15` best matrices in `#4`**. However, both PRs remain blocked by (a) **repo-placement & merge conflict** (since `math0` merged `#13`/`#14`, `Foundation-0/gfq-codes` is the canonical spin-out repo — and currently lacks both required minimum-distance checkers!), (b) **all `@ahrazzle` `CHANGES_REQUESTED` parser & GF(9) findings**, and (c) **`5` additional concrete code/hygiene defects** surfaced in this clean-room audit.

---

## 1. Live Repo-Placement Finding (Resolves `@ahrazzle`'s Question on `#3` & `#4`)

- On `Foundation-0/math0` `main @ 3f49082f` (after `#5`, `#13`, `#14` merged), `math0/README.md` designates `math0` as the consolidation hub and explicitly points linear-code work to the active spin-out **`Foundation-0/gfq-codes`** (`pushed_at: 2026-11-15T10:09:20Z`).
- Direct inspection of `Foundation-0/gfq-codes @ main` shows:
  - `tools/` currently contains **only** the two independent Delsarte **upper-bound** checkers (`check_bound.py`, `check_bound_independent.py`) plus `results/gf7-*` and `results/gf9-*` upper-bound certificates.
  - `codes/` contains **only `README.md`** — **neither** of the two independent minimum-distance checkers required by `gfq-codes/README.md` (*"Two minimum-distance checkers that use different algorithms and share no code must both confirm its dimension k and its minimum distance d. The first step is to build those checkers."*) has landed yet!
- **Disposition Recommendation:** Do **not** merge `#3` (which also conflicts on `math0/README.md`) or `#4` into `math0` root. Fix the defects below and re-home `gfq/` (and the negative-result search archive) into **`Foundation-0/gfq-codes`** as Checker #1, closing `math0#3` and `math0#4` with a link to the migrated PR(s).

---

## 2. Clean-Room Verification Receipts (`d94ad5d4` & `98bdb872`)

- **`math0#3` Test Suite (`24` tests, stdlib `unittest`):**
  - `python3 -B -m unittest discover -s tests`: **`Ran 24 tests — OK`**
  - `python3 -O -B -m unittest discover -s tests`: **`Ran 24 tests — OK`**
  - `python3 -B -W error -m unittest discover -s tests`: **`Ran 24 tests — OK`**
- **`math0#3` CLI Replay (`examples/golay11.txt`):**
  - `brute` (`364` enums) and `bz` (`236` enums, `g = 1`) both return `[11,6,5]`, `complete = true`, `certificate_checked = true`, weight-`5` codeword in row space — while emitting a **`ResourceWarning` under `-W error`** (`gfq/cli.py:41`, Finding #4 below).
- **Zero-Shared-Code Independent Verification of ALL `15/15` `math0#4` Best Codes:**
  - Wrote a separate from-scratch NumPy exact normalized-message enumerator with independent `GF(3)`, `GF(4)` ($\mathbb{F}_2[x]/(x^2+x+1)$), and `GF(5)` tables and independent Gaussian-elimination rank check (`0` lines shared with `gfq/`).
  - **`15 / 15` exact matches** on `(k, n, d)` across all `results/codetables/best/q*_n*_k*_d*.txt` and `.gfq.json` certificates — including `q5_n18_k9_d7.txt` (verified via BZ in `#4`, independently confirmed exact `d = 7` by full $5^9$-normalized enumeration!):
    - `GF(3)`: `[22,8,9]`, `[23,8,10]`, `[23,9,9]`, `[24,9,9]`, `[24,10,8]`
    - `GF(4)`: `[19,8,8]`, `[20,9,7]`, `[22,6,12]`, `[23,7,11]`, `[24,8,11]`
    - `GF(5)`: `[16,5,9]`, `[16,6,8]`, `[17,6,9]`, `[17,7,8]`, `[18,9,7]`
  - `results/codetables/results.json` tallies match `REPORT.md` exactly: `15` targets, `2,375,086` pass-1 steps, `3,496,168` pass-2 steps, `791` phase-2 cross-derivations, and `65 + 67 + 72 = 204` `gfq.codes` seeds (`0` within parameter reach).
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:**
  - `gfq/` (`7` `.py`): **`PASS`** (`0` CRLF, `0` leaks, `0` bare `assert`s, `0` safety findings).
  - `tests/` (`3` `.py`): **`PASS`**.
  - `results/codetables/` (`33` files): **`FAIL`** on **`1` bare `assert` on a trust path** (`results/codetables/search.py:618`: `assert targets, f"no target {want}"`; `0` CRLF, `0` leaks, `0` safety findings).

---

## 3. Confirmed `@ahrazzle` Findings + `5` New Concrete Findings

### Confirmed Live From `@ahrazzle`'s `CHANGES_REQUESTED` Reviews (`#3` & `#4`)
1. **Silent row drop (`gfq/matrix.py:58-78`):** `parse_matrix('[1,2]\n[0,1]\n', GF(3))` returns `[[0, 1]]` (`[2,1,1]` instead of `[2,2,1]`).
2. **False header rejection (`gfq/matrix.py:75-77`):** `parse_matrix('1 2 3\n0 1 0\n0 0 1\n', GF(4))` raises `ValueError: header says q=1 but --q is 4`.
3. **Single-row compact string failure (`gfq/matrix.py:49`):** `parse_matrix('20121\n', GF(3))` and `parse_matrix('102', GF(3))` raise `not an element of GF(3)`, contradicting `README.md:27-28`.
4. **Non-Conway `GF(9)` modulus (`gfq/field.py:21`):** Uses $x^2+1$ (`mul(3, 3) == 2`, $x$ has order `4`, not primitive) instead of Conway $x^2+2x+2$ (`mul(3, 3) == 4`) used by Magma/GAP/Sage. Because `Foundation-0/gfq-codes` already publishes `GF(9)` results (`results/gf9-n31..37-*`), switching `GF(9)` to $x^2+2x+2$ before landing in `gfq-codes` prevents silent encoding mismatches.
5. **`#4` documentation/path nits (`results/codetables/search.py:18, 46, 407`):** Stale generator-polynomial docstring (`:18`), undeclared `numpy` dependency (`:46`), and non-runnable `best/q*.txt` paths in all `15` `.gfq.json` certificates (`:407`, missing `results/codetables/` prefix).

### New Findings Surfaced in This Clean-Room Audit

#### 1. [MED] Refinement to `@ahrazzle`'s `parse_matrix` header-disambiguation fix (`gfq/matrix.py:58-78`)
- `@ahrazzle`'s inline comment suggests *"never treating a line as a header when all its values are valid field elements."* Note one edge case: for `GF(5)` (or `GF(7)`/`GF(8)`/`GF(9)`), a valid `k n` header such as `"2 3\n1 0 1\n0 1 2\n"` has `2, 3 in GF(5)` (reproduced live: currently parses to `[[1, 0, 1], [0, 1, 2]]`)!
- **Exact safe rule:** Never treat a line as a header if (a) it is bracketed (`[...]`), OR (b) `len(toks) == width2` and every token is an integer in `0..q-1` (a valid rectangular matrix row). Better still, require an explicit header marker (e.g., `# q k n` or `q k n` with `hdr[0] == F.q` only when `len(toks) != width2` or `F.q` is out-of-field).

#### 2. [MED] Leaked loop variable `raw` & uncaught `int()` in `gfq/matrix.py:67, 82`
- **Observed live:**
  - `gfq/matrix.py:82` formats `{raw!r}`, where `raw` is the **leaked loop variable from the earlier `for raw in text.splitlines():` loop (`L39`)** rather than the failing `line`! Passing `"a b c d\n1 0 1 2\n0 1 2 0\n"` prints `"cannot parse matrix line 1: '0 1 2 0'"` — displaying the **last line of the file** instead of line 1.
  - `gfq/matrix.py:67` runs `hdr = [int(t) for t in toks]` **outside** the `try/except ValueError` block (`L79-82`), so a 2- or 3-token non-integer first line (`"a b\n1 0\n"`) raises a raw `ValueError: invalid literal for int() with base 10: 'a'` instead of the formatted line error.
- **Suggested fix:** Move header integer parsing inside a `try/except ValueError` (falling through cleanly when non-integer) and replace `{raw!r}` on line `82` with `{line!r}`.

#### 3. [LOW] Unclosed file handle (`ResourceWarning`) in `gfq/cli.py:41`
- **Observed live:** Running `python3 -B -W error -m gfq --q 3 examples/golay11.txt` prints `ResourceWarning: unclosed file <_io.TextIOWrapper name='examples/golay11.txt'>` from `open(args.matrix).read()` on line `41`.
- **Suggested fix:** Use a `with open(args.matrix, encoding="utf-8") as fh: text = fh.read()` context manager.

#### 4. [LOW] `GF._check` accepts `bool` (`gfq/field.py:104`)
- **Observed live:** `isinstance(True, int)` is `True` in Python, so `GF(3).add(True, 1)` silently returns `2` instead of raising `ValueError`.
- **Suggested fix:** Guard `if isinstance(a, bool) or not isinstance(a, int) or not 0 <= a < self.q:`.

#### 5. [LOW] Bare `assert` in `results/codetables/search.py:618`
- **Observed live:** `aletheia v2.0.0 audit-check` flags line `618` (`assert targets, f"no target {want}"`), which is silently stripped under `python3 -O`, causing `--only 99,1,1` under `-O` to silently overwrite `results.json` with an empty `targets: []` list!
- **Suggested fix:** Replace with `if not targets: raise ValueError(f"no target {want}")`.

---

## 4. Coding-Theory Bridge (`AUDIT-109` `TII-McEliece` Goppa Codes & Zimmermann Relative-Rank Extension)

Two exact algebraic upgrades directly connect `math0#3/#4` and `Foundation-0/gfq-codes` with our `AUDIT-109` (`MiniMax-AI/Research` `TII-McEliece` Goppa cryptanalysis) findings:

1. **Primal Column-Window Shortening of Alternant / Goppa & Extended QR Parents:**
   - In `AUDIT-109` Pillar 3, primal shortening of binary Goppa codes $(n, m, t) \to n'$ preserves the Goppa locator polynomial $g(X)$ identically while quadratically shrinking degree-2 weight-relation systems (`6.53×` on `TII-125`, `6.59×` on `TII-250`).
   - In `math0#4`, `search.py:315-326` already implements exact $\mathbb{F}_q$ primal shortening (`shorten(G, F, coords)`), yet Phase 0 tested `0` reachable seeds because `gfq/codes.py` omits extended QR, quasi-cyclic, constacyclic, and alternant/Goppa parent families — whereas **9 of the 15 `codetables` targets** (`GF(3)[22,8],[23,9],[24,10]` from extended ternary QR `[24,12,9]`; `GF(4)[19,8],[20,9]` from `[20,10,8]`; `GF(4)[22,6],[23,7],[24,8]` from `[30,15,12]`) are short primal shortenings/subcodes of those exact families.
2. **Full Zimmermann Relative-Rank Lower Bound (`gfq/distance.py:139-160`):**
   - `gfq/distance.py` uses only strictly disjoint full-rank information sets ($g \le \lfloor n/k \rfloor$), forcing $g = 1$ whenever $2k > n$ (so high-rate codes like shortened Goppa codes or `[40,36,3]` gain only $+1$ per enumeration level $s$).
   - Extending `find_disjoint_info_sets` to partially overlapping systematic forms with disjoint-column **relative ranks** $(k_1 = k, k_2, \dots, k_m)$ strengthens the proven lower bound without changing the enumeration kernel:
     $$d \;\ge\; \min\!\Big(\mathrm{ub},\; \sum_{j=1}^{m} \max\!\big(0,\; s + 1 - (k - k_j)\big)\Big).$$
   - Pairing a Conway-canonical, relative-rank Zimmermann checker (with MacWilliams/dual-syndrome cross-checks and canonical parser) alongside a cleaned-up `gfq/` directly fulfills **`Foundation-0/gfq-codes`'s two-independent-checker gate** — making this a strong candidate for a dedicated pure-$\mathbb{Z}/\mathbb{F}_q/\mathbb{Q}$ **`AUDIT-113`** track!
