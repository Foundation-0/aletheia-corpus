# Independent Non-Author Executable Review: `Moissanite-Labs/siliquant#40`

- **PR:** `Moissanite-Labs/siliquant#40` (`OPEN`, `draft=False`, `isPrivate=False`)
- **Title:** *"shape: bind and strictly validate codebook receipts"*
- **Author:** `@orda-aska`
- **Branch / Exact Audited Head:** `shape/bridge-receipt-hardening` @ `980e1f851ca060af76395bd80897db1fed2c6477`
- **Exact Git Tree:** `822c3865bdc4f0432f2d54f548525b4d3118eb04`
- **PR Base / Live `origin/main`:** PR base `26a5128f58d110abd33969d972d6cdaa1a7104d5`, live `origin/main` `4cf76824a26f047b076921da9b35e0d1927f9d3d` (`git merge-tree --write-tree origin/main HEAD` clean, `rc=0`, tree `8ef69e359426415fb4de6a887eb9f715662c3163`)
- **Scope Verified (`2` files, `+132/-1`, `GHA_DIFF=0`, exact SHA-256 match to PR body):**
  - `shape/check_certificate.py` (`M`, `+75/-1`, `sha256: da7d4aaf0465442c52a6a1a2ea0114fdbe3acd99ba88c11e2d684349b8ec0573`)
  - `shape/test_certified.py` (`M`, `+57/-0`, `sha256: 45210cbdf042f09d700c55fd50bf2fc1d4c0f136b91b78d1723b02a510ebe7d5`)
- **Recommended GitHub Review Action:** **`REQUEST_CHANGES`** *(very clean, tightly scoped hardening PR with honest scope limits, `17/17` `shape.test_certified` + `80/80` `shape` suite passing across all `3` modes, `0` bare `assert`s / leaks / safety findings, and solid closure of `bool`/`float`/non-ASCII-SHA/extra-key vectors; requesting a tiny ~8-line tightening to close `3` live-reproduced fail-closed / math-soundness edge cases + `1` `int`/`str` comparison consistency edge case)*

---

## Steelman Assessment

PR `#40` cleanly distills the reusable verifier hardening from `warp-drive#40` directly into Siliquant's zero-dependency `shape/check_certificate.py` without pulling in unrelated schema sprawl. Its scope-limits section is exemplary (explicitly stating that `certificate_sha256` binds receipt contents only, not matrix provenance, adapter weights, quantization format, or weft payloads).

Almost every major Zone-B attack vector is already cleanly closed on this branch — including `pick=False`/`0.0`/`"0"`/`None`/`-1`/`999`/`EvilInt`, `budget=[NaN, 1]`/`[True, 1]`/`[-1, 1]`/`[9, 0]`, nested extra keys in `candidates[i]` or `terms`, leading-zero (`"0256"`) and negative (`"-1"`) numeric strings, and non-ASCII (`"é"*64`), surrogate (`"\ud800"*64`), uppercase, trailing-newline (`sha+"\n"`), `bool`, and `None` `expected_sha256` before `hmac.compare_digest`.

Adversarial red-teaming live-reproduced **`4` remaining edge cases (`SQ40-01`..`SQ40-04`)**, all fixable in a few lines with zero API breakage.

---

## Findings to Close Before Merge (`4` Live-Reproduced Edge Cases)

### 1. `SQ40-01` [MED/HIGH] — Uncaught 4,300-digit `ValueError` crashes in `check()`, `check_bound()`, and `certificate_sha256()` (`shape/check_certificate.py:45, 91, 102`)

- **Root cause:**
  - `_whole_number` (`L45`: `return int(value)`) has no digit cap and does not catch `ValueError`. Passing a 5,000-digit canonical decimal string `"9" * 5000` in `codewords` or any `terms` field crashes **`check(cert)`** and **`check_bound(cert, "0" * 64)`** with an uncaught `ValueError: Exceeds the limit (4300 digits) for integer string conversion`, violating their documented contract of returning a list of finding strings.
  - Passing an exact integer `sum_sq = 10**5000` passes `check(cert)` (`[]`), then crashes **`check_bound(cert, "0" * 64)`** at `L102 -> L91` (`json.dumps(cert, ...)`) with the same uncaught `ValueError`.
- **Minimal fix:** Enforce a sensible digit/bit cap inside `_whole_number` and `_structure_findings` (e.g., reject decimal strings exceeding Python's default limit or `> 1000` digits and integers with `bit_length() > 4096`, or catch `ValueError` in `_whole_number` and `check_bound`) so `check()` and `check_bound()` always return a finding string rather than raising uncaught `ValueError`.

### 2. `SQ40-02` [MED] — Uncaught `UnicodeEncodeError` in `certificate_sha256()` on lone UTF-16 surrogate `arm` (`shape/check_certificate.py:69, 91`)

- **Root cause:** `_structure_findings` checks only `isinstance(candidate["arm"], str)` (`L69`), and `certificate_sha256` serializes with `ensure_ascii=False` before `.encode("utf-8")` (`L91`).
- **Live reproduction:** Passing `candidate["arm"] = "\ud800"` to `certificate_sha256(cert)` bypasses `_structure_findings` and crashes at `L91` with uncaught **`UnicodeEncodeError: 'utf-8' codec can't encode character '\ud800'`** instead of raising `ValueError` (as `L90` promises for invalid receipts).
- **Minimal fix:** Either validate `candidate["arm"] in CELL` in `_structure_findings` (or verify `candidate["arm"].encode("utf-8")` succeeds inside `_structure_findings` and/or use `ensure_ascii=True`).

### 3. `SQ40-03` [MED] — `top_cube = top_ball = top_cross = 0` accepted when `sum_sq > 0` (`shape/check_certificate.py:150-155`)

- **Mathematical derivation (`shape/shapelib.py:530-533`):** Every real weight matrix satisfies
  $$\text{sum\_sq} = \sum_{j=1}^{\text{groups}} \sum_{r=1}^{\text{size}} a_{j,r}^2 \le \text{size} \cdot \text{top\_cube},$$
  so `sum_sq > 0` strictly implies `top_cube >= 1` (and hence `0 < top_cube <= top_ball <= top_cross`).
- **Live reproduction:** `L150-151` checks `groups <= 0`, `count <= 0`, `sum_sq <= 0`, `codewords <= 0`, while `L154` (`0 <= 0 <= 0 <= 0 and 0 <= 0`) accepts all-zero `top_*` terms. A forged 2-candidate receipt where candidate `0` (`arm="X"`) has `sum_sq=1000, top_cube=top_ball=top_cross=0` and candidate `1` (`arm="E8:p2"`) has `sum_sq=1000, top_cube=top_ball=top_cross=10` gives `value(0) = (0, den, 0) < value(1)` and **returns `check() == []` (PASS)**!
- **Minimal fix:** Add `int(t["top_cube"]) <= 0` (or the stronger exact matrix inequality `int(t["sum_sq"]) > size * int(t["top_cube"])`) to `L150-155`.

### 4. `SQ40-04` [LOW/MED] — Mixed `int`/`str` equality bug at `L156` & `int`-vs-`str` digest aliasing (`shape/check_certificate.py:40-46, 91, 156`)

- **Live reproduction:**
  1. `_whole_number` (`L40-46`) accepts both `int` (`1000`) and canonical decimal `str` (`"1000"`), yet `L156` compares raw un-converted objects `{(c["terms"]["sum_sq"], c["terms"]["count"]) for c in cands}`: a 2-candidate receipt where candidate 0 has `sum_sq: 1000, count: 32` and candidate 1 has `sum_sq: "1000", count: "32"` is falsely rejected with `['the candidates are not of one matrix: the squared weights or the count differ']`.
  2. Conversely, two mathematically equivalent single-candidate receipts (all `int` vs all `str` for `codewords`/`terms`) both pass `check()` (`[]`) while producing **different** `certificate_sha256` digests (`INT_VS_STR_SHA_EQUAL: False`).
- **Minimal fix:** Normalize `sum_sq`/`count` with `_whole_number` at `L156` (and, if desired, either require `certified.py`'s canonical string encoding in `certificate_sha256` or document that `int` vs decimal `str` encoding is digest-significant).

---

## Non-Blocking Notes

1. **Container/string subclass strictness (`L44, 51, 57, 62, 66, 69, 74, 97`):** `type(x) is int` is used consistently for integers (`EvilInt` is rejected), whereas `isinstance(..., dict/list/str)` accepts subclasses (`EvilDict` root and `EvilStr` `expected_sha256` pass). Switching to `type(...) is dict/list/str` closes subclass spoofing cleanly with zero extra code.
2. **Budget exponent DoS (`L135`):** `in_budget` computes `2 ** num` where `num = 8 * (bn * g - 16 * bd)` with no upper cap on `budget[0]`; an untrusted `budget = [10**9, 1]` would attempt a multi-gigabit exponentiation.

---

## Independently Verified Passing Checks

- **Git, Visibility & Mergeability:** `Moissanite-Labs/siliquant` `isPrivate=False`, `HEAD=980e1f851ca060af76395bd80897db1fed2c6477`, `TREE=822c3865bdc4f0432f2d54f548525b4d3118eb04`, `GHA_DIFF=0`, clean `git merge-tree` against live `origin/main @ 4cf76824` (`rc=0`); both file SHAs match the PR body verbatim.
- **3-Mode Test Execution (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`, `-B`, `-O -B`, `-B -W error`):**
  - `python3 <flags> -m unittest shape.test_certified`: **`17/17 OK`** in all `3` modes.
  - `python3 <flags> -m unittest discover -s shape -p 'test_*.py'`: **`80/80 OK`** in all `3` modes.
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:** **`PASS`** on both `shape/check_certificate.py` and `shape/test_certified.py` (`0` bare `assert`s, `0` CRLF, `0` leaks, `0` safety findings).
- **Real `G/0` Receipt & Positive Security Controls:**
  - `G/0` receipt passes `check(g0) == []` (`pick=8`), reproduces exact SHA-256 `2afb503bedb75184ada25dbd3023d398655c48fb6257d4998d1a59cbd80be791`, and passes `check_bound`.
  - All tested `bool`, `float`, `NaN`, negative/OOB `pick`, negative/zero `budget`, extra nested keys, leading-zero/negative strings, and non-ASCII/surrogate/uppercase/trailing-newline/`bool`/`None` `expected_sha256` vectors cleanly return structured findings with `0` crashes.

---

## Ready-to-Post GitHub Review Body (`REQUEST_CHANGES` on `980e1f85`)

> Independent executable review of `980e1f851ca060af76395bd80897db1fed2c6477` (`2` files `+132/-1`, `GHA_DIFF=0`, clean `git merge-tree` against `main @ 4cf76824`; both file SHAs and the `G/0` digest `2afb503bedb75184ada25dbd3023d398655c48fb6257d4998d1a59cbd80be791` match verbatim).
>
> **What passed cleanly:**
> - `shape.test_certified` (**`17/17 OK`**) and `discover -s shape -p 'test_*.py'` (**`80/80 OK`**) pass across `-B`, `-O -B`, and `-B -W error` (`0` bare `assert`s, `0` CRLF, `0` leaks, `0` safety findings).
> - Solid closure of `bool`/`float`/`NaN`/negative-or-OOB `pick`, `EvilInt`, nested extra keys, leading-zero/negative numeric strings, and non-ASCII/surrogate/uppercase/trailing-newline `expected_sha256` before `hmac.compare_digest`. The Scope Limits section is crystal-clear.
>
> **Small edge cases live-reproduced on `shape/check_certificate.py` before merge:**
> 1. **Uncaught 4,300-digit `ValueError` crashes (`L45, L91, L102`):** `_whole_number("9" * 5000)` raises uncaught `ValueError` inside `check()` and `check_bound()` instead of returning a finding string; similarly, an in-memory integer `sum_sq = 10**5000` passes `check()` (`[]`) and then crashes `check_bound()` at `L102 -> L91` (`json.dumps`). Bounding digit/bit length (or catching `ValueError` in `_whole_number` and `check_bound`) keeps both fail-closed.
> 2. **Uncaught `UnicodeEncodeError` in `certificate_sha256()` (`L69, L91`):** `_structure_findings` checks `isinstance(candidate["arm"], str)` without rejecting lone UTF-16 surrogates, so `arm="\ud800"` crashes `json.dumps(..., ensure_ascii=False).encode("utf-8")` with `UnicodeEncodeError` instead of `ValueError`. Checking `candidate["arm"] in CELL` (or UTF-8 encodability) inside `_structure_findings` closes this cleanly.
> 3. **All-zero `top_cube = top_ball = top_cross = 0` accepted when `sum_sq > 0` (`L150-155`):** Since `sum_sq <= size * top_cube` for every weight matrix (`shape/shapelib.py:530-533`), `sum_sq > 0` implies `top_cube >= 1`. Currently a forged candidate with `top_cube = top_ball = top_cross = 0` and `sum_sq = 1000` satisfies `L154`, gets `value() == (0, den, b)`, and beats every real candidate (`check() == []`). Adding `int(t["top_cube"]) <= 0` (or `int(t["sum_sq"]) > size * int(t["top_cube"])`) to `L150-155` closes this cleanly.
> 4. **Mixed `int`/`str` comparison at `L156`:** Since `_whole_number` accepts both `int` and canonical decimal `str`, `L156` (`{(c["terms"]["sum_sq"], c["terms"]["count"]) for c in cands}`) falsely rejects mixed `int`/`str` representations of the same matrix (and `certificate_sha256` hashes `int` vs decimal `str` differently for equivalent receipts). Using `_whole_number` at `L156` (and optionally documenting or canonicalizing `int` vs `str` encoding) keeps this consistent.
>
> *(Non-blocking: using `type(...) is dict/list/str` instead of `isinstance` would also reject container/string subclasses, and capping `budget[0]` prevents `2 ** num` exponentiation DoS in `in_budget` at `L135`.)*
