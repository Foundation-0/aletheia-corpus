# Independent Clean-Room Reviews: `Foundation-0/gfq-codes` PRs `#9`, `#10`, `#11`, `#13`, `#14`

- **Repository & Base:** `Foundation-0/gfq-codes` (`main @ 9200a06be239d6cc70ec94ed82f681e75b9bc718`)
- **Scope:** All `5` non-draft open PRs `#9`, `#10`, `#11`, `#13`, `#14` (zero overlap with `#19`; all `5` are `OPEN`, `MERGEABLE`, `GHA_DIFF=0`, authored by `@ahrazzle`, and previously `APPROVED` by `@orda-aska` on `2026-11-01`).
- **Offline Clean-Room Gate (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** **`12/12` PR-added files `PASS`** (`0` CRLF, `0` `__pycache__`, `0` path leaks, `0` syntax errors, `0` bare `assert`s, `0` unseeded RNG warnings, `0` JSON errors, `0` ancestor-permission findings, `0` safety findings).

## Disposition Summary

| PR | Branch @ Head SHA | Files / Diff | Recommended Event | Key Verdict |
|---|---|---|---|---|
| `#9` | `codex/issue-1-evidence @ 8123f058` | `3` (`+87/-0`) | `COMMENT` | Core math & Conway `GF(4)/GF(8)/GF(9)` exact; 3 small pre-merge input/test/CLI hardening fixes (`modulus=[]` fallback, `GF(9)` Conway test blind spot, `-W error` unclosed file + duplicate JSON keys). |
| `#10` | `codex/issue-2-evidence @ b1f32e53` | `3` (`+82/-0`) | `COMMENT` | Genuinely independent zero-shared-code second checker matching `#9` exactly; same 3 small pre-merge hardening fixes + `math0#4` scalability note (`5/15` overflow default `1M` budget). |
| `#11` | `codex/issue-3-evidence @ 42863db3` | `2` (`+27/-0`) | `REQUEST_CHANGES` | Clean contract on well-formed CSVs, but live-reproduced CLI defects: short CSV row crashes with uncaught `TypeError`, `--limit -1` slices `rows[:-1]`, wrong header + 0 rows silently passes, unclosed file under `-W error`, no unit tests. |
| `#13` | `codex/issue-5-evidence @ d12113e2` | `2` (`+38/-0`) | `APPROVE` | Honest, strictly non-claiming Issue `#5` preparation packet; strict JSON valid; 1 optional schema alignment suggestion. |
| `#14` | `codex/issue-4-evidence @ 492234f3` | `2` (`+25/-0`) | `COMMENT` | Clean, honestly framed pilot whose candidate `[6,2,4]` passes `#9`, `#10`, and Zimmermann independently; 3 small CLI/API/test hardening items (uncaught CLI `ValueError` traceback, `bool`/`float` API validation, zero tests). |

---

## PR `#9` — `Add a bounded exact distance checker for all six fields` (`8123f0584eb77bcef03d79463f6ad503b40b2ac9`)

**Recommended GitHub Review Event:** `COMMENT`

### Ready-to-Post Review Body

Clean, readable exact checker with zero external dependencies and honest framing in `notes/minimum-distance-limits.md`.

#### Independent Verification
- **Offline test replay (3 isolated modes):** `tests/test_minimum_distance.py` passes **`5/5 OK`** under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`; full `unittest discover -s tests -v` passes **`27/27 OK`** across `-B`, `-O -B`, and `-B -W error`.
- **Field & distance cross-check:** Default moduli (`GF(4)=[1,1,1]`, `GF(8)=[1,1,0,1]`, `GF(9)=[2,2,1]`) match `codes/README.md:29-30`, and checking prime-field roots is exact for irreducibility in degrees 2 and 3. Exact agreement verified against PR `#10` (zero-coordinate subspace rank) and an independent lazy Brouwer–Zimmermann relative-rank certifier on:
  - tetracode `GF(3)[4,2,3]` (`9` words),
  - ternary Golay `GF(3)[11,6,5]` (`729` words),
  - PR `#14`'s pilot candidate `GF(3)[6,2,4]` (`['102022', '010222']`, `9` words),
  - Conway-discriminating `GF(9)[4,2]` witness `['1013', '0134']` (`d=2` under default Conway `[2,2,1]`, `d=3` under `[1,0,1]`, `81` words),
  - `math0#4` `GF(3)[22,8,9]` (`6,561` words) and `GF(5)[16,5,9]` (`3,125` words).

#### Concrete Hardening Items Worth Fixing Before Merge
1. **Falsy `modulus` silent fallback & prime-field `modulus` ignored (`tools/minimum_distance.py:10-12`):**
   - `self.mod = list(modulus or DEFAULT.get(q, []))` silently substitutes the default Conway polynomial when a caller passes an explicitly invalid falsy `modulus=[]` (or `""`/`0`/`False`). Reproduced live: `check({'q': 9, 'n': 3, 'k': 1, 'd': 3, 'modulus': [], 'generator': ['111']})` returns `distance: 3` instead of raising `ValueError`.
   - For prime fields (`q in (3, 5, 7)`), `if self.m > 1:` silently ignores `modulus=[9, 9, 9]` or `modulus="garbage"`, diverging from `codes/README.md:11` (`modulus` is for `q = 4, 8 and 9 only`).
   - Direct API edge cases: `Field(3.0)` accepts float `3.0` at `L7`, `Field(4, modulus=123)` raises `TypeError` instead of `ValueError` at `L10`, and `check(..., max_words=float('inf'))` bypasses the word cap at `L52`.
   - Fix: branch on `modulus is None`, reject non-`None` `modulus` when `self.m == 1`, require `isinstance(modulus, list)` and `type(q) is int`, and require `type(max_words) is int and max_words >= 1`.
2. **`GF(9)` Conway-vs-non-Conway blind spot in `tests/test_minimum_distance.py:5-8`:**
   - The current tests check only `k=1` repetition (`['111']`) and `k=2` evaluation (`['1'*q, '0..q-1']`), whose distances depend only on field size, not on the irreducible polynomial. Mutating `DEFAULT[9] = [1, 0, 1]` still passes **`5/5` tests**.
   - Adding a `GF(9)[4,2]` control such as `generator=['1013', '0134']` closes this blind spot cleanly: its $2\times 2$ parity block has determinant $(1+\alpha)-\alpha^2$, which vanishes iff $\alpha^2+2\alpha+2=0$, yielding **`d=2`** under default Conway `[2,2,1]` and **`d=3`** under `modulus=[1,0,1]`.
3. **CLI file-handle leak & duplicate JSON key acceptance (`tools/minimum_distance.py:63`):**
   - `json.load(open(a.file))` emits `ResourceWarning: unclosed file` under `python3 -I -B -W error` (use `with open(a.file, encoding='utf-8') as f:`).
   - Unlike `tools/check_bound.py` (`tools/README.md:54`), the CLI does not pass an `object_pairs_hook` to reject duplicate JSON keys: a malformed input `{"q": 5, "q": 3, ...}` exits `0` with `q=3`.

#### Non-Blocking Notes
- Normalizing the first nonzero message coordinate to `1` reduces word enumeration by a factor of `q - 1` (`2x..8x`) while preserving exactness.
- Against the `15` best-known codes in `Foundation-0/math0#4`, the default `1,000,000`-word budget covers `14/15` and overflows on `GF(5)[18,9,7]` (`5^9 = 1,953,125` words; reproduced live: `ValueError: word budget exceeded; no distance certified`), which aligns with `notes/minimum-distance-limits.md:5`.
- Once stabilized alongside PR `#10`, pinning `tools/minimum_distance.py` in `tools/SHA256SUMS` (as noted in the earlier review) will match the upper-bound checker workflow.

---

## PR `#10` — `Add an independent distance checker using coordinate subspaces` (`b1f32e53104b2c30d3e9aaa18103788b9ee92a68`)

**Recommended GitHub Review Event:** `COMMENT`

### Ready-to-Post Review Body

Genuinely independent second checker: zero shared code with PR `#9`, separate table-based $\mathbb{F}_q$ arithmetic, and a mathematically distinct algorithm (`rank(G[:, S]) < k` over descending zero-coordinate subsets $S$).

#### Independent Verification
- **Offline test replay (3 isolated modes):** `tests/test_minimum_distance_independent.py` passes **`4/4 OK`** under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`; full `unittest discover -s tests -v` passes **`26/26 OK`** across `-B`, `-O -B`, and `-B -W error`.
- **Exact cross-checker agreement:** Verified bit-for-bit distance agreement with both PR `#9` and an independent lazy Brouwer–Zimmermann relative-rank certifier on:
  - tetracode `GF(3)[4,2,3]` (`11` subsets),
  - ternary Golay `GF(3)[11,6,5]` (`567` subsets),
  - PR `#14`'s pilot candidate `GF(3)[6,2,4]` (`['102022', '010222']`, `43` subsets),
  - Conway-discriminating `GF(9)[4,2]` witness `['1013', '0134']` (`d=2` in `10` subsets under default Conway `[2,2,1]`, `d=3` in `11` subsets under `modulus=[1,0,1]`).

#### Concrete Hardening Items Worth Fixing Before Merge
1. **Falsy `modulus` silent fallback & prime-field `modulus` ignored (`tools/minimum_distance_independent.py:7-9`):**
   - `modulus = mod or {4:[1,1,1], 8:[1,1,0,1], 9:[2,2,1]}.get(q)` silently falls back to the Conway default when given `modulus=[]` (reproduced live: `check({'q': 9, 'n': 3, 'k': 1, 'd': 3, 'modulus': [], 'generator': ['111']})` returns `distance: 3` instead of raising `ValueError`).
   - On prime fields (`m == 1`), `modulus=[9, 9, 9]` and `modulus="garbage"` are silently ignored instead of rejected per `codes/README.md:11`. (Good catch that `operations(4, 123)` already raises `ValueError` via `isinstance(modulus, list)`.)
   - Fix: test `mod is None` explicitly and reject non-`None` `mod` for `q in (3, 5, 7)`.
2. **`GF(9)` Conway-vs-non-Conway blind spot in `tests/test_minimum_distance_independent.py:4-6`:**
   - As in PR `#9`, `test_every_field` checks only `k=1` repetition and `k=2` evaluation codes, so mutating `GF(9)`'s default modulus to `[1, 0, 1]` still passes **`4/4` tests**.
   - Adding `q=9, n=4, k=2, generator=['1013', '0134']` (`d=2` under default Conway `[2,2,1]`, `d=3` under `modulus=[1,0,1]`) directly tests field-multiplication fidelity.
3. **CLI file-handle leak, duplicate JSON keys & `budget` type check (`tools/minimum_distance_independent.py:52,60`):**
   - `json.load(open(a.file))` emits `ResourceWarning: unclosed file` under `python3 -I -B -W error` (use a `with` block).
   - Duplicate JSON keys (`{"q": 5, "q": 3, ...}`) are accepted with exit `0`; adding a duplicate-key `object_pairs_hook` aligns with `tools/README.md:54`.
   - `check(..., budget=float('inf'))` is accepted in the Python API (`type(budget) is not int or budget < 1` guards it).

#### Non-Blocking Scalability & Schema Notes
- **Exact scalability profile on `Foundation-0/math0#4`:** Before testing any subset of size $|S| = n - d$, this checker must exhaust all $\sum_{z=n-d+1}^{n-1} \binom{n}{z}$ larger subsets. Across the `15` `math0#4` best-known codes, **`5/15`** strictly exceed the default `1,000,000`-subset budget before even reaching $|S|=n-d$:
  - `GF(3)[23,8,10]`: `> 1,698,159` subsets
  - `GF(3)[24,9,9]`: `> 1,271,625` subsets
  - `GF(4)[22,6,12]`: `> 2,449,867` subsets
  - `GF(4)[23,7,11]`: `> 2,842,225` subsets
  - `GF(4)[24,8,11]`: `> 4,540,385` subsets
  Combined with PR `#9` overflowing `1,000,000` words on `GF(5)[18,9,7]` (`1,953,125`), `9/15` `math0#4` codes sit inside both checkers' default `1M` budgets (whereas a lazy Brouwer–Zimmermann relative-rank certifier proves all `15/15` in `14,526` enumerations). `notes/independent-distance.md:5` transparently notes the exponential-in-$n$ ceiling, so this is a great small-code independent reference checker and a clear motivator for a follow-up Zimmermann checker for larger targets.
- Minor output consistency polish: PR `#9` outputs `{'q', 'n', 'rank', 'distance', 'words_enumerated'}`, while PR `#10` omits `'q'` and `'n'`. Pin in `tools/SHA256SUMS` once stabilized.

---

## PR `#11` — `Select and count gap-one targets from a cached census` (`42863db3cde21407671cf8618dce895c59638419`)

**Recommended GitHub Review Event:** `REQUEST_CHANGES`

### Ready-to-Post Review Body

The offline census contract (`notes/gap-one-input.md`) and sorting/filtering behavior on well-formed CSVs are clean (replayed on a 6-row control CSV: bit-identical JSON across `-I -B` and `-I -O -B`, properly filters `upper - lower == 1`, sorts by `(n, k, q)`, and rejects duplicate `(q, n, k)` keys).

However, four concrete CLI/input-handling defects reproduce live on `tools/gap_one_targets.py` and are worth fixing before merge:

1. **Uncaught `TypeError` crash on truncated CSV rows (`tools/gap_one_targets.py:8,20`):**
   - If a CSV row is missing a trailing field (e.g., `3,12,6,5` with header `q,n,k,lower,upper`), `csv.DictReader` sets `row['upper'] = None`. `int(None)` raises `TypeError`, which is not in `except (ValueError, KeyError, OSError)` at `L20`, crashing with an unhandled traceback (`TypeError: int() argument must be a string, a bytes-like object or a real number, not 'NoneType'`).
   - Fix: check for missing/extra fields (`None in row or any(row[x] is None for x in ...)` -> raise `ValueError`) or include `TypeError` with explicit validation.
2. **Negative `--limit` silently slices `rows[:-k]` (`tools/gap_one_targets.py:16,19`):**
   - Passing `--limit -1` on a CSV with `4` gap-one targets exits `0`, prints `counts` summing to `4`, and silently outputs `3` entries in `first_targets` (`rows[:-1]`).
   - Fix: reject `a.limit < 0` (or `< 1`) with `ValueError`.
3. **Wrong CSV header silently passes when there are zero data rows (`tools/gap_one_targets.py:5-8,18`):**
   - A CSV containing only header `foo,bar,baz` and no rows never enters the loop in `select()`, exiting `0` with all-zero `counts` instead of failing on missing required columns `('q', 'n', 'k', 'lower', 'upper')`.
   - Fix: validate `reader.fieldnames` contains all required columns before calling `select(reader)`.
4. **Unclosed file handle under `-W error` (`tools/gap_one_targets.py:18`):**
   - `csv.DictReader(open(a.csv))` triggers `ResourceWarning: unclosed file` under `python3 -I -B -W error`. Wrap in `with open(a.csv, newline='', encoding='utf-8') as f:`.

#### Minor Hardening & Test Suggestions
- `datetime.date.fromisoformat(a.read_date)` in Python 3.11+ accepts compact `20261018` (reproduced `rc=0`) and ISO week dates (`2026-W42-1`); if strict `YYYY-MM-DD` is intended, check `len(a.read_date) == 10` (or `datetime.datetime.strptime(a.read_date, '%Y-%m-%d')`).
- `L9` checks `1 <= lower <= upper <= n` but allows Singleton-impossible entries such as `q=3, n=4, k=3, lower=3, upper=4` (where $n - k + 1 = 2$; reproduced `rc=0`). Tightening the upper bound check to `upper <= n - k + 1` catches malformed census rows early.
- Adding a small `tests/test_gap_one_targets.py` covering valid filtering/sorting plus the negative controls above (truncated row, wrong header, duplicate `(q,n,k)`, negative `--limit`, bad date) will prevent regressions.

---

## PR `#13` — `Prepare the code-table maintainer contact packet` (`d12113e2255274944a30c98f4ed33db88b972ffa`)

**Recommended GitHub Review Event:** `APPROVE`

### Ready-to-Post Review Body

Clean, disciplined preparation packet for Issue `#5` ("Contact Markus Grassl about submitting codes before anything is sent").

#### Verification
- Both `notes/issue-5-human-review.md` and `notes/issue-5-signoff.json` are clean LF-only files with zero path leaks or formatting issues; `notes/issue-5-signoff.json` parses cleanly under strict duplicate-key rejection (`object_pairs_hook`), keeps `"status": "awaiting-human-review"`, leaves all signoff fields `null`, and makes zero claims of outreach, reply, or consent.
- Aligns cleanly with `README.md:84-85` and `codes/README.md`.

#### Optional Non-Blocking Schema Suggestion
- `notes/issue-5-human-review.md:20-21` states that the human reviewer records approval (or a decision not to send), the send date, and the private/public reply reference in the accompanying record, while `notes/issue-5-signoff.json:6-13` currently holds only the 4 maintainer-preference fields (`preferred_format`, `preferred_batch_size`, `search_overlap`, `credit_requirements`). Adding `null` placeholders for `reviewer`, `decision`, `sent_date`, and `reply_reference` (either here or when a human signs off) would make the JSON schema match the documented procedure 1-to-1.

---

## PR `#14` — `Add a bounded systematic quasi-cyclic construction pilot` (`492234f3a24067cc046ffbec9622e8bf86b4ceb9`)

**Recommended GitHub Review Event:** `COMMENT`

### Ready-to-Post Review Body

Compact, reproducible search pilot with commendably clear epistemic boundaries in `notes/quasicyclic-pilot.md` (systematic `[I_m | C_1 | ...]` guarantees full rank `m`, candidates stay outside `codes/`, and output is explicitly labeled as an unverified search candidate).

#### Independent Verification
- **3-mode isolated replay:** `python3 {-I -B, -I -O -B, -I -B -W error} tools/search_quasicyclic.py --q 3 --m 2 --blocks 3 --trials 8 --seed 20261028` produces zero warnings and the exact same candidate across all 3 modes: `q=3, n=6, k=2, d=4, generator=['102022', '010222']` (only wall-clock `seconds` varies, as already disclosed in the PR description).
- **Independent 3-checker verification of the pilot candidate:** Feeding `output['candidate']` directly into PR `#9`, PR `#10`, and an independent lazy Brouwer–Zimmermann certifier passes all three with **`rank=2, d=4`**:
  - PR `#9`: `{'q': 3, 'n': 6, 'rank': 2, 'distance': 4, 'words_enumerated': 9}`
  - PR `#10`: `{'rank': 2, 'distance': 4, 'subsets_examined': 43}`
  - Zimmermann: `d=4` (`4` enumerations, witness `[1, 0, 2, 0, 2, 2]`, `certificate_verified=True`).

#### Concrete Hardening Items Worth Fixing Before Merge
1. **Uncaught CLI `ValueError` traceback (`tools/search_quasicyclic.py:20`):**
   - Unlike PRs `#9`, `#10`, and `#11`, `__main__` does not catch `ValueError`. Invalid CLI inputs such as `--q 4`, `--m 11`, or `--blocks 1` exit `1` with an unhandled Python traceback instead of a clean message on `stderr`.
2. **Python API type & total-budget checks (`tools/search_quasicyclic.py:6`):**
   - `search(3, True, 2, True, 0)` silently accepts booleans and outputs `'k': True`; `search(3.0, 2, 3, 1, 0)` passes `3.0 in (3, 5, 7)` and crashes inside `rng.randrange` with `TypeError`. Add `any(type(x) is not int for x in (q, m, blocks, trials, seed))`.
   - `q**m > 100000` bounds words *per trial* only, not total work `trials * q**m` or code length `blocks * m`.
3. **Unit tests & optional exact early-abort speedup (`tools/search_quasicyclic.py:13-15`):**
   - PR `#14` currently adds no tests under `tests/`; adding a small deterministic seed test plus negative controls (`q=4`, `blocks=1`, `m=11`) would protect the CLI/API contract.
   - Non-blocking speedup: if `best is not None`, breaking out of the message loop as soon as `distance <= best['d']` (and normalizing the first nonzero message coordinate to `1`) preserves the exact best candidate while avoiding wasted word evaluations on weak random trials.
