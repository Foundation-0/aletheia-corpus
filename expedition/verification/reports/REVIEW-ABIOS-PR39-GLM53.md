## Verdict: APPROVE

PR #39 fix commit 7533005, diff `origin/abios3/refs-encoding-cost..HEAD` (4 files, +513/−32), reviewed read-only.

### Core codec — sound

The three PR #39 defects are verifiably closed, and I could not break losslessness in ~50 adversarial vectors (spaces/tabs/newlines, `%`, `%25`/`%20` double-triples, colons, quotes, brackets/braces, `J:`- and `S[`-literal strings, NUL/DEL, Unicode incl. astral 🎉, empty/whitespace-only strings, nested lists, dicts, `http://x`/`-`/`p`/`42`, mixed scalar types, legacy `[a;b]` and `[1,2]`):

- `encode_wire_list`/`decode_wire_list` (`scripts/protean-abios/wire_lists.py:81-113`) round-trip every JSON-serializable list I tried to a space-free single token, with types and cardinality preserved (`[" "]`→`J:["%20"]`, `[1,2]`→`J:[1,2]`, `[None]`→`J:[null]`). Non-ASCII never appears raw — `ensure_ascii=True` escapes `0x7F` and above, so my DEL probe (`[";\x7f"]`→`J:[";\u007f"]`) round-trips; the only J-body chars passing the printable gate (`wire_lists.py:51-59`) are `0x21–0x7E`.
- Decode fails closed with `ValueError` (never another type) on all 40 mutation probes: truncated `S[`/`J:`, bad escapes `%zz`/`%2G`/truncated, `S[]`, unsafe S-items, `X[a;b]`, `[]extra`.
- Integration is correct: encoders route list tokens through the codec (`encoders.py:143-152`), `_unescape_token` registers/returns the decoded list (`encoders.py:316-319`), and literal strings starting `S[`/`J:` are force-quoted (`encoders.py:117-120`), so no ambiguity on the string-vs-list boundary. `canonical.py:62-80` coercion is ordered correctly (`[]` → wire → legacy).

### Test evidence

- `python3 -I -B tests/test_wire_lists_lossless_r5.py` (script form): **8/8 OK**.
- `python3 -I -B -m unittest tests/test_wire_lists_lossless_r5.py` fails with `ModuleNotFoundError: tests` — that is purely `-I`'s path isolation (CWD off `sys.path`), not a code defect.
- `python3 -I -B tests/run-tests.py`: **ALL PASS** (80/80 validator cases + 46/46 publisher cases). Note this runner only covers `protean-sym2p`; it does not execute the r5 wire-lists suite.

### Non-blocking notes (record as follow-ups, none justify REQUEST_CHANGES)

1. **Raw control bytes in S-form tokens** — `_is_safe_s_item` (`wire_lists.py:26-37`) has no printability check, so `encode_wire_list(["\x00"])` emits `S[\x00]` with an embedded NUL (`S[\x7f]` likewise). Round-trip is intact and J-form rejects raw DEL (`wire_lists.py:54-56`), but the S guard is lax where the J guard is strict; a NUL-truncating transport would fail closed rather than corrupt. One clause (`not all(0x21 <= ord(c) <= 0x7E)`) would align them.
2. **`TypeError` leaks** — `encode_wire_list([{1:"a","b":2}])` raises `TypeError` from `sort_keys` (JSON-serializable input, contradicting the docstring at `wire_lists.py:81`); unserializable items (set/bytes/complex) also leak `TypeError` while the rest of the API raises `ValueError`.
3. **Sep mismatch potential** — `canonical.py:71` decodes with default sep `;` while encoding uses `session.list_sep` (`encoders.py:145-152`); a hypothetical `|`-sep session would get S-tokens mis-split by coercion. Pre-existing pattern (the old `decode_string_list(val)` defaulted the same way) and `decode_rules.py:22` documents committed profiles as `;` — not a regression from this commit.
