## Summary

Fixes #37.

Replaces the decimal-only Pass-1 pre-tokenizer split (`_DIGIT = re.compile(r"(\d)")`, General Category `Nd` only) in `shape/npforward.py` with Unicode `\p{N}` splitting (`unicodedata.category(ch)[0] == "N"`, i.e., `Nd | Nl | No`), aligning with `llama.cpp`'s `LLAMA_VOCAB_PRE_TYPE_SMOLLM` (`src/llama-vocab.cpp` and `scripts/gen-unicode-data.py` at `eada89c`) using pure Python stdlib and zero third-party `regex` dependency.

### Unicode Database Version Scope

`_split_unicode_numbers` delegates `\p{N}` classification to the running Python interpreter's stdlib `unicodedata` (`unicodedata.unidata_version`), rather than vendoring a static Unicode table:
- `llama.cpp @ eada89c` (`src/unicode-data.cpp`) embeds **Unicode 15.1.0** (`1,831` `\p{N}` codepoints: `680` `Nd` + `236` `Nl` + `915` `No`).
- On **Python 3.13** (`unicodedata.unidata_version == "15.1.0"`), `_split_unicode_numbers` matches `llama.cpp @ eada89c` identically across all `1,114,112` Unicode codepoints (`1,831 / 1,831`).
- On **Python 3.14** (`unicodedata.unidata_version == "16.0.0"`), stdlib `unicodedata` matches `1,911` `\p{N}` codepoints (`+80` newly assigned Unicode 16.0 `Nd` decimal digits — the same interpreter-version dependence that the prior `re` `\d` split already exhibited). Because `wiki.test.raw` contains no Unicode 16.0 codepoints, Python 3.13 and 3.14 produce identical token IDs across all `303,415 / 303,415` tokens.

## Exact Impact Audit on Committed `wiki.test.raw` & Scored Rows (Issue #37 Checklist)

Audited against the exact wikitext-2 test text (`wikitext-2-raw-v1.zip` from `ggml-org/ci`, SHA-256 `173c87a53759e0201f33e0ccf978e510c2042d7f2cb78229d9a50d79b9e7dd08`) using `SmolLM2-1.7B-Instruct`'s vocabulary (`49,152` tokens, `48,900` merges):

- **Unicode number scan of `wiki.test.raw`:** `20,679` `Nd` decimal digits and **`1`** non-decimal `\p{N}` character: `½` (`U+00BD`, `No`, `VULGAR FRACTION ONE HALF`) at character offset `1,015,754` (`"...was wounded and died 4 ½ months later..."`), plus `0` `Nl` characters and `0` Unicode 16.0 codepoints.
- **Exact token-ID diff across all `303,415` tokens:**
  - Total token count unchanged (`303,415 == 303,415`).
  - **Only `2` token IDs differ** in the entire file, at indices **`238,941..238,942`** (**passage `466`, offset `349..350`** of 512-token passages):
    - Previous (`\d`): `" ½"` stayed glued as one piece, merging `(Ġ, Â)` before `(Â, ½)` -> `[3351 ('ĠÂ'), 138 ('½')]`.
    - Fixed (`\p{N}`): `" ½"` splits into `[" ", "½"]` -> `[216 ('Ġ'), 16738 ('Â½')]`, matching `llama.cpp @ eada89c`'s `unicode_regex_split` across all `303,415 / 303,415` tokens.
- **Impact on `experiments/lattice-split-smollm2-2026-11-17`:**
  - `reference.out` scores passages `0..39` (tokens `0..20,479`): **`0 / 20,480`** tokens differ.
  - `results.jsonl` (`18/18` scored arms) scores passages `0..15` (tokens `0..8,191`): **`0 / 8,192`** tokens differ.
  - `layer_error.out` scores passages `0..1` (tokens `0..1,023`): **`0 / 1,024`** tokens differ.
  - **Conclusion:** **Zero (`0/18`) committed scored rows are affected or superseded**, so no experiment record files are modified or regenerated.

## Changes

- `shape/npforward.py`:
  - Added stdlib `_split_unicode_numbers(text)` matching `unicodedata.category(ch)[0] == "N"` (`Nd | Nl | No`, rejecting non-`str` / `str` subclasses with `TypeError`) and wired it into `Tokenizer.encode` in place of `_DIGIT` / `str.isdigit()`.
  - Updated the module docstring to document `\p{N}` splitting, `unicodedata.unidata_version` vs `llama.cpp @ eada89c` Unicode 15.1 scope, and the `wiki.test.raw` passage-466 audit.
  - Note: intentionally uses `unicodedata.category(ch)[0] == "N"` rather than `str.isnumeric()`, because `str.isnumeric()` over-matches `91` `Lo` CJK ideographs (e.g., `五`, `二`) that `llama.cpp` classifies as `\p{L}`, not `\p{N}`.
- `shape/test_npforward.py`:
  - Added regression tests covering `Nd`, `Nl` (Roman numerals `Ⅱ`/`Ⅲ`, `〇`), `No` (`½`, `²`, `①`), exact reproduction of the `4 ½` (`[Ġ, Â½]` vs `[ĠÂ, ½]`) and `km²` BPE boundary splits, `Lo` CJK numeric ideographs staying non-`\p{N}`, exhaustive `1,114,112`-codepoint `\p{N}` parity (`>= 1800` threshold portable across Python 3.11–3.14 / Unicode 14.0–16.0 plus explicit `Nd`/`Nl`/`No` inclusion and `Lo` exclusion assertions), empty/multi-digit runs, unpaired surrogate fail-closed rejection, and strict `str` type checking.

## Verification

- 3-mode isolated tests (`-I -B`, `-I -O -B`, `-I -B -W error` on `shape/test_npforward.py`) and 3-mode repo command (`-B`, `-O -B`, `-B -W error` on `-m unittest shape/test_npforward.py`): **`11/11 OK`** across all 6 modes (`0` warnings), plus Python 3.13 / Unicode 15.1 (`1,831` `\p{N}` codepoints) portability check.
- Existing repository record checks (`checks/claim_ledger.py`, `checks/number_trace.py`, `checks/plan_before_data.py`): all exit `0` (confirming repo records remain unbroken; they do not exercise `shape/npforward.py` internals).
- Live diff-line mutation testing (`aletheia mutate --max-mutants 0`) on `shape/npforward.py`: **`1/1` (`100.0%`)** KILLED (`0` diff-line AST `BoolOp`s), plus exhaustive comparison-operator mutation sweep on `_split_unicode_numbers` (`10/10`, `100.0%` KILLED).
- `aletheia audit-check --strict-ancestors --safety-scan` on `shape/npforward.py` and `shape/test_npforward.py`: **`PASS`** (`0` bare asserts, `0` leaks, `0` CRLF, `0` pycache).
