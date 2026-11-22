## Summary

Closes #4

Extends both Arabic R5 regression suites (`arabic-continuum/test_arabic_continuum_r5.py` and `arabic-lexicon/test_arabic_lexicon_r5.py`) to kill **all 119/119 non-equivalent `en_content_stems` / `EN_WORD_RE` / `EN_STOPWORDS` mutants** (including all 8/8 non-equivalent rows reported in `#4` across both packages, plus 13 bonus suffix/tokenizer/arbitrary-stopword mutants per package), leaving only the 2 proven-equivalent pre-strip length mutants (`len(w) < 3` and dropping `len(w) < 4`).

Zero edits to either oracle (`arabic_continuum_oracle.py`, `arabic_lexicon_oracle.py`), either audit runner, any committed JSON certificate, any report, `fetch_corpora.py`, or `.github/`; updates only the two R5 test files and their two pinned test-file SHA-256 digests in `verify_all_standalone.py` (`3 files changed, +57/-2`, commit `93eecae6`).

---

## Non-Equivalent Gaps Closed (Both Packages)

Added at `arabic-continuum/test_arabic_continuum_r5.py:332-355` and `arabic-lexicon/test_arabic_lexicon_r5.py:138-168` (zero bare `assert`s, `-I -O -B -W error` safe):

| `#4` Row / Mutant Class | Witness Input / Assertion | Expected Output (Killed Mutant Output) |
|---|---|---|
| 1. `-ing` rule tests `endswith("ng")` | `"hamstrung"` | `"hamstrung"` (mutated: `"hamstr"`) |
| 2. `-ed` branch written as `if` instead of `elif` | `"accusing"` (+ `"exceeding"`) | `"accus"`, `"exceed"` (mutated: `"accu"`, `"exce"`) |
| 3. `-es` branch written as `if` instead of `elif` | `"accursed"` | `"accurs"` (mutated: `"accur"`) |
| 4. `-s` branch written as `if` instead of `elif` | `"classes"` | `"class"` (mutated: `"clas"`) |
| 5. Tokenizer allows apostrophe (`[a-z']+`) | `"Allah's mercy"` | `{"mercy"}` (mutated: `{"allah'", "mercy"}`) |
| 6. `text.lower()` removed | `"Walked"` (+ `"Allah's mercy"`) | `{"walk"}` in **both** packages (mutated: `{"alked"}`) |
| 7. Any 1 of 87 stop-words removed from `EN_STOPWORDS` | Exact 87-word `expected_en_stopwords` parity + `en_content_stems(" ".join(sorted(expected_en_stopwords))) == set()` | `set()` and `EN_STOPWORDS == expected_en_stopwords` (`87/87` killed both behaviorally and by exact set equality) |
| 8. Word added to `EN_STOPWORDS` (`"mercy"` or any arbitrary word) | `"Allah's mercy"` -> `{"mercy"}` + exact 87-word `EN_STOPWORDS == expected_en_stopwords` | Both behavioral `"mercy"` check and exact 87-word set equality fail on any added word |
| Bonus: `-ed` `endswith("d")` / `endswith("e")`, `-es` `endswith("s")` / `endswith("e")`, `-ing` `endswith("in")` / `endswith("g")`, tokenizer `[a-z0-9]+` / `[a-z-]+` / `[a-z_]+` | `"reward justice certain"` and `"alpha-beta_gamma 1234"` | `{"reward", "justice", "certain"}` and `{"alpha", "beta", "gamma"}` |

---

## Verification Receipts

- **Full 121-Mutant In-Memory Sweep (`python3 -I -O -B -W error`, both packages):**
  - `arabic-continuum`: **`119/119` non-equivalent mutants KILLED (`119/121` total, `0` non-equivalent survivors)**; sole 2 survivors are the 2 proven-equivalent pre-strip length mutants (`EQ01_pre_len_lt3`, `EQ02_drop_pre_len`). Bonus extended sweep: **`13/13` KILLED** (`12` code/regex + `1` arbitrary stopword addition).
  - `arabic-lexicon`: **`119/119` non-equivalent mutants KILLED (`119/121` total, `0` non-equivalent survivors)**; sole 2 survivors are the 2 proven-equivalent pre-strip length mutants (`EQ01_pre_len_lt3`, `EQ02_drop_pre_len`). Bonus extended sweep: **`13/13` KILLED** (`12` code/regex + `1` arbitrary stopword addition).
- **4-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):**
  - `verify_all_standalone.py --json`: `rc=0`, `stderr=0B`, bit-identical `4c9ef72a0d6b33812192510d0d5d35551c0b76f70222f261af6635d60509cf9d` across all 4 modes (`PASS`, `4/4` studies, `20/20` pinned files).
  - All 4 standalone R5 test suites (`arabic-continuum`, `arabic-lexicon`, `polymath-lineage`, `veins-and-branches`) pass across all 4 `-I` modes (`16/16` runs `rc=0`).
- **`aletheia v2.0.0 mutate --work-root . --max-mutants 0 --add-cwd`:**
  - `arabic-continuum/arabic_continuum_oracle.py`: **`78/78` (`100.0%`) KILLED**, `0` survived, `truncated=False`.
  - `arabic-lexicon/arabic_lexicon_oracle.py`: **`92/92` (`100.0%`) KILLED**, `0` survived, `truncated=False`.
- **`aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`:** **`PASS`** (`24` files scanned, `12` `.py`, `4` `.json`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` ancestor permission findings, `0` safety findings, `0` `.github/` diffs).
- **Touched File SHA-256 Digests (commit `93eecae617689bb5546f3c1b22631a001e8d14c9` on `origin/main @ c08544ff`):**
  - `arabic-continuum/test_arabic_continuum_r5.py`: `9f88ea2126424d8c130632b93818e66bda023f84e2d65ee0aadf482ebfd59a8b`
  - `arabic-lexicon/test_arabic_lexicon_r5.py`: `1cf767cc51520784e73f2487b15c68bd1ec2b1a1871065e116ac144c8d168d05`
  - `verify_all_standalone.py`: `e253cddb5e63f2506865b11a5ee45eb4c8b6c7b551678788fb9bf9dd4ab089b7`

Credit to `@orda-aska` for running the 121-mutant outside sweep and documenting the exact gaps and equivalent-mutant distinction in `#4`.
