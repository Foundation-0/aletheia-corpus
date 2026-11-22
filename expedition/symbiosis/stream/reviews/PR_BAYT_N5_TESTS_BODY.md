## Summary

Follow-up regression tests prompted by `@orda-aska`'s independent mutation audit in [`Foundation-0/bayt-al-hikma#2`](https://github.com/Foundation-0/bayt-al-hikma/pull/2) (`verification/outside-recount/mutate2.py`, `N5c_english_min_len_3` and `N5l_english_min_len_3`).

Zero changes to either oracle (`arabic_continuum_oracle.py`, `arabic_lexicon_oracle.py`), either audit runner, or any committed JSON certificate; updates only the two R5 test suites and their two pinned test-file digests in `verify_all_standalone.py` (`3 files changed, +22/-2`, commit `079f451a`).

---

## Root-Cause Analysis of `N5c` / `N5l` & Real Gaps Closed

In both `arabic-continuum/arabic_continuum_oracle.py:339-360` and `arabic-lexicon/arabic_lexicon_oracle.py:333-354`:

```python
for w in EN_WORD_RE.findall(text.lower()):
    if len(w) < 4 or w in EN_STOPWORDS:        # pre-strip guard (mutated alone by N5c/N5l)
        continue
    if len(w) >= 7 and w.endswith("ing"): ...
    elif len(w) >= 6 and w.endswith("ed"): ...
    elif len(w) >= 6 and w.endswith("es"): ...
    elif len(w) >= 5 and w.endswith("s"): ...
    if len(w) >= 4 and w not in EN_STOPWORDS:  # active post-strip length & stopword guard
        out.add(w)
```

1. **Why `N5c` / `N5l` in PR `#2` `mutate2.py` survived on `main` (Equivalent Mutant):**
   Mutating *only* the pre-strip check `if len(w) < 4 or w in EN_STOPWORDS:` to `< 3` is a **semantically equivalent mutant** for every input string (independently differential-tested across `776,071` tokens with `0` diffs): no suffix-stripping rule (`len >= 5/6/7`) fires on 3-letter words, so every 3-letter word allowed past the pre-strip guard arrives unchanged at the post-strip guard `if len(w) >= 4 and w not in EN_STOPWORDS:` and is still rejected. (In PR `#2`'s `mutate2.py`, targeting the active post-strip guard `len(w) >= 4 -> >= 3`, or mutating both `4 -> 3` guards together, turns `N5c`/`N5l` into genuine non-equivalent mutants!)
2. **Three Real Non-Equivalent Test Gaps Surfaced & Closed by This PR:**
   - **Gap 1 (`arabic-lexicon/test_arabic_lexicon_r5.py`):** Previously lacked any 3-letter non-stopword (`"cat dog sky"`), post-strip 3-letter stem (`"running mapped"`), or 4-letter `-s` word (`"gods"`), so mutating the active post-strip length guard `arabic_lexicon_oracle.py:352` (`len(w) >= 4 -> >= 3`) — or changing both guards to `3` — **survived** on `main` (`rc=0`). **Now KILLED (`rc=1`).**
   - **Gap 2 (BOTH `test_arabic_continuum_r5.py` and `test_arabic_lexicon_r5.py`):** Previously lacked any pre-strip stopword whose suffix-stripped stem is *not* in `EN_STOPWORDS` (`indeed -> inde`, `themselves -> themselv`, `whereas -> wherea`, `ourselves -> ourselv`, `yourselves -> yourselv`), so dropping `w in EN_STOPWORDS` from the pre-strip guard (`if len(w) < 4:`) **survived** in both suites on `main` (`rc=0`). **Now KILLED in both (`rc=1`).**
   - **Gap 3 (`arabic-lexicon/test_arabic_lexicon_r5.py`):** Previously lacked suffix-boundary & non-double `-ed` witnesses (`"seeing loved trees walked"` -> `{"seeing", "loved", "tree", "walk"}`), so mutating `-ing` threshold `7 -> 6`, `-ed` threshold `6 -> 5`, `-es` threshold `6 -> 5`, or unconditional double-letter collapse in `-ed` **survived** in `arabic-lexicon` (`rc=0`). **Now KILLED in both (`rc=1`).**

---

## Verification Receipts

- **Full `en_content_stems` Non-Equivalent Mutation Matrix (`14/14` KILLED in BOTH suites = `28/28` killed under `-I -O -B -W error`, baseline `rc=0`, equivalent pre-strip-only `len < 3` control `rc=0`):**
  - `M01_post_len_ge3`, `M02_both_len3`, `M03_drop_pre_stopword`, `M04_drop_post_stopword`, `M05_4char_s`, `M06_ing_len6`, `M07_ed_len5`, `M08_es_len5`, `M09_ed_uncond_dbl`, `M10_ing_uncond_dbl`, `M11_ing_no_dbl`, `M12_ed_no_dbl`, `M13_ing_len8`, `M14_es_len7` -> **`14/14` KILLED in `arabic-continuum` AND `14/14` KILLED in `arabic-lexicon`**.
- **`aletheia v2.0.0 mutate --max-mutants 0 --add-cwd`:**
  - `arabic-continuum/arabic_continuum_oracle.py`: **`78/78` (`100.0%`) KILLED**, `0` survivors, `truncated=False`.
  - `arabic-lexicon/arabic_lexicon_oracle.py`: **`92/92` (`100.0%`) KILLED**, `0` survivors, `truncated=False`.
- **4-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):**
  - `verify_all_standalone.py --json`: `rc=0`, `stderr=0B`, bit-identical `4c9ef72a0d6b33812192510d0d5d35551c0b76f70222f261af6635d60509cf9d` (`4/4` studies, `20/20` pinned files; `test_arabic_lexicon_r5.py` `135538bb...`).
  - Both Arabic R5 suites pass cleanly (`-I -O -B -W error`, zero bare `assert`s, zero floats on trust paths — floats appear only in negative `FLOAT_FORBIDDEN` rejection fixtures).
- **Hygiene & Safety (`aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`):** **`PASS`** (`24` files scanned, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` ancestor permission findings, `0` safety findings, `0` `.github/workflows/` diffs).

Credit to `@orda-aska` for building `mutate2.py` in PR `#2` and surfacing this edge case.
