# Clean-Room Peer Review — `Foundation-0/bayt-al-hikma#2` (`4ea526fc`)

**Reviewed PR:** `Foundation-0/bayt-al-hikma#2` (`outside/independent-recount` -> `main`, Draft, author `@orda-aska`)  
**Reviewed Commit:** `4ea526fc2b77f5b4bc2fa37070664af468da0fca` (base `a6e043e944da7cde932d7299a22c3cdd31e20154`; `43` added files, `+3,659` lines under `verification/outside-recount/`: `README.md`, `12` `.py` files, `30` saved outputs in `outputs/`)  
**Clean-Room Environment:** Python `3.14.8` on `Linux 7.2.15-1-omarchy x86_64`, isolated read-only archive snapshot, all `9/9` primary corpora fetched and SHA-256 verified via `python3 -I -B -W error fetch_corpora.py --dest <external_dir>`.

---

## Summary & Assessment

Thank you `@orda-aska` for contributing a genuinely independent, zero-shared-code pure-stdlib recount and stress-test suite for the merged PR `#1` studies. The core verification work is strong and clean:

- **Hygiene & Scope (`aletheia 2.0.0`):** `aletheia audit-check verification/outside-recount --strict-ancestors --safety-scan --json` returned **`PASS`** (`43` files scanned, `12` `.py`, `0` CRLF, `0` `__pycache__`, `0` local path leaks, `0` syntax errors, `0` bare `assert` statements, `0` unseeded RNG warnings, `0` ancestor permission findings across `8` checked dirs, `0` safety findings). Zero copyrighted corpus text is committed.
- **Independent Recount Parity:** Both full recount scripts (`recount2.py` `65/65` and `recount2b.py` `34/34`) and all fast analysis/mutation scripts (`holm_tables.py`, `lineage_probes.py`, `sens.py`, `mutate2.py`, plus `retract_search.py` when corpora live outside the repo root) reproduced the committed `outputs/` **byte-for-byte** under Python `3.14.8` Linux.
- **Concrete Value Surfaced for `main`:** `mutate2.py` (`45/47` caught) prompted a deeper audit of `en_content_stems` on merged `main`: while mutating *only* the pre-strip `len(w) < 4 -> < 3` guard (`N5c`/`N5l`) turns out to be a semantically equivalent mutant across all English tokens (no suffix rule fires on 3-letter words, so the active post-strip `len(w) >= 4` guard still drops them), inspecting `en_content_stems` exposed real non-equivalent test gaps in the active post-strip guard, pre-strip stopword guard, and `arabic-lexicon` suffix boundaries — all `14/14` of which are now closed in follow-up PR [`Foundation-0/bayt-al-hikma#3`](https://github.com/Foundation-0/bayt-al-hikma/pull/3) (crediting PR `#2`!). In `mutate2.py`, targeting the active post-strip `len(w) >= 4 -> >= 3` guard (or both `4 -> 3` guards together) makes `N5c`/`N5l` genuinely non-equivalent. Meanwhile `sens.py`, `holm_tables.py`, `variant_basmala.py`, and `nulls2.py` (including the stem-count-matched quartile control and `B=2000` Pickthall `Erj` rejection at `0.0430` vs. `wzn` non-rejection) add durable quantitative stress-testing.

I found **two concrete reproducibility bugs** (both live-reproduced below) plus a small set of low-severity polish nits. Once **Findings 1 and 2** are fixed and `outputs/ast_scan_*.txt` is regenerated, this looks ready to mark ready for review and merge.

---

## 1. Independent Replay Matrix

First, all `30` committed files in `outputs/` satisfy internal 3-mode byte identity (`*_Ib.txt == *_IOb.txt == *_IbWerror.txt` for all `10/10` scripts).

| Script | Modes Run Locally | Result vs. Committed `outputs/` | SHA-256 (first 16 hex) |
|---|---|---|---|
| `holm_tables.py` | `-I -B`, `-I -O -B`, `-I -B -W error` | **3/3 BYTE-EXACT** | `cb565681985c59ab` |
| `lineage_probes.py` | `-I -B`, `-I -O -B`, `-I -B -W error` | **3/3 BYTE-EXACT** | `280a73344d8b8989` |
| `sens.py <dir>` | `-I -B`, `-I -O -B`, `-I -B -W error` | **3/3 BYTE-EXACT** | `a907ac98c30a7c5a` |
| `mutate2.py <scratch>` | `-I -B`, `-I -O -B`, `-I -B -W error` | **3/3 BYTE-EXACT** (`47 tried, 45 caught, 2 survived`) | `9637fbfccf8f2f20` |
| `recount2.py <dir>` | `-I -B` | **BYTE-EXACT** (`checks=65 match=65 diff=0`) | `aea3486813cea8bb` |
| `recount2b.py <dir>` | `-I -B -W error` | **BYTE-EXACT** (`checks=34 match=34 diff=0`) | `ae3f9aab3c2a6c42` |
| `retract_search.py` (external `<dir>`) | `-I -B`, `-I -O -B`, `-I -B -W error` | **3/3 BYTE-EXACT** | `7f2c07ac7c174f80` |
| `retract_search.py` (`./corpora` in repo root) | `-I -B` | **DIFFERS (`34` diff lines)** — see **Finding 2** | — |
| `ast_scan.py` | `-I -B`, `-I -O -B`, `-I -B -W error` | **DIFFERS (`3/3` self-identical, shifted dir order)** — see **Finding 1** | got `3609bb54c0067488` vs. exp `290b466b3446010c` |
| `variant_basmala.py <dir> 10` *(reduced draws)* | `-I -B`, `-I -O -B`, `-I -B -W error` | **3/3 self-identical** (`69c24bc5906efa3c`); all deterministic counts (`basmala=4`, `112/112` verse-1 starts, `77,881` vs. `77,433` tokens, all `6` `obs W10/20/40` rows) match `outputs/variant_basmala_Ib.txt` (`9770587024455170`) | `69c24bc5906efa3c` *(at `ND=10`)* |
| `nulls2.py <dir> 5` *(reduced draws)* | `-I -B`, `-I -O -B`, `-I -B -W error` | **3/3 self-identical** (`ed47c2fe5ad86885`, `112` lines, `nulls2 done`); all `57/57` deterministic `obs=`/`D=` values match `outputs/nulls2_Ib.txt` (`25faec4c1dbc2f1b`, `0` diffs) | `ed47c2fe5ad86885` *(at `ND=5`)* |

*(Scope disclosure: full `variant_basmala.py <dir> 500` and `nulls2.py <dir> 2000` Monte Carlo draw counts were not re-executed to completion here due to ~20 min CPU budget on a shared 2-core host; both scripts were verified at reduced draw counts for `-I -B` / `-I -O -B` / `-I -B -W error` bit-identity and exact deterministic observation parity, while committed `outputs/` internal 3-mode hash identity was verified across all `30/30` files.)*

---

## 2. Findings

### Finding 1 [MED] — `ast_scan.py:4` non-deterministic `os.walk` directory order breaks cross-filesystem byte parity

In `verification/outside-recount/ast_scan.py:4-7`:

```python
for root, _d, fs in os.walk(RR):
    if "/.git" in root or "/verification" in root:
        continue
    for f in sorted(fs):
```

Filenames (`fs`) are sorted, but subdirectories (`_d`) are never sorted. Because `os.walk()` yields directories in raw filesystem traversal order, running `ast_scan.py` on Linux ext4/tmpfs visits `polymath-lineage/` ahead of `arabic-lexicon/` and `arabic-continuum/`, producing a live diff against `outputs/ast_scan_{Ib,IOb,IbWerror}.txt` (`3609bb54c0067488` vs. committed `290b466b3446010c`) even though all 12 file counts and `total bare assert statements: 0` match identically.

**Suggested fix:** Prune and sort `_d` in place (see Finding 2 below, which also resolves this in one line), then regenerate `outputs/ast_scan_{Ib,IOb,IbWerror}.txt`.

---

### Finding 2 [MED] — Following `README.md:14` (`./corpora` in repo root) breaks `retract_search.py` parity and bloats `mutate2.py`; absolute-path `"/verification"` filter silently skips clones under any `verification/` ancestor

1. **`retract_search.py` scans `./corpora` (`README.md:14` vs. `retract_search.py:7`):**
   `README.md:14` instructs rerunning users:
   ```
   python3 fetch_corpora.py --dest ./corpora
   ```
   which places `9.7M` (`10,084,822` bytes) of `.txt` corpora at `./corpora` inside the repository root. However, `retract_search.py:7` skips only `"/.git"` and `"/verification"`, not `"/corpora"`. Reproducing the README workflow literally produces a **34-line diff** against `outputs/retract_search_Ib.txt`:
   - `unseen/held-out` jumps from **`15` hits to `90` hits** (`+75` false hits from `corpora/tanzil-en.pickthall.txt` and `corpora/tanzil-en.sahih.txt`), and
   - `novel` (`(?i)\bnovel\b|first`) jumps from **`16` hits to `101` hits** (`+85` false hits from the two English translations).
2. **`mutate2.py:75` copies `./corpora` 47 times:**
   `mutate2.py:75` runs:
   ```python
   shutil.copytree(SRC, d, ignore=shutil.ignore_patterns(".git", "verification"))
   ```
   Omitting `"corpora"` copies `9.7M` (`10,084,822` bytes) 47 times (~`474 MB`) into the uncleaned scratch directory when `./corpora` exists at the repository root.
3. **Absolute-path `"/verification" in root` trap (`ast_scan.py:5`, `retract_search.py:7`):**
   Both scripts test `if "/.git" in root or "/verification" in root:` against the **absolute** `root` path rather than path components relative to `RR`. If a user clones the repository inside any parent directory named `verification` (reproduced in a clean archive at `.../verification/clone_test`), every directory matches `"/verification" in root`:
   - `ast_scan.py` silently scans `0` files and prints only `total bare assert statements: 0`, and
   - `retract_search.py` prints `0 hits` for all `14` patterns (`14` lines total).

**Suggested fix:**
- In both `ast_scan.py:4-6` and `retract_search.py:6-8`, prune `_d` in place relative to the walk (and sort `_d` for deterministic cross-OS ordering):
  ```python
  for root, _d, fs in os.walk(RR):
      _d[:] = sorted(d for d in _d if d not in {".git", "verification", "corpora"})
  ```
  *(This simultaneously fixes Finding 1's directory ordering, excludes `./corpora`, and eliminates the ancestor-path trap — and also prevents `os.walk` from descending into `.git/`.)*
- In `mutate2.py:75`, add `"corpora"` to `shutil.ignore_patterns(".git", "verification", "corpora")`.

---

### Finding 3 [LOW] — Minor summary, CLI ergonomics, and hygiene nits

1. **`README.md:65` (`sens.py` summary band):** States *"The 7-root Sahih loss is 50.9% under the repository's rule and 24.3% to 64.0% under three other rules"*, whereas `outputs/sens_Ib.txt` actually evaluates **five** alternative rules spanning **`6.3%` to `64.0%`**: `min length 3` (`8.0%`), `min 3, no stoplist, no suffixes` (`6.3%`), `no stoplist` (`24.3%`), `min length 5` (`56.5%`), and `no suffix stripping` (`64.0%`) — with the `12`-root cross-minus-same gap staying positive (`+0.0412` to `+0.3624`) across all six rows. Clarifying that `24.3%–64.0%` is the three `min_len >= 4` rules (or stating the full `6.3%–64.0%` 5-rule range) keeps the README table aligned with `outputs/sens_Ib.txt`.
2. **`rc2_common.py:11` missing `<dir>` argument:** Omitting `<dir>` silently sets `CORP = ""` and fails with `FileNotFoundError: '/arabic_morphology_quranic-corpus/quranic-corpus-morphology-0.4.txt'` rather than a usage error (compare `mutate2.py:10-11`).
3. **`nulls2.py:26` & `:174`:** `band()` uses float literals `int(0.025 * n)` and `int(0.975 * n) - 1` (compare exact integer `(B * 25) // 1000` in `recount2.py:221`), and line `174` hardcodes the six inclusio `ge` counts (`30, 50, 48, 11, 6, 64`) instead of reading them from `FA["ring_metrics"]["delta_nulls"]`.
4. **Minor dead code / stale docstring:** unused `import glob` (`retract_search.py:1`), unused `import json` and stale `out2/scratch` reference in docstring (`mutate2.py:1-2`), unused `import random` (`sens.py:66`), unused `m = multishuffle_one = None` (`recount2.py:158`), unused `adx = R.holm(...)` (`recount2b.py:291`), and unused `root_l = {}` (`variant_basmala.py:55`).

---

## Recommendation

Strong, thorough independent verification package. Fixing **Findings 1 and 2** (in-place sorted `_d[:]` pruning of `.git`/`verification`/`corpora` in `ast_scan.py` and `retract_search.py`, adding `"corpora"` to `mutate2.py:75`, and regenerating `outputs/ast_scan_*.txt`) will make the README rerun workflow 100% deterministic across filesystems and checkout paths. Happy to approve once those two fixes land!
