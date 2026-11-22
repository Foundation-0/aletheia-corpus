# Clean-Room Verification Peer Review — `Moissanite-Labs/siliquant#12` (`20d13d5`)

> **Target PR:** `Moissanite-Labs/siliquant#12` (`bayan/charming-gates-jlas14` @ `20d13d5fa9c5fb2333b8faa0360a90caa1e0a43f`, base `main` @ `67b29a4e18cd5d93e1f3701a34030f2e089e7312`, `MERGEABLE`).
> **Prior Review Context:** At `3333c429add8a38b81b59df5a778f54559b7eed9`, `@orda-aska` issued `CHANGES_REQUESTED` for **one Required item only** (`shape/design.out` stale on 3 SmolLM2 scored KL rows) plus **seven Optional code/doc polish items**. Commits `1e2b65d` (*"Review of pull request 12: refresh shape/design.out, and seven smaller points"*) and `20d13d5` (*"Checks re-run after the review fixes: all three exit 0"*) address the review directly (`7` files changed, `+153 / -17` lines).
> **Execution Environment & Scope:** Strictly read-only clean-room checkout of `20d13d5` on Linux (`Python 3.14.8`, `numpy 2.5.4`, `0` edits to local clone, `0` GitHub writes executed).

---

## 1. Executive Verdict

**Recommendation: APPROVE / READY TO MERGE (zero blocking issues).**

Every Required and Optional item from `@orda-aska`'s `3333c42` review has been closed cleanly in `1e2b65d` + `20d13d5`, and all live unit test suites (`175/175`), repository integrity checks (`3/3`), and committed experiment summary scripts (`17/17` byte-for-byte) reproduce cleanly at `20d13d5`.

---

## 2. Observed Clean-Room Rerun Receipts (`20d13d5`)

### 2.1 Core Unit Test Suites (`175 / 175` PASS)
- **`shape/`** (README command `python3 -B -m unittest shape/test_shapelib.py shape/test_certified.py shape/test_ballindex.py shape/test_ballpack.py shape/test_ballformula.py shape/test_ggufread.py shape/test_npforward.py`): **`Ran 75 tests` — `OK`** (`37.98s`).
- **`perm/`** (`python3 -B -m unittest discover -s perm -p "test_*.py"` / `perm/test_permlib.py`): **`Ran 43 tests` — `OK`** (`92.55s`).
- **`persist/`** (`python3 -B -m unittest persist/test_persist.py`): **`Ran 19 tests` — `OK`** (`0.76s`).
- **`lattice/`** (`python3 -B -m unittest lattice/test_lattices.py`): **`Ran 38 tests` — `OK`** (`106.8s`).
- **Additional standalone demo check:** `python3 -B perm/demo.py` reproduces `perm/demo.out` **byte-for-byte (`0` diff lines)**.

### 2.2 Repository Integrity Checks (`3 / 3` Exit `0`)
- **`checks/number_trace.py`:** Exits **`0`**, reproduces `checks/number_trace.out` **byte-for-byte (`0` diff lines)**.
- **`checks/claim_ledger.py`:** Exits **`0`**, reproduces `checks/claim_ledger.out` **byte-for-byte (`0` diff lines)** (`Rows that break a rule: none`).
- **`checks/plan_before_data.py`:** Exits **`0`**, confirms `0` records with data committed before their first plan across all **`23`** experiment records. Diff vs. committed `checks/plan_before_data.out` is **solely line 2 (`head 1e2b65d` -> `head 20d13d5`)**, which is inherent to committing the output of `git rev-parse --short HEAD` in `20d13d5`.

### 2.3 Experiment Summary Reproducibility (`17 / 17` Byte-for-Byte)
- Every committed `experiments/*/summary.py` (`17 / 17`) exits `0` and reproduces its sibling `results.out` **byte-for-byte (`0` mismatches)**.

---

## 3. Closure Check Against `@orda-aska`'s `3333c42` Review (`1` Required + `7` Optional)

| Review Item (`3333c42`) | Status at `20d13d5` | Direct Verification Evidence |
|---|---|---|
| **Required #1:** Refresh stale `shape/design.out` (3 missing SmolLM2 KL rows) | **CLOSED** | `git diff 3333c42..20d13d5 -- shape/design.out` updates the exact 3 rows: `EBG128:b560s16` (`0.0609`), `ZBG128:b560s16` (`0.0560`), and `EBG128:b504s8` (`0.1183`), matching `experiments/README.md` (`model-output-smollm2-2026-11-17`) and `notes/issue10-followup.md`. *(Scope note: `shape/design.py` builds 4.5M+ entry pure-Python ball tables and runs >20 min single-core, so the 3 updated rows were cross-checked directly against the diff and committed SmolLM2 experiment records rather than re-running `shape/design.py` end-to-end.)* |
| **Optional #1:** `shape/ballpack.py` global C table when multiple `Format` instances coexist | **CLOSED** | Added `_live` tracking and `Format._use()` before `zb_rank`, `zb_unrank`, and `zb_decode` (`timing`), verified by new `test_two_formats_alive_do_not_read_each_others_table` interleaving `(32, 136, 16)` and `(8, 16, 16)`. |
| **Optional #2:** `shape/ballpack.py` `Format.read` malformed-file validation | **CLOSED** | Added `need(size, what)` bounds checks, header bounds (`1 <= n <= 4096`, `steps >= 1`), UTF-8 name error conversion, `cols % n == 0`, unknown-flag rejection, strict rising `keep` validation, and trailing-byte rejection (`at != len(blob)`), covered by new `test_a_bad_file_is_refused_with_one_kind_of_error` (12 truncation cuts + 5 header/body corruptions). |
| **Optional #3:** `shape/ballpack.py` scale-range floor documentation | **CLOSED** | Documented explicitly in `shape/ballpack.py:26-29` (`255 / steps` factors of two under `top`, ~63,000 at `steps=16`; blocks below floor round at the floor so `encode()` and `decode()` remain bit-consistent). |
| **Optional #4:** `shape/ballpack.py` compiled `.so` path out of shared `/tmp` | **CLOSED** | Moved shared library cache to `_build_dir()` (per-user `$XDG_CACHE_HOME/siliquant` or user `.cache/siliquant`, mode `0700`, with `tempfile.mkdtemp` fallback), verified by `_private()` ownership/`0o022` check + atomic `os.replace`, tested by `test_the_compiled_coder_is_loaded_from_a_directory_of_this_user_alone`. |
| **Optional #5:** `TestDesign` placed below `if __name__ == "__main__"` in `shape/test_ballformula.py` | **CLOSED** | Moved `if __name__ == "__main__": unittest.main()` to the bottom of `shape/test_ballformula.py` so `TestDesign` runs under direct invocation as well as discovery. |
| **Optional #6:** Missing `shape/` test modules in `README.md` command | **CLOSED** | `README.md:34` now lists all 7 `shape/` test modules (`test_shapelib.py`, `test_certified.py`, `test_ballindex.py`, `test_ballpack.py`, `test_ballformula.py`, `test_ggufread.py`, `test_npforward.py`), all 75 tests passing. |
| **Optional #7:** Digit-splitting rule explanation in `shape/npforward.py` | **CLOSED** | Documented in `shape/npforward.py:10-17`, citing `llama.cpp` (`src/llama-vocab.cpp @ eada89c`) `"smollm"` pre-tokenizer and explicitly noting the 1 non-ASCII number character out of 20,680 in wikitext-2 test. |

---

## 4. Non-Blocking Follow-Up Notes (Not Blockers for Merge)

1. **`shape/ballpack.py` `Format.read` non-finite `top` edge case (reproduced live):** While `Format.read` cleanly refuses truncated files, invalid headers, bad flags, bad `keep` indices, and trailing bytes with `ValueError`, patching the 2-byte `<f2` `top` field (offset `40`) to IEEE-754 `NaN` in a crafted `.sqbp` file is currently accepted without error and decodes to an all-`NaN` matrix (`decoded_all_nan=True`). Guarding `if not np.isfinite(top) or top <= 0:` (and finiteness of `colscale` / `kept` when present) is a 3-line hardening that can land in any follow-up PR.
2. **Static hygiene (`aletheia v2.0.0 audit-check --safety-scan` on `20d13d5`, `329` files / `107` `.py` / `16` `.json` + `29` `.jsonl`):** `0` CRLF files, `0` `__pycache__`, `0` local-path leaks, `0` syntax errors, `0` unseeded RNG warnings. The `1e2b65d` / `20d13d5` review-fix diff itself introduces `0` hygiene or safety findings (the only scanner notices are pre-existing across historical experiment files outside the review diff).

---

## 5. Bottom Line

`bayan/charming-gates-jlas14` at `20d13d5` resolves `@orda-aska`'s single Required item and all 7 Optional items cleanly, passes `175/175` core unit tests, `3/3` repository integrity checks, and `17/17` byte-identical experiment summary scripts, and is ready to merge.
