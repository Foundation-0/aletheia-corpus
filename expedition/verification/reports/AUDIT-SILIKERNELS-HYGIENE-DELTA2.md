# External & Deterministic Delta-2 Audit — `silikernels` Issue `#5`/`#9`/`#11` Hygiene (`#4080`)

- **Timestamp (UTC):** `2026-11-26T18:48:00Z`
- **Target Repo & Commit:** `publish/silikernels-issue5-9-11-hygiene` (`fix/issue-5-9-11-hygiene @ 5fefde5b659da5b2fc4ac34e1794a52296744b8b`, `+1` off `958bc04deeaeeae5cd26eb33e4fd9f8443e8b31f`, `7` files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - External collaborator: `hermes v0.23.4` (`-t file --ignore-rules`, `10,075 B` read-only static audit — disjoint family from prior `#4021` external run)
  - Independent local deterministic & adversarial verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `git merge-tree --write-tree`, `aletheia audit-check --strict-ancestors`, `3× -I`, R5 tests, `aletheia mutate`, disk SHA-pin parity, and live attack repros
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Manifest (`7` Files)

| File | SHA-256 |
|---|---|
| `.github/workflows/ci.yml` | `e510c28d1439dea99acc5c1f7d486f7d95b3b5fb3fc6491332a93b7d4d368363` |
| `.github/workflows/verify-holosphere-kernels.yml` | `49163592ad0c1d22f7bb337dc707374d7265e551dbb129a520c5ccd42bec7b06` |
| `Makefile` | `3777efd60bd945ab0152511ad26a136d5fa520d733dd18d7d01e9706422c4885` |
| `README.md` | `034ba817e3cbeed40fec4bc6a1218652c0c17b0fcdb56ac1f83b0f4095d6bfcc` |
| `cpu/avx512/README.md` | `b9fe155000c038bbfca977394089f32077172f6bf2cb46e6e2eb5fb0e60bd714` |
| `verify/check_readme_figures.py` | `4f20a26ff6344f8cdde45f2f861e54805e0fe50a9ee5b066d39a59d8daf2f8b7` |
| `verify/test_check_readme_figures_r5.py` | `7916e4e63c24eb55b5dbc66550638b5ba152fb9c900b0ec38e6e81f7d6225039` |

---

## 2. Deterministic & Mutation Verification Gates (`PASS` Baseline)

| Gate | Result | Evidence |
|---|---|---|
| `git merge-tree --write-tree origin/main HEAD` | **`PASS`** | `SK_MERGE=0` |
| `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** | `status: PASS`, `passed: True` |
| `3× -I` `verify/check_readme_figures.py --json` | **`PASS`** | Bit-identical stdout SHA-256 `29b3b12262e25e56dc29e4ad7da0ec20007a30abc5a91e880e350acdbb696315` across `-I -B`, `-I -O -B`, `-I -B -W error` |
| `python3 -I -B verify/test_check_readme_figures_r5.py` | **`PASS`** | `Ran 3 tests in 7.766s` -> `OK` |
| `aletheia mutate` (`verify/check_readme_figures.py`, `--max-mutants 0 --workers 4`) | **`PASS`** | `killed = 34`, `survived = 0`, `passed = True` |
| `8` README SHA-256 pins + strict JSON + FIFO + policy patterns (live) | **`VERIFIED`** | All `8/8` `EXPECTED_EIGHT_PIN_FILES` disk hashes match `README.md`; `1e999` (`[ERR_JSON_NONFINITE]`), `1025`-digit int (`[ERR_BAD_JSON]`), dup keys (`[ERR_JSON_DUP_KEY]`), non-object root (`[ERR_JSON_OBJECT]`), and FIFO (`[ERR_NOT_REGULAR]`) fail closed; `'5 watts'`..`'5 μJ'`, `'forty-five watts'`, `'energy: 12'`, `'power 45'`, `'wattage: 45'`, `'500 MB/s FP16'` caught with `False` cleanly on `'643.29 Gw/s'`, `'18 B/32 w'`, `'3 w/o pinning'`, `'w/ tokens'`, `'j = 3'`, `'empowerment_score'` |

---

## 3. Confirmed Findings (Cross-Family Review + Live Repro)

1. **[MED] `main()` catches only `ReadmeFigureError`, leaking unhandled tracebacks on bad UTF-8 / `EPIPE` / `OSError` (`verify/check_readme_figures.py:158,:175,:191,:1511,:1515,:1545-1558`):**
   - **Live Repro:** Replacing `README.md` with invalid UTF-8 (`\xff\xfe\xfd`) exits **`RC=1` with a full Python `Traceback`** (`UnicodeDecodeError`) from `:1511`/`:1515`; closing/breaking `stdout` on `m.main(...)` raises an **uncaught `BrokenPipeError`** (`:1551`/`:1553-1558`), violating the single-line `FAIL` `RC=2` error contract. Unhandled `OSError` at `:158` (`os.fstat`)/`:175` (`os.close`) and `stderr` `OSError` at `:1548` have the same exposure.

2. **[MED] HTML character entities & Markdown escapes bypass both unique-figure matching and energy/FP16 policy; code-fence `<!--` triggers false `ERR_README_COMMENT` (`verify/check_readme_figures.py:91,:211,:1425-1450`):**
   - **Live Repro:** Appending `Duplicate: &#50;&#48;&#48; tok/s and Measured 5&#109;J total.` to `README.md` exits **`RC=0`** because entity/escape encodings render visibly on GitHub while remaining invisible to raw-and-comment-stripped regexes. Conversely, placing literal `<!--` inside a Markdown fenced code block (` ```\nliteral <!-- in fence\n``` `) triggers **`RC=2` `FAIL [ERR_README_COMMENT] Unclosed HTML comment in README.md`**.

3. **[MED] Workflow actions pinned by mutable tags instead of full 40-hex commit SHAs (`.github/workflows/ci.yml:15`, `.github/workflows/verify-holosphere-kernels.yml:23,:25`):**
   - Observed verbatim: `uses: actions/checkout@v4` (`ci.yml:15`, `verify-holosphere-kernels.yml:23`) and `uses: actions/setup-python@v5` (`verify-holosphere-kernels.yml:25`) remain tag-pinned.

4. **[MED] Energy/FP16 guard gaps for reversed-order `FP16`, FLOP/s throughput, and `V`/`A` pairs (`verify/check_readme_figures.py:54-89`):**
   - **Live Repro:** `'FP16 1.29 TB/s'`, `'2.25 A at 20 V'`, and `'10 TFLOPS FP16'` all produce **`hits=[]`** (`FORBIDDEN_README_PATTERNS` requires numeric units before `fp-16` and covers only `TB/s|GB/s|MB/s`, not `V*A` or `FLOP/s`).

5. **[LOW] Unpinned prose figures, ancestor symlink follow, shell `-u`, & grep pattern/ReDoS nits (`README.md:13-29`, `.github/workflows/*.yml:21,:48,:67-69,:33-37`, `verify/check_readme_figures.py:91,:143-152`):**
   - Parent/grandparent symlinks are followed live (`SK_GP_SYMLINK: FOLLOWED` on `read_regular_bytes` due to TOCTOU / leaf-only `O_NOFOLLOW`); workflow grep `sk-[A-Za-z0-9]{20}` misses `sk-proj-...`; workflow test steps omit `-u`; `_HTML_COMMENT_RE` (`<!--.*?-->` `DOTALL`) is $O(n^2)$ in repeated unclosed `<!--` markers; `README.md:13-29` (`16/16`, `15/16`, `20/20`, `23/23`, `50/50`) and `cpu/avx512/README.md:3,:7` (`10,485,760 B`, `34.27 KiB`, `seed=125001`) contain unpinned prose metrics outside the `163`-spec set.

---

## 4. Required Fixes Before Ready

- Wrap `main()` (`verify/check_readme_figures.py:1545-1558`) to catch `(UnicodeDecodeError, OSError, RecursionError)` (including `BrokenPipeError`/`EPIPE` on stdout/stderr) and convert `README` UTF-8 decoding to structured `RC=2` single-line `FAIL` output without tracebacks.
- Decode HTML character entities (and Markdown backslash escapes) on visible prose before policy/uniqueness matching while ignoring fenced/inline code blocks in unclosed-comment checks (`.github/workflows/*.yml` should also pin `@<40-hex>` SHAs, include `set -euo pipefail` + `sk-proj-`, and close reversed `FP16`/FLOP/s policy evasions).
