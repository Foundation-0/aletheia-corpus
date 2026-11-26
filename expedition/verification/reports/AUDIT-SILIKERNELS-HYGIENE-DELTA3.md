# External & Deterministic Delta-3 Audit — `silikernels` Issue `#5`/`#9`/`#11` Hygiene (`#4114`)

- **Timestamp (UTC):** `2026-11-26T19:48:00Z`
- **Target Repo & Commit:** `publish/silikernels-issue5-9-11-hygiene` (`fix/issue-5-9-11-hygiene @ 0f3ea82d13ff42229f08fa57a81b1912c413fb11`, `TREE = 2b86ac7992f83270fbb1cc8c22ff02630f8965d7`, strict `+1` off `958bc04deeaeeae5cd26eb33e4fd9f8443e8b31f`, `git merge-tree --write-tree origin/main HEAD` -> `RC=0`, `7` files)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator: `grok 1.0.92` (`grok-4.7-build-fast`, read-only archive snapshot, `5,815 B`, `RC=0` — disjoint from Delta-2 `hermes v0.23.4`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `aletheia audit-check --strict-ancestors`, `3× -I` CLI & R5 suite, dual `aletheia mutate`, `10`-site `BoolOp` sweep, live `--repo-root` CLI probes, and GitHub Action SHA inspection
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 0`)

---

## 1. Audited Artifact SHA-256 Manifest (`7` Files)

| File | SHA-256 |
|---|---|
| `.github/workflows/ci.yml` | `216a31f03f737c3ea02ecdfc4a978d73a49adb436e6c58ed2b2fe7031905e696` |
| `.github/workflows/verify-holosphere-kernels.yml` | `738ffa1fae366657680f77b843ae72c29598877741ae05014ce91658092ba00c` |
| `Makefile` | `3777efd60bd945ab0152511ad26a136d5fa520d733dd18d7d01e9706422c4885` |
| `README.md` | `034ba817e3cbeed40fec4bc6a1218652c0c17b0fcdb56ac1f83b0f4095d6bfcc` |
| `cpu/avx512/README.md` | `b9fe155000c038bbfca977394089f32077172f6bf2cb46e6e2eb5fb0e60bd714` |
| `verify/check_readme_figures.py` | `015de19ddb2648eb23f54e4f92bf391646b73e2ffaaa37674731de3e8eafc922` |
| `verify/test_check_readme_figures_r5.py` | `04908be548034e3d134a882f70c2ff5ac4b85ede113c5585f0fbebe7cefd8c39` |

---

## 2. Deterministic, Mutation, & Live Probe Matrix (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean) |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded --scripts verify/check_readme_figures.py verify/test_check_readme_figures_r5.py` | **`PASS`** (`passed: True`) |
| `3× -I` CLI Parity | `python3 {-I -B, -I -O -B, -I -B -W error} verify/check_readme_figures.py --json` | Bit-identical stdout SHA-256 `1cda21075909807e00037fccdbf1bbd39f4d84b47191b9e15909103114006842` ×3 (`summary_sha256 = 9ca0b773da331204ca61a1db7cd699a4ae5fb8ab1c27d4bb3c7f259376a252d0`) |
| R5 Test Suite | `python3 {-I -B, -I -O -B, -I -B -W error} verify/test_check_readme_figures_r5.py` | **`3/3 OK ×3`** (`16.525s`, `17.201s`, `17.291s`) |
| Dual `aletheia mutate` | `mutate verify/check_readme_figures.py --max-mutants 0 --timeout 30 --workers 4` (`default` & `--guards require_ok`) | **`49/49 = 100.0%` KILLED** (`default`) & **`49/49 = 100.0%` KILLED** (`require_ok`), `0` survived |
| Whole-File AST `BoolOp` Sweep | Direct `and <-> or` sweep across `verify/check_readme_figures.py` | **`10/10 = 100.0%` KILLED** (`0` survived) |
| Live `--repo-root` Policy & Safety Probes | Fenced `<!-- comment -->` (`RC=0`, `181` total figures = `93 + 80 + 8`), `&#50;`/`&#109;` HTML entity energy evasion (`RC=2`), `2.25 A at 20 V` (`RC=2`), `FP16 1.29 TB/s` (`RC=2`), `10 TFLOPS FP16` (`RC=2`), FIFO (`ERR_NOT_REGULAR`), ancestor symlink (`ERR_SYMLINK`), invalid UTF-8 (`ERR_BAD_UTF8`), `400`-digit `OverflowError` (`ERR_BAD_RECEIPT`) | All probes match exact fail-closed contract (`RC=0` on legitimate fenced HTML comment, `RC=2` zero tracebacks on all 8 negative probes) |

---

## 3. Closure of Prior Delta-2 Findings

1. **Prior MED #1 (`main()` UTF-8 / `EPIPE` / `OSError` / `OverflowError`):** Closed (`verify/check_readme_figures.py:142-145,:245-249,:1683-1686,:1838-1849`; R5 broken stdout/stderr, UTF-8, `400`-digit tests verified `:81-98,:204-217,:343-403`).
2. **Prior MED #2 (HTML entities, CommonMark escapes, linear fenced-comment parser):** Closed (`:109-110,:282-370,:1653-1663,:1808-1812`; policy scans raw, visible, and normalized text while `_strip_html_comments` parses fences/inline spans cleanly in $O(n)$).
3. **Prior MED #3 (40-hex GitHub Action SHAs & `set -euo pipefail`):** Closed (`.github/workflows/ci.yml:15,:19-29` & `.github/workflows/verify-holosphere-kernels.yml:23-27,:34,:42,:48`; `actions/checkout@11d5960a...` `v4.4.0` & `actions/setup-python@a26af69b...` `v5.6.0` verified, `sk-(proj-)?` hygiene grep checked).
4. **Prior MED #4 (`voltage_current_pair` & `fp16_equiv_throughput_ci`):** Closed (`:76-87` + live `--repo-root` rejections `2.25 A at 20 V`, `FP16 1.29 TB/s`, `10 TFLOPS FP16`).
5. **Prior LOW #5 (`dir_fd` traversal & `181` pinned figures):** Closed (`:166-224` component walk refusing ancestor/leaf symlinks + FIFO `O_NONBLOCK` `S_ISREG`; `93` root + `80` AVX-512 + `8` cross-receipt counts = `181` total figures).

---

## 4. Verdict

**`PASS`** — All `5/5` Delta-2 findings verified closed across code, live policy/hardening probes, `49/49` dual mutation, `10/10 BoolOp`, `3× -I`, `audit-check`, and disjoint `grok-4.7-build-fast` external audit (`0` open findings). Ready to ship (`#4087`).
