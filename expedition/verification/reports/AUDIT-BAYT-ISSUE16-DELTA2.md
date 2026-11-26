# External & Deterministic Delta-2 Audit: `bayt-al-hikma#16` (`S89` + `S90` + `S92` Atlas Companions)

- **Audit Target:** `publish/bayt-al-hikma-issue16-atlas-companions` (`fix/issue-16-atlas-companions @ a80e628da54b92ef44729858493728d6ba0ef12c`)
- **Base Comparison:** `origin/main` (`merge-tree --write-tree` -> `RC=0`), Delta-1 commit `066228b65c20673b541ecc4defa334bc16b2ead0` -> Delta-2 `a80e628da54b92ef44729858493728d6ba0ef12c` (`9` touched files)
- **External Reviewer (Disjoint from Delta-1 `hermes v0.23.4`):** `claude 2.1.332` (read-only archive snapshot, tools `Read,Grep,Glob`, high effort, `0` edits)
- **Overall Verdict:** **`NEEDS-FIX`** (`HIGH 0 · MED 2 · LOW 7 non-blocking notes` — both MEDs live-reproduced)

---

## 1. Audited Artifact Inventory (Verified SHA-256)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify.yml` | `1bc1091e99987fd38a60bf7dd8f1c1642d4561de2c58f109605742bbb057d120` |
| `README.md` | `c9ec72e44ddb9217ff3e822fdf44576a1b98c14fe65dfb2a1ce616c7384bf22b` |
| `heritage-corpus-atlas/ClassicalHeritageAtlas.lean` | `0a25f38b06e48535f09279ae2c3c6a504f25ff8b8a583404d247e00463359cb3` |
| `heritage-corpus-atlas/REPORT.md` | `2a2d72db326e943d89823e7cb2cbe6258129cc87a34c8e71d721737d0dc0c091` |
| `heritage-corpus-atlas/s89_heritage_atlas_certificate.json` | `946f2c760faa16f70d0f85a20e4bfe5b162c1c976ab0642e446a3be34eb71b20` |
| `heritage-corpus-atlas/s89_heritage_atlas_oracle.py` | `b47911b5f7f8de3b3719d16161e00160a820633cbdb56a5e3721f29ab2df652a` |
| `heritage-corpus-atlas/test_s89_heritage_atlas_r5.py` | `7ea5888dcccda703b1ecd4777e8a0a74c1bcdb1502abd265eb65e938e9ac238a` |
| `test_verify_all_standalone.py` | `2c5a4f32f7f96ae632033c15607cbb8db75d9a169e56c9aa4583596a3a6a4105` |
| `verify_all_standalone.py` | `db447de55f06d56c5097ce2dd36f26af89ca33c63a900083258427a94c0a3994` |

---

## 2. Deterministic & Live Verification Matrix

| Check | Command Scope | Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | `RC=0` (clean) |
| Aletheia R1–R5 & Lean Audit | `aletheia audit-check . --lean-audit --allow-project-import S89HeritageAtlas ClassicalHeritageAtlas --strict-ancestors --safety-scan --strict-unseeded --scripts verify_all_standalone.py test_verify_all_standalone.py` | `PASS` (`passed: True`) |
| 3-Mode Isolated Parity | `python3 {-I -B, -I -O -B, -I -B -W error} verify_all_standalone.py --json` | Bit-identical SHA-256 `85e9afaf77c7f3c6765f3e616cf25c262f005f17ffe72830bb6f25927cd3e97a` (`3/3` modes) |
| Root Verifier Tests | `python3 -I -B test_verify_all_standalone.py` | `PASS` (`0.443s`) |
| S89 Heritage Atlas R5 Tests | `python3 -I -B heritage-corpus-atlas/test_s89_heritage_atlas_r5.py` | `8/8 OK` (`0` skips, `13.075s`) |
| GitHub Actions Pin Dereference | GitHub API commit/tag check on `.github/workflows/verify.yml` | Verified: `actions/checkout@11d5960a326750d5838078e36cf38b85af677262` (`v4.4.0`) and `actions/setup-python@a26af69be951a213d495a4c3e4e4022e16d87065` (`v5.6.0`), `contents: read`, `persist-credentials: false`, `set -euo pipefail` |
| Prior MED #1 Root Hardening | Code inspection + `test_verify_all_standalone.py` | **FIXED** in root verifier (`verify_all_standalone.py:345-489`): root-to-leaf `O_DIRECTORY\|O_NOFOLLOW` traversal (`:364-383`), streaming read cap (`min(65536, max_bytes - total + 1)` vs `max_bytes`, `:433-438`), pre-`int()` digit cap (`:345-349`), depth `<= 64` (`:450-470`) |
| `live_corpus_recounted` & `text_ext_rows` | Code inspection (`verify_all_standalone.py:701-741`, `s89_heritage_atlas_oracle.py:255-271`) | **FIXED**: `live_corpus_recounted` tracks `live_err_start` and clears on R5 failure; `compute_pillar1_corpus_audit` sums local `text_ext_rows` |

---

## 3. Blocking Findings (`HIGH 0 · MED 2` — Live-Reproduced)

### MED-1 (`heritage-corpus-atlas/s89_heritage_atlas_oracle.py:1008,:1021-1022,:1035,:1044,:1049,:1056`): Unhardened Live-Corpus I/O Misses Prior MED #2
- **Detail:** `verify_live_corpus_on_disk(...)` (reachable directly via `verify_s89_heritage_atlas.py:1340` `--verify-corpus`) still uses plain `inventory_path.read_bytes()` (`:1008`), symlink-following `fp.is_file()` + `fp.read_bytes()` (`:1021-1022`), symlink-following `os.path.getsize(...)` (`:1035`), unbounded `fp.read_text()` (`:1044`, `:1056`), and unguarded `json.loads(...)` (`:1011`, `:1049`) without regular-file checks, size caps, strict JSON guards, or `O_NOFOLLOW | O_NONBLOCK`. Furthermore, `verify_s89_heritage_atlas.py:1349` only catches `S89Error`, letting `OSError`/`UnicodeDecodeError`/`RecursionError` escape as tracebacks, and `test_s89_heritage_atlas_r5.py` has no FIFO/symlink/oversize coverage for `--verify-corpus`.
- **Live Reproduction (`verify_s89_heritage_atlas.py --verify-corpus`):** Replacing `--inventory` with a FIFO hung past a `2s` timeout (`BAYT16_S89_CORPUS_FIFO: HUNG_TIMEOUT_2S`). Bad UTF-8 in `--inventory` hits the SHA-256 check (`RC=2`, `LIVE_INV_SHA_MISMATCH`) unless `--expected-inv-sha` or an anchor/MALFORMED/CSV path is exercised directly in the helper.
- **Required Fix:** Route all file reads and JSON loads inside `verify_live_corpus_on_disk` through hardened `O_DIRECTORY | O_NOFOLLOW` / `O_NOFOLLOW | O_NONBLOCK` bounded regular-file readers and strict zero-float JSON parsing (`parse_strict_zero_float_json`), replace `os.path.getsize` / `os.walk` symlink traversal with `lstat`-safe directory walking, catch non-`S89Error` decode/OS errors cleanly in `verify_s89_heritage_atlas.py:main()`, and add FIFO/symlink/size-cap regression tests for `--verify-corpus`.

### MED-2 (`verify_all_standalone.py:547-564,:698-712` vs `README.md:97`): Relative `--corpus-dir` Resolved Against Wrong Working Directory in Live Study Subprocesses
- **Detail:** `_lstat_is_dir(corpus_dir)` at `:547` and `:698` resolves relative `corpus_dir` against the caller's working directory (`repo_root`), and `fetch_corpora.py --verify-only --dest <corpus_dir>` runs with `cwd=str(repo_root)` (`:560-562`). However, `verify_study()` at `:709-712` passes the raw relative `str(corpus_dir)` (`"./corpora"`) to `arabic_continuum_audit.py` and `arabic_lexicon_audit.py` spawned inside `cwd=str(study_path)` (`arabic-continuum/` and `arabic-lexicon/`). Thus `README.md:97`'s flagship live recount command (`verify_all_standalone.py --live --corpus-dir ./corpora`) makes child processes search inside `<study_dir>/corpora` and fails closed on valid relative `--corpus-dir` runs (and validates a different path in `_lstat_is_dir` than the one opened in children).
- **Live Reproduction:** Running `python3 -I -B verify_all_standalone.py --live --corpus-dir ./rel_corpora --json` from a copy of `repo_root` containing `./rel_corpora` failed both live Arabic studies (`LIVE_CERTIFIER_NONZERO_EXIT: rc=1`, empty stdout SHA `e3b0c442...`, `LIVE_STRICT_JSON_ERROR`) because child scripts looked up `./rel_corpora` relative to `arabic-continuum/` and `arabic-lexicon/`.
- **Required Fix:** In `main()` (`:786-790`), normalize `corpus_dir` via `Path(os.path.abspath(resolved_corpus_dir))` BEFORE passing it to `_lstat_is_dir`, `fetch_corpora.py`, or `verify_study` (use `os.path.abspath`, NOT `Path.resolve()`, so symlinks in `--corpus-dir` or its ancestors remain unfollowed and rejected by `_lstat_is_dir`), and add a unit/regression test verifying relative `--corpus-dir` handling into `verify_study`.

---

## 4. Non-Blocking Observations (`LOW 7` — Recommend Addressing in Same PR Pass)

1. **`README.md:173, :176, :179-184` doc drift:** States `"all 4 certifier scripts, and all 4 R5 ... test suites"` (`:173`) and `"across the 4 studies"` (`:176`, seat table `:179-184`), out of sync with the `7` studies in `§3` (`:160-166`).
2. **`verify_all_standalone.py:763-882` exception hygiene:** `main()` has no top-level handler for `OSError`, `BrokenPipeError`, or `MemoryError` (note child `stdout` capture in `verify_study` is unbounded before parsing at `:676`, `:726`).
3. **`verify_all_standalone.py:517-549` TOCTOU & pre-check ordering:** Executes `fetch_corpora.py --manifest-json` even when its hash check at `:507` fails (`:517` only checks `_lstat_is_reg`); `O_NOCTTY` could also be added alongside `O_NOFOLLOW | O_NONBLOCK` (`:416`).
4. **`heritage-corpus-atlas/s89_heritage_atlas_oracle.py:272, :279, :305-308`:** Local `text_ext_rows` summing is fixed, while module-level `total_lines`/`crlf_files`/table constants are still returned verbatim on custom calls.
5. **`heritage-corpus-atlas/ClassicalHeritageAtlas.lean:546-554` & `heritage-corpus-atlas/REPORT.md:81`:** Theorem 13 (`tusi_spherical_obstruction_pos`) docstring describes composing four explicit `3x3` `SO(3)` matrices, whereas the formal theorem checks algebraic relations over expanded scalars without explicit matrix multiplication or orthogonality hypotheses (`ca^2 + sa^2 = Da^2`). Clarify docstring/REPORT scope accurately (`algebraic identity on expanded trigonometric polynomials`).
6. **`test_verify_all_standalone.py:88-92, :112`:** The `4,400`-digit test checks generic `INVALID_STRICT_JSON` rather than distinguishing the custom `MAX_INT_DIGITS_EXCEEDED` guard (`PYTHONINTMAXSTRDIGITS=0`), `:112` reads CWD-relative `README.md`, and no test exercises a relative `--corpus-dir`.
7. **`.github/workflows/verify.yml`:** Adding explicit `timeout-minutes` on the job is good defense-in-depth (current SHA pins and `permissions: contents: read` are verified clean).

---

## 5. Summary Verdict

**`NEEDS-FIX`** — Delta-2 fixes root-verifier Prior MED #1 cleanly and verifies GH Action pins, `live_corpus_recounted`, and local `text_ext_rows` summing, but leaves two real bugs that both reproduced live: unhardened I/O + FIFO hang in `s89_heritage_atlas_oracle.py:verify_live_corpus_on_disk` (**MED-1**) and relative `--corpus-dir` working-directory mismatch breaking `README.md:97`'s `--live --corpus-dir ./corpora` flow (**MED-2**).
