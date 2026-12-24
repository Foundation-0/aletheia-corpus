# Receipt: `1337isnot1337/solved-conjectures` Maintainer Follow-Up (2026-12-13)

- **Standing Rule Recorded:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (Ground Rule 2 + §3 row) now logs PI permanent standing collaborator authorization for `1337isnot1337/solved-conjectures`.
- **PR `#1668` Updated (`mergeable: true`, 9 files vs `origin/main @ c548654fb`):**
  - URL: https://github.com/1337isnot1337/solved-conjectures/pull/1668 | Branch: `orda-aska:feat/brown-mol-exact-threshold`
  - Commits: `6206df114` (clean `HISTORY.md` merge with `origin/main`), `c3da98029` (`AGENTS.md` item 1 review status, attribution, `trureturing` PR 34386 `r=41`-only vs `r>=41` iff scope, and live bounded prior-resolution search in `THRESHOLD.md`, aligned with `README.md` & `HISTORY.md`). Note: hook blocks `--force-with-lease`, so non-force merge+commit preserved exact byte-identical diff.
  - Comment (`apros`): https://github.com/1337isnot1337/solved-conjectures/pull/1668#issuecomment-7681988578
  - Checks: `check.py`, `threshold.py` `(100,22,121,23)`, `test_threshold.py` (`13`/`400`/`28`) `3x` R4 PASS; `check_readme_verification.py` (`335`), `check_lean_docs.py` (`4063`), `test_check_lean_docs.py` (`16/16`), GFM render (`0` stray `$`), `aletheia audit-check --safety-scan` (`9/9` PASS), diff hygiene `0` leaks.
- **Standalone Six-Speed Verifier PR `#2106` Opened (`mergeable: true`, 8 files on `origin/main @ c548654fb`):**
  - URL: https://github.com/1337isnot1337/solved-conjectures/pull/2106 | Branch: `orda-aska:fix/six-speed-field-verifier` | Commit: `43a157fdf` (split from `#1739` commit `a736347cd`, preserving `if: *replay` in `.github/workflows/verify.yml`).
  - `#1739` Reply (`apros`): https://github.com/1337isnot1337/solved-conjectures/pull/1739#issuecomment-7682291252
  - Checks: `g++ -std=c++20 -O2/-O3/-O1 -g -Wall -Wextra -Werror` + ASan/UBSan PASS (`valid=1`, `17` damaged streams, `7` bad CLI); `test_fields.py` `3x` R4 PASS (`789` rows, `6` manifests, `14` streams); full `verify.py` `-I -B` PASS (`145` primes / `233,125` rows, `15` covers, `78` maps, `9` sporadics, `16m20s`) + all Python paths `3x` R4 PASS (`0` bare asserts / `__debug__`); `check_readme_verification.py` (`335`), `check_lean_docs.py` (`4060`), GFM render (`0` stray `$`), `aletheia audit-check --safety-scan` (`8/8` PASS), diff hygiene `0` leaks.
- **Local Limits & Cleanup:** `pandoc` is absent locally (noted honestly in PR prose; site/math CI checks await maintainer approval). `/tmp/sc_pr_work` & `/tmp/sc_sixspeed_bin` deleted; `gh auth` kept on `ahrazzle`.
