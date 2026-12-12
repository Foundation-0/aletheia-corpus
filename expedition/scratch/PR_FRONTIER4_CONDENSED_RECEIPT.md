# Frontier-4 Condensed PR Publishing Receipt (12 December 2026)

Published **exactly TWO** condensed, `apros`-authored pull requests greenlit by PI (`orda-aska` active GitHub account; zero duplication of pre-existing `#1668`).

## Deliverable 1 — `1337isnot1337/solved-conjectures` (ONE Condensed PR)

- **PR URL:** https://github.com/1337isnot1337/solved-conjectures/pull/1739
- **State / Mergeability:** `OPEN`, `MERGEABLE`
- **Base:** `1337isnot1337:main` @ `080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5`
- **Head:** `orda-aska:review/supplements-and-verifier-repairs` @ `3b8f88204dc6acd751dd0cb4ba71502b93968a00`
- **Commits (4 clean commits, 37 files changed, +1,909 / -62):**
  - `f5dd0d343`: `filipin-fujita-jurasic`: inert composite parameter extension (`INERT.md`, `check_inert.py`), sharp Pell gcd factor `1/2048`, and `PROOF.md` `(6,21)` / strict prefactor fixes.
  - `c045e3e57`: `six-speed-spectrum`: empty/malformed field-stream rejection (`check-fields.cpp`, `primes.json`, `test_fields.py`, `-O`-safe `verify.py`).
  - `aaebaa449`: `shifted-lonely-runner-counterexamples`: exact 7- and 2-piece phase perturbation profiles for Ma’s `64` and `66` covers (`MA_PROFILE.md`, `check_ma_profile.py`, minima `161/10618` and `3/202`) + external range attribution for all 9 prior examples (`63–67`, `79–80`, `82–83` by Callens, Ma, MV2).
  - `3b8f88204`: Conway–99 `1,224` two-cross-edge triangle-pair lower bound (`docs/conway-99-crossings/`: `README.md`, `PROOF.md`, `REFINEMENT.md`, `ENDPOINT.md`, `CROSSINGS.md`, `verify_base.py`, `refinement.py`, `crossings.py`, `check_labeled.cpp`, `check_all.py`; `g = 95` at equality, `>= 210,510` hexagons, `<= 978` prisms; cleanly separate from open PR `#1592`), Oravcová–Soták distance-graph multiple colourings & unconditional `k >= 5` local reduction (`results/oravcova-sotak/PACKING.md`, `check_packing.py`; global `5 <= k <= 8` conditional on `R5–R8`), and Steinke–Zakynthinou agnostic VC sharp `kt + 1` Borel prefix note (`results/steinke-zakynthinou-agnostic-vc/BOREL_PREFIX.md`).
- **Pre-existing PR #1668 parity check:** Verified `git diff fe3cce1ac..4c18b862b` matches `frontier4/brown/threshold.patch` with exit code `0` (byte-for-byte identical). `#1668` remains `OPEN` / `MERGEABLE` untouched and is referenced cleanly in `#1739` with zero duplication.
- **Verification checks (ALL PASS):**
  - 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`): `check_inert.py` (`583` small-`l` pairs, `540` separated, `13` consecutive), `check_ma_profile.py` (exact 7- and 2-piece profiles), `test_fields.py` (`789` rows at `p=223`, `20` malformed cases rejected), `check_packing.py` (`k=5..10`, `25` exceptional sets, `1,716` clique rotations), `docs/conway-99-crossings/check_all.py` (`181` profiles, `3,960` row types, C++20 `2,097,152` labeled masks / `1,142,968` without degree 5, `21` excluded `0044444`, four tight profiles `1111226`: `105`, `1112236`: `420`, `1122246`: `420`, `2222266`: `21`).
  - Existing touched upstream verifiers: `filipin-fujita-jurasic/verify.py`, `shifted-lonely-runner/verify.py --quick` (`40/40`), `oravcova-sotak/verify.py`, plus full hashed `145`-prime / `233,125`-row six-speed replay against the exact condensed tree (all 4 prime-product inequalities PASS).
  - Repo docs/math/site gates (Python `3.12.16`, `pandoc 3.8.3`, `markdown-it-py 4.2.0`): `check_readme_verification.py` (`206` ranks/emojis OK), `test_check_lean_docs.py` (`16/16` OK), `check_lean_docs.py` (`2,208` files OK), `test_check_github_math.py` (`3/3` OK), `check_github_math.py --changed-since 080f6dbb8` (`24` changed Markdown files OK), `test_build_site.py` (`13/13` OK), `build_site.py` + `check_site.py` (`1,378` HTML pages, `254` results, `1,377` sitemap URLs, `73,016` MathML formulas OK).
  - `aletheia audit-check` (`--safety-scan`, 37 staged files, 4 scripts): `status=PASS`, `leak_count=0`, `bare_assert_count=0`, `safety_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `WEIGHTS=0`, `0` internal IDs/host paths/vendor names/secrets.
  - `gh pr view 1739` exact PR body byte parity PASS (`8,558` chars); external fork CI awaits upstream maintainer workflow approval (`statusCheckRollup: []`, matching `#1668`).

## Deliverable 2 — `Foundation-0/point-charges` (ONE Condensed PR)

- **PR URL:** https://github.com/Foundation-0/point-charges/pull/35
- **State / Mergeability:** `OPEN`, `MERGEABLE`
- **Base:** `Foundation-0:main` @ `78593688680e58315d763928da7d4614c4f4b911`
- **Head:** `Foundation-0:studies/four-charge-shape-inertia` @ `0a78a00e87e3b1e6e15969fb10961ac33f6f7a08`
- **Contents (1 commit, 5 files under `studies/four-charge-equilibria/`, +795):**
  - `MUTUAL.md`: universal four-free-charge equilibrium shape uniqueness/existence classification & spanning `N = d + 2` Hessian Morse index `m(N - m - 1)`.
  - `MAXWELL.md`: closed distance-determinant Hessian & sharp perturbative Maxwell-11 upper bound around the equal regular tetrahedron (attaining `3, 5, 7, 9, 11`; citing Kintali and `#22`).
  - `README.md`, `verify.py` (exact stdlib verifier), `FlatQuartic.lean` (standalone Lean 4.36.0 proof of `FourCharges.flatNodeQuartic`).
- **Verification checks (ALL PASS):**
  - `studies/four-charge-equilibria/verify.py` in all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`): `124` mutual Hessians (`[(1, 60), (2, 64)]`), `256` fixed Hessians (`[((1, 2, 0), 227), ((2, 1, 0), 29)]`), regular factorisations, quartic sum-of-squares, axial tilt, splitting counts `{3, 5, 7, 9, 11}`, local gradient quotients `[8, 8]`, `[10, 10]`, `[11, 11]`.
  - `tests/test_ia.py`: `violations: 0` (`python-flint` not installed locally for `verify_arb.py`; covered by hosted `verify` workflow).
  - Lean `4.36.0` + `leanchecker --fresh` under `flock /tmp/astra_lean_pool.lock`: `RC=0 PASS`, axioms `[propext, Classical.choice, Quot.sound]`.
  - `aletheia audit-check studies/four-charge-equilibria --safety-scan --lean-audit --scripts verify.py`: `status=PASS`, `files_scanned=5`, `lean_files_checked=1`, `lean_findings_count=0`, `bare_assert_count=0`, `leak_count=0`, `safety_findings_count=0`, `WEIGHTS=0`, `0` internal IDs/host paths/vendor names/secrets.
  - `gh pr view 35` exact PR body byte parity PASS (`3,733` chars).
  - Hosted CI on `#35`: `CodeQL` PASS, `CodeQL / Analyze (actions)` PASS, `CodeQL / Analyze (python)` PASS, `verify-juno-riesz` PASS; `verify` (full `verify_arb.py` certificate replay) running/finishing cleanly on unmodified certificates.
