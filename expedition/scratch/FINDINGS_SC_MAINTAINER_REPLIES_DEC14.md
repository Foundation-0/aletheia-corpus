# `1337isnot1337/solved-conjectures` Maintainer Reply Execution (2026-12-14)

- **Original PRs (`orda-aska`):**
  - `#1668` (Brown–Mol `r >= 41`): **MERGED** (`4ae7cc58`); replied `#issuecomment-7685350088`.
  - `#2106` (six-speed field verifier): **MERGED** (`45264d20`, `2026-12-14T02:14:11Z`).
  - `#1739` (bundle): Maintainer requested per-result splits on fresh `main`, dropping Agnostic VC if covered, and left `#1739` for maintainer close once splits are open (`#issuecomment-7685167222`). Posted handoff summary `#issuecomment-7685786674`.
  - **Agnostic VC (`BOREL_PREFIX.md`):** **DROPPED** — `main`'s `results/steinke-zakynthinou-agnostic-vc/MINIMAX.md` already proves and cites the stronger Borel/analytic minimax statement without the common-Polish $F_\sigma$ hypothesis.
- **6 Split PRs (all `OPEN`, `MERGEABLE` on `main @ b908c55c`, per-PR CI step + review/attribution/prior-search block):**
  1. `#2147` (`d15957e2`, `supp/filipin-fujita-jurasic-inert`): `INERT.md` + `check_inert.py` + two-line `PROOF.md` correction.
  2. `#2150` (`dc51ce73`, `supp/shifted-lonely-runner-ma-profile`): `MA_PROFILE.md` + `check_ma_profile.py` (Ma 64/66 covers).
  3. `#2152` (`dfdbfeab`, `supp/oravcova-sotak-packing`): `PACKING.md` + `check_packing.py` (keeps `"conditional on R5–R8"`).
  4. `#2154` (`096123ea`, `fix/bec-cuts-and-cycle-factors-estimates`): standalone fix for `CUTS.md` / `CYCLE-FACTORS.md` / `AUDIT.md`.
  5. `#2155` (`8187825c`, `supp/bec-colour-pools`): `COLOUR-POOLS.md` + `check_pools.py` (`AUDIT.md` states no independent review).
  6. `#2158` (`02eccc42`, `supp/conway-99-crossings`): `docs/conway-99-crossings/` (`n >= 1,224`); cites exact locations for `1,188` (`1337isnot1337/conway-99` `grid_intersections.md @ 483b97d5` L63) and `495` (Maciejewski `certxiv:2611.00004` / `doi:10.5281/zenodo.22020005`).
- **Verification & Hygiene:** All 6 branches passed `python3 -I -B` & `-I -O -B` verifiers (`#2158` also `-I -B -W error` + standalone C++20 `-Wall -Wextra -Werror -fsanitize=address,undefined`), `check_readme_verification.py` (`335`), `check_lean_docs.py` (`4,119–4,124` files), `test_check_lean_docs.py` (`16/16`), `0` bare `assert`s, `0` GFM stray dollar-backticks, `0` internal IDs/home paths/AI mentions.
- **Account Safety & Cleanup:** `gh auth status` verified active on `ahrazzle` (`0` global switch); deleted `[REDACTED_SECRET:unix_home_path]/.cache/sc_split_{work,patches}` (`0` `/tmp` leftovers); updated `cartography/UPSTREAM_PR_QUEUE.md`.
