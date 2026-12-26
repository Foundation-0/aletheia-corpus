# FINDINGS — `VIBE-E33` Blinded RO Audit (`aska-physical/funi-floors#15`)

- **Verdict:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`4` minors** [`3` blinded+mech + `1` mech], **`5` info** [`3` blinded+mech + `2` mech]).
- **Live PR & CI Check:** `aska-physical/funi-floors#15` (`e76256a56f4739aaf604392a01bd124db540aade`, `OPEN`, `MERGEABLE`, `10` added files / `+7,209 -0` / `246,992 B`, `10/10` git-blob-SHA exact, **2/2 CI GREEN**).
- **Offline 5-Way Parity:** `8/8` `SHA256SUMS` OK (`0 B` stderr); Python (`-I -B`, `-I -O -B`, `-I -B -W error`) == C11 `-O3` (`-pedantic` clean) == C11 ASan/UBSan byte-identical (`19,436 B`, `0 B` stderr, `0` warnings/ASan errors); `SHA-256 ec75ac8a9088b33ccbb5740a5db834881d3537ef5caaff3565b55e9cd772d470`; non-ASan peak RSS `<=178.54 MiB` (`oracle_o3=15.05 MiB`, `py_bench_report=34.89 MiB`; `oracle_asan=269.36 MiB` quarantine).
- **Tests & Claims (`35/35` across 3x `-I`, `24/24` mutations under `-O`):** Independent SymPy + `checkerboard.py` confirmed pocket `f=29/400 m` `(3,0,1)` vs `17/17` PD grid (`+0.5025`), `3/3` traps (`160/155/153 mm`), wall `768007722962/24886693125` `det==0`, 4D box `(4,0,0)` `1` subbox, and `24/24` vs `10/24` (`41.7%`) ill-conditioned Sylvester congruence.
- **Hygiene & AST Audit:** `WEIGHTS=0`, `WC_PRIV=0`, `0` bare `assert`s, `0` floats in `schur_box.py`/`replay.py`/`schur_box_oracle.c`, `0` JSON dup keys, `0` secrets / `/home/<user>` paths / internal IDs / AI model names across PR `#15` files & body (`T1..T3` are local trap IDs).
- **Blinded Reviewer (`vibe 3.2.1` / `mistral-large-4-0`, RO, `VIBE_RC=0`):** `PASS_WITH_NITS` (`0` blockers, `0` majors, `3` minors, `6` info; `2m16s`, `9` steps, `604,654` tok [`488,448` cached], `$0.00`, `50` `read_file` / `0` bash/write).
- **Non-Blocking Minors (`M1`–`M4`):**
  - `M1` (blinded+mech): `schur_box.py:597` accepts endpoint walls (`lo <= wall <= hi`) while `schur_box_oracle.c:2761` rejects them (`<=`/`>=` -> `SCHUR_WALL_RANGE`); parity unaffected (`B2` wall strictly interior).
  - `M2` (blinded+mech): `.github/workflows/schur-box-checkerboard-inertia.yml:36`, `check.sh:2`, `README.md:66` install/mention `sympy==1.14.0`, which is unused anywhere in the study (only `numpy` in `benchmark.py`).
  - `M3` (mech): `README.md:46` & `PR_15_BODY.md:19` omit `tie=900000, column=100000` (and pattern `(1,1)`) for the 2-bay wall `768007722962/24886693125` (default `Slab()` has `det != 0`).
  - `M4` (blinded+mech): `test_schur_box.py:365-373,529-538` (`m06`, `m22`) compare hand-computed rationals rather than injecting live mutations into `bernstein_enclosure` / `certify_slab_box_congruent`.
- **Cleanup & Integrity:** `$HOME/.cache/aletheia-snaps/funi_floors_15_audit/` & parent dir + `/tmp` scratch purged; `funi-floors-schur-box` untouched (`HEAD=e76256a5...`, `git status` empty).
- **Full Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/VIBE_E33_FUNI_FLOORS_15_DEC14.md`
