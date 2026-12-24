# Foundation-0 Overnight PR Review Sweep — Iteration 5 (2026-12-13 08:46Z–08:54Z)

## 1. Merge Velocity & Watched PR Status
- **Merged since `2026-12-13T05:30:00Z`:** `101` `Foundation-0` PRs (**+0 newly merged** since `08:00:00Z`); `183` open PRs remain.
- **Wave-12 PRs (`0` conflicts, `0` `CHANGES_REQUESTED`, `0` CI fails):** `silic0n#8`, `math0#100` (`21/22` pass, `1` running), `gravity#37`, `spectral-inertia#7` (`3/3` pass), `ground0#47` (`6/6` pass, `1` skipped) — all `MERGEABLE`.
- **Prior 25 fixed PRs (Batch 1 + It3 + Batch 2A + Batch 2B):** all `25` remain `MERGEABLE` with `zero-aska` re-requested (`0` new conflicts or fresh review rounds since `08:00Z`).

## 2. Batch-3 Actionable PRs Fixed & Re-Requested (6 PRs, 0 Force-Pushes, All `MERGEABLE`)
- `Foundation-0/point-charges#38` (`4e67a85`, PR body edit): corrected pytest count (`25` -> `6` tests in `test_study.py`, `32` across repo root); verified `6/6` pytest + 3-mode unittest parity; CI `5/5` green; `zero-aska` re-requested.
- `Foundation-0/point-charges#39` (`6251d28`): zero-initialised `Int u[D] = {0}, a[D] = {0};` in `studies/exact-formal-conjectures-krawczyk/bmv.c:83` to clear GCC `-Werror=maybe-uninitialized`; local `check.sh` (GCC `-O3` + ASan/UBSan + 3-mode Python, exact `results.txt` match) + `audit-check` PASS; `zero-aska` re-requested.
- `Foundation-0/cave-expedition#41` (`0a4f1fd`): fixed `OKR_RAW_URL` in `studies/andean-khipu-tomography/fetch_khipu_db.py:27` to `.../data/khipu.db` (verified HTTP 200, `39,170,048` B); 3-mode offline check, manifest & 6/6 R5 suite + `audit-check` PASS; `zero-aska` re-requested.
- `Foundation-0/certified-orbits#10` (`c9b25da`): `git rm` committed `tests/__pycache__` & `tools/__pycache__` `.pyc` files + added `.gitignore`; 3-mode unittest (`4/4`) + `audit-check` PASS; CI `2/2` green; `zero-aska` re-requested.
- `Foundation-0/certified-orbits#11` (`5947e8f`): `git rm` committed `.pyc` files + added identical `.gitignore`; 3-mode unittest (`3/3`) + `audit-check` PASS; CI `2/2` green; `zero-aska` re-requested.
- `Foundation-0/certified-orbits#12` (`062ce8b`): `git rm` committed `.pyc` files + added `.gitignore`; hardened `verifier_preflight.py` (reject `"111"` non-list masses, wrap `"1/0"` `ZeroDivisionError` -> `ValueError`, added `--expected`/`expected` trusted-bounds rejection) + 5/5 3-mode tests + `notes/independent-verifier.md` scoping + `audit-check` PASS; CI `2/2` green; `zero-aska` re-requested.

## 3. Remaining Actionable `zero-aska` `CHANGES_REQUESTED` Queue (`24` Total, `0` New Since 07:38Z)
- **Fresh Dec-13 actionable (`7`):** `incentre-lattices#43` (sync `PROOF.md`/`open.html` Frobenius lattice step `0.006042/0.006033` or name max-entry norm), `formal-claims-audit#17` (CONFLICTING + `reproduce_scope.py` path & bare asserts), `exoplanets-frontier#13` (`cool_vet.yml` 30m timeout), `math0#49` (`test_sokoban_farkas_r5.py` `PermissionError`/`PATH_OS_ERROR` on Py 3.11–3.13 + relabel verifier), `math0#67` (re-sync `#49` + `#42` manifest row), `math0#63` (`MesaNetAnd2DCA.lean` L1964 padding + L9246 compile error), `cave-expedition#1` (CONFLICTING + missing `probes/` import).
- **Deferred / Hold / Older (`17`):** `ground0#43` (CONFLICTING, awaits consolidated Wave-1 merges), `aletheia-corpus#5` (for `@kaizen-core`), `math0#98`, `wc-showcase#1` (DO NOT MERGE), `math0#97` (hold), plus 12 pre-Dec-13 (`incentre-lattices#60/#62/#63/#64`, `wc-showcase#9`, `continuum#48`, `hist0ria#6`, `f0#11`, `proven-commons#9`, `fractals#56`, `exoplanets-frontier#8`, `finite-state-proofs#3`).

## 4. `Foundation-0/aletheia-corpus#5` Reviewer Notes for `@kaizen-core` (Cycle 49)
- **Inline 1 (`README.md:13`):** PR body cites stale `SECRET_SCRUB_RECEIPT.json` `4c3fd7d8` (`610,772` redactions / `1,391` files / `264` changed files, `0` deletions), whereas head receipt hashes to `67e89414` (`647,309` redactions / `2,112` files / `>300` changed files) — refresh PR body to match head values.
- **Inline 2 (`README.md:14`):** `README.md` says torus-knot analysis is pending, but `main` already carries `s19a–s19d`: head deletes `19` `torus-knot-analysis` files plus `transcripts/coordinator/transcript_full.jsonl` (replaced by `.part001`), contradicting the `0`-deletions claim — either restore those `19` files (+ explain `.part001` split) or explicitly document drops & preservation location.
