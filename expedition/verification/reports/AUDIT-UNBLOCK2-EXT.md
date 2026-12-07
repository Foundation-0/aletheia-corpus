# AUDIT-UNBLOCK2-EXT — Independent Cross-Family Verification of 4 Staged PR Fix Branches (`#7–#10`)

- **Report ID:** `AUDIT-UNBLOCK2-EXT`
- **Date:** 2026-11-25
- **Targets:**
  - **#7 (`1337isnot1337/verifier#1`):** `publish/cinna-verifier-hardening/` (`fix/lean-build-isolation-axiom-audit-and-parser-hardening @ 4ca0edcafebefea3ef659d60855ec45ca779e931` atop `eca4dd02`, base `9b365c84be28`)
  - **#8 (`Foundation-0/fractals#59`):** `publish/fractals-pr59-witness-zeno-schur/` (`expedition/witness-map-zeno-schur @ f152aab37f30fb311a5bee9b55ac01006e3acc9c` atop `84535c15`, base `0314ec132998`)
  - **#9 (`Foundation-0/fractals#60`):** `publish/fractals-pr60-mult-farkas-dsi/` (`expedition/mult-farkas-dsi @ 5341b6fad310c0127b346c3d505d9529d04371a1` atop `f6cb822d`, base `18f56d1a7eac`)
  - **#10 (`Foundation-0/gravity#30`):** `publish/gravity-pr30-aest-helmholtz-probes/` (`expedition/aest-schur-helmholtz-probes @ 9534703f0aa272fe19fcc0164495feb31059a852` atop `00d8b1b6`, base `ee98f44e535d`)
- **External Collaborator Provenance:** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a212f5-e1d8-7dc0-a57f-6fd0a11bdcd3`, strict read-only `--disallowed-tools search_replace`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict Summary:** **#7 `VERIFIED_WITH_NITS` | #8 `VERIFIED` | #9 `VERIFIED` | #10 `VERIFIED_WITH_NITS`** (`0` blocking defects across all 4 PRs; `0` dirty files across all 4 worktrees post-audit).

---

## #7 `1337isnot1337/verifier#1` — **`VERIFIED_WITH_NITS`**

- **Git:** `4ca0edc` atop `eca4dd02`, `DCO=1`, `DIRTY=0`, `git merge-tree --write-tree HEAD origin/main` `RC=0` (`9b365c84be28…`; local `origin/main` is `1e009d7a`).
- **Fixes Checked:** `scripts/verifier.py:507` defaults `sandbox_args()` `build_dir` to `WORK / 'build-setup'` (created at `:411`) while `verify()` explicitly passes `build_dir=phase_build` (`:599-601`). `_SYSTEMD_RUN_STATUS_RE` matches `IP traffic (received|sent)`, `IO bytes (read|written)` with hyphen-free token class, and `Finished with result: success`.
- **Tests & Mutants:** `python3 -I -B`, `-I -O -B`, `-I -B -W error` `unittest discover -s tests`: **`RC=0, 99/99 OK ×3`**. All 3 targeted mutants killed (`exit 1`) in an isolated full `/tmp` copy (cleaned afterward): `M1` (`build-lean` default -> `AssertionError`), `L9` (`Finished with result:` -> `assertTrue(ok)`), `L7` (drop `sent`/`written` -> `assertTrue(ok2)` at `test_hardening.py:402`).
- **`aletheia audit-check`:** `audit-check scripts --strict-ancestors --safety-scan` and `audit-check tests --strict-ancestors --safety-scan` both **`status=PASS`**. *(Nit: CLI takes one positional path per invocation, rejecting two-path `audit-check scripts tests` with `rc=2`.)*

## #8 `Foundation-0/fractals#59` — **`VERIFIED`**

- **Git:** `f152aab` atop `84535c15`, `DCO=1`, `DIRTY=0`, `git merge-tree` vs `origin/main` `RC=0` (`0314ec132998…`).
- **Fixes Checked:** `README.md` specifies exact 8-point N grid `{1,2,3,5,10,20,50,100}`, `ratio_lo >= 1 - 10^-6`, `~16×` per-doubling `O(N^-4)` defect shrink, and drops off-PR `AUDIT-*` / `N2` badges; `probe4_witness_zeno_schur.py` uses exact `Fraction(1, 10**12)` comparisons at both Part-B sites (`0` float comparisons).
- **Tests & Audits:** `probe4_witness_zeno_schur.py` `RC=0 ×3 -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, Part A/B PASS); `probe4_witness_zeno_results.json` SHA `899d65178959d397a1121ec0a494dbe9cf6a5e7fd2ef2ecb29ef4f22b30c3451` byte-identical pre/post; `npm test` `RC=0` (`8/8` checks); `aletheia audit-check studies/expedition-witness-zeno-schur --strict-ancestors --safety-scan` **`PASS`**.

## #9 `Foundation-0/fractals#60` — **`VERIFIED`**

- **Git:** `5341b6fa` atop `f6cb822d`, `DCO=1`, `DIRTY=0`, `git merge-tree` vs `origin/main` `RC=0` (`18f56d1a7eac…`), cross-PR `merge-tree f152aab 5341b6fa` **`RC=0`** (`230e4750fcd0734d1e06d3c602ef8456f617a0ba`).
- **Fixes Checked:** `README.md` retracts universal falling-`D_eff` claim (honest `6/6` rising vs `3/5` unseen / `4/6` total falling refutation with named un-refuted batches), seed-7 `0.563938`, exploratory shuffle-null `p` disclaimer, `0` `/dev/null` or `AUDIT-*` strings, direct `Fraction` comparisons (`round(float(...))` display-only).
- **Tests & Audits:** `verify_mult_farkas_dsi.py` `RC=0 ×3 -I` (`ALL_EXACT_CHECKS_PASS`, certificate matches committed JSON modulo `elapsed_s`; restored clean); `npm test` `RC=0` (`8/8` checks); `aletheia audit-check studies/expedition-mult-farkas-dsi --strict-ancestors --safety-scan` **`PASS`**.

## #10 `Foundation-0/gravity#30` — **`VERIFIED_WITH_NITS`**

- **Git:** `9534703f` atop `00d8b1b6`, `DCO=1`, `DIRTY=0`, `git merge-tree` vs `origin/main` `RC=0` (`ee98f44e535d…`).
- **Fixes Checked:** `M1` reference-BLAS float note on `probe1`/`probe2` vs exact `Fraction` `probe3` (`6d467347...`), `M2` Probe 4 cross-linked to `fractals#59`, `60.15 km/s` and `AUDIT-011..018` removed, inertia wording & chirp vs glitch/red-noise/IAAFT split in README, `probe3:691/:695` comment alignment verified.
- **Tests & Build:** `probe3` `RC=0 ×3 -I` (SHA `6d467347...`); `probe1` & `probe2` (`CUDA_VISIBLE_DEVICES=""`, `-O -B -W error` in `aletheia-gpu`) `RC=0` (glitch/noise/IAAFT `detected=False`, JSON restored clean); `verify_all.py --check` **`ALL 4 THEOREM & NUMERICAL SUITES VERIFIED SUCCESSFULLY`**; `PYTHONPATH=. python3 -B test_wave11_12_corrections.py` `7/7 OK`; `cd formal && lake --dir .. build` **`Build completed successfully (15 jobs)`** (`.lake/` and `lake-manifest.json` removed); `aletheia audit-check studies/expedition-aest-helmholtz-probes --strict-ancestors --safety-scan` **`PASS`**.
- **Nits (`#10`):** `test_wave11_12_corrections.py` requires `PYTHONPATH=.` (ignores `-I`); `lakefile.toml` lives at repo root rather than inside `formal/`; `probe1`/`probe2` require NumPy/SciPy and rewrite float digests across different BLAS implementations while scientific gates pass (matching `M1`'s reference-BLAS note).
