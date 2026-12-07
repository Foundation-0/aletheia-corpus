# AUDIT-EXO14-GLM53 — Independent Cross-Family Verification of `Foundation-0/exoplanets-frontier#14` Surgical Fix Branch

- **Report ID:** `AUDIT-EXO14-GLM53`
- **Date:** 2026-11-25
- **Target:** `publish/exoplanets-frontier-audit-fixes/` (`fix/scientific-fail-closed-gates-and-deterministic-provenance` @ `235b57bc4e3d82f44b8b2294291ccd80ac388f3f` atop `dd35be60ed23ef567eb64335fec37a76ce657637`)
- **External Collaborator Provenance:** Zhipu GLM 5.3 (`zai-glm-5-3`, Mistral Vibe CLI `vibe 3.1.4`, session `d92739f0-1744-78cb-0443-bac9c18507a7`, strict read-only `--enabled-tools bash --enabled-tools read_file`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED_WITH_NITS`** (`N1–N4` below; zero blockers or regressions attributable to the PR diff) — `git status --porcelain` empty pre/post, `DCO=1`, `11` files `+155/-37`, `cool_vet.py` & `.github/workflows/cool_vet.yml` 0-byte diff vs both `dd35be60` and `origin/main` (`3bc0163b`), `git merge-tree RC=0` vs `origin/main` / `pr-13` / `pr-8` (and docs-only `CLAIMS.md` conflict vs `pr-6`), live `astropy.timeseries.BoxLeastSquares` `20/20` recovery (`>= 6.8` & `>= 7.5`, min `12.37` vs old self-suppressed `3.2–7.5`) + `0/4` nulls, all `L1–L6` / `I1–I2` fixes verified in source, `15/15` unit tests passing across real `uv` stack (`-B`, `-O -B`, `-B -W error`) and minimal 3-mode `-I` (`-I -B`, `-I -O -B`, `-I -B -W error` via `discover -s tests`), and `0` bare asserts / CRLF / path leaks across all 11 PR-touched files (`aletheia audit-check PASS` per PR module).

---

## 1. Git Integrity — `PASS`

| Check | Result | Receipt |
|---|---|---|
| `git status --porcelain` pre/post | Empty pre & post | Clean working tree (`0` `.venv`, `0` `uv.lock`, `0` `__pycache__`) |
| Commit / ancestry | `235b57bc` atop `dd35be60` (base atop `origin/main@3bc0163b`) | `git log --oneline -3` |
| DCO | `1` (`Signed-off-by` present) | commit body check |
| Diff shape | **`11` files, `+155/-37`** | `git diff --stat dd35be60..235b57bc` |
| `cool_vet.py` & `.github/workflows/cool_vet.yml` untouched | **`0` lines / `0` bytes** vs `dd35be60` AND `origin/main` (`3bc0163b`) | `wc -l = 0, wc -c = 0` |
| `merge-tree --write-tree` vs `origin/main`, `pr-13`, `pr-8` | **`RC=0, RC=0, RC=0`** | Tree OIDs `37df5d7c`, `a2325726`, `fa10a3fa` |
| `merge-tree` vs `origin/pr-6` | `RC=1` (`CLAIMS.md` content-only conflict; `0` code conflicts) | `pr-6` rewrites `C-07` lines where PR appends `C-07`/`C-08` |

## 2. Broadband BLS SDE (`H1` Fix in `cool_io.py:29-50`) — `PASS`

- **Code Audit:** `calibrated_bls_sde` reads `mp_ref`/`mad_ref` strictly from off-window broadband `pw_bg` (`coherent_planet_bls`, `len >= 20`), preventing fine-grid transit lobes from inflating their own noise floor. Fallback masks top `10%` of the fine grid (`quantile 0.90`, `wings if len >= 10 else fn`) with `peak` from the pre-mask grid (`mad_ref` floored at `1e-6`, `0.0` on non-finite).
- **Independent Live `astropy.timeseries.BoxLeastSquares` Probe (`objective="snr"`, comparing `dd35be60:cool_io.py` vs `235b57bc:cool_io.py` across `P=3.3d, dur=0.08d, t0=1.7d, 4000 cad, 54d, 250 ppm` white noise):**
  - **Injected `300–5000 ppm` × `4` seeds `{11,22,33,44}`:** **`20/20 >= 6.8` AND `20/20 >= 7.5`** (`min = 12.37` @ `300 ppm`, range `12.37–26.39`).
  - **Null (`0 ppm`) × `4` seeds:** **`0/4 >= 6.8`, `0/4 >= 7.5`**, `0/4` fallback path (`1.6–3.15` bg; `2.7–4.8` fallback).
  - **Old Bug Reproduced:** At `5000 ppm`, old `dd35be60` code scored `~4.0–4.2` (falsely rejected!) vs new `~23–24`; at `300 ppm`, `3.2–7.5` vs `12.4–15.2`.
  - Gate locations: `cool_core.py:47` (`< 6.8`) & `vetter.py:44` (`>= 7.5`).

## 3. `L1–L6` / `I1–I2` Fixes Verified in Source

- **`L1`/`L3` (`hz_core.py`, `vetter.py:38-83,144-145`):** `crowd = float("nan")` on missing `CROWDSAP`; `notes` propagated (`no_crowdsap`, `no_sap`), capping uncorroborated targets below `Tier S-Val`.
- **`L2`/`L4`/`L5` (`vetter.py:47,106-119,179,192`):** Unresolved/non-finite neighbor `sep`/`tmag` increments `cnb += 1`, sets `close_beb = True`, `nfpp += 0.00264`, `unknown_neighbor_meta`, forcing `Tier N`; alias veto removes `MES` amnesty; `len(cov) >= 2` for `CONFIRMED_ON_SCHEDULE`; `pont_beta` applied.
- **`L6` (`ttv_track.py:89,96`, `mdwarf_hunt.py`):** Batch-safe non-aborting fail-closed invalid-input handling (`INSUFFICIENT_EPOCHS`, `_valid_timing_rows`, `spot_amp -> math.inf`); `+2 ln(140)` look-elsewhere penalty (`n_trials=140`) & bounded amplitude cap verified.
- **`I2` (`report_v3.py`):** Pre-write `json.dumps(..., allow_nan=False)` validation executes *before* `out_dir.mkdir()` or any file writes; emits `manifest_sha256` & deterministic `code_sha256`.
- **`METHODS.md` §4 & `.github/workflows/{converge,hz_vet}.yml`:** Trade-offs documented cleanly (`+2 ln(140)` <= ~6 min TTV limit); both workflows gate `git push` with `if: github.ref == 'refs/heads/main'` and `converge.yml` adds `unittest discover -s tests`.

## 4. Test Suites & Hygiene

| Suite | Result |
|---|---|
| `uv run --no-project --with astropy,numpy,scipy,pandas` `unittest discover -s tests` (`-B`, `-O -B`, `-B -W error`) | **`RC=0, 15 tests OK ×3`** |
| Minimal venv (`-I -B`, `-I -O -B`, `-I -B -W error`) × `unittest discover -s tests` | **`RC=0, 15 tests OK ×3`** |
| Minimal venv direct `tests/test_scientific_hardening.py` | Fails `-I` `sys.path` import (`N2`), passes `discover -p test_scientific_hardening.py` (`RC=0`) |
| `tests/__init__.py` | Present (`0` B), enabling isolated `discover` |
| PR-scope AST & hygiene (`11` files) | `0` bare `assert`s (`8` `.py`), `0` CRLF, `0` `/home/`/`~/` leaks; `aletheia audit-check` `PASS` on `tests/` and all `6` modified source modules (`0` `__pycache__`) |

## 5. Non-Blocking Nits (`N1–N4`, Zero PR Regressions)

- **N1 (`unittest ledger.py` probe env):** Fails without `--with matplotlib` (`vetter.py:4 import matplotlib`, pre-existing on `main`); CI `converge.yml` supplies matplotlib, so `ledger` self-tests remain unexecuted in the matplotlib-less `uv` probe env.
- **N2 (`-I` direct-file sys.path):** `python -I -m unittest tests/test_scientific_hardening.py` hits `No module named 'tests'` under `-I` isolation; passes cleanly under `unittest discover -s tests` in all 3 `-I` modes.
- **N3 (`origin/pr-6` `CLAIMS.md`):** Documentation-only content conflict on C-07/C-08 lines (`0` code conflicts across `#8`, `#13`, or `main`).
- **N4 (Pre-existing whole-repo `audit-check`):** Unchanged files outside the PR diff carry `1` pre-existing syntax finding + `2` pre-existing bare asserts; all `11` PR-touched files pass individually. *(Note: `calibrated_bls_sde` masks zeros and floors `mad_ref` at `1e-6`, never approached across `2,763` non-degenerate `pw_bg` points in all 24 runs.)*
