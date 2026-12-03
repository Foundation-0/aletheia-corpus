# REVIEW-EXOPLANETS-FRONTIER-GLMFLASH — Independent Cross-Family Scientific & Software PR Review of `Foundation-0/exoplanets-frontier` (`zai-glm-5-3-flash`)

- **Date:** 2026-11-25T09:01Z
- **Reviewer:** Zhipu **GLM 5.3 Flash** (`zai-glm-5-3-flash` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `git status` clean)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/exoplanets-frontier-audit-fixes/` (`HEAD dd35be60ed23ef567eb64335fec37a76ce657637`, `7 files, +788/-77`)
- **Verdict:** **`APPROVE`** — All 6 code modules (`hz_core.py`, `cool_io.py`, `mdwarf_hunt.py`, `ttv_track.py`, `report_v3.py`, `vetter.py`) and `tests/test_scientific_hardening.py` audited line-by-line; live `14/14` tests OK (`0.150s`), `cool_vet.py` & `.github/` verified untouched, fail-closed NaN propagation, BLS alignment, TTV look-elsewhere/amplitude cap, deterministic provenance, and vetting logic all sound. Five minor non-blocking observations noted.

---

# Adversarial PR Review — exoplanets-frontier @ `dd35be60` vs `origin/main`

## Verdict: **APPROVE**

7 files, +788/−77, all six audit concerns are addressed with correct fail-closed semantics. 14/14 tests pass. Non-blocking observations listed at the end.

## Scope & hygiene

- `cool_vet.py` and `.github/` are **not touched** by `origin/main..HEAD` (verified via name-only diff filter) — clean.
- Working tree stayed clean (`git status --porcelain` = 0 lines) after test runs; no bytecode written (I set `PYTHONDONTWRITEBYTECODE=1` and used `-B` throughout).
- **Command caveat:** the prescribed `python -I -B -m unittest tests/test_scientific_hardening.py` fails with `ModuleNotFoundError: No module named 'tests'` — `-I` (isolated mode) strips the CWD from `sys.path`, so the `tests` package can't import. I ran the read-only-equivalent `PYTHONDONTWRITEBYTECODE=1 python -B -m unittest tests/test_scientific_hardening.py -v` → **Ran 14 tests in 0.150s — OK**, tree still clean.

## 1. FFI sap/crowd NaN propagation — no crashes, correctly fail-closed

- Sources: `hz_core.py:25` and `cool_io.py:25` now emit `sap = np.full(len, nan)`, `crowd = np.nan` instead of the fake finite `sap=f.copy(), crowd=0.92/0.94`.
- `hz_core.py:47` — `stack_dual` only appends `crowd` when finite and in (0,1]; final fallback is `1.0` (more conservative than the old `0.95`).
- `mdwarf_hunt.py:17-34` — `norm_sap` initializes output to NaN and normalizes only finite-positive per-sector values with a median sanity guard; length mismatch raises `ValueError` (:21), which is caught by `search_one`'s `except Exception: return None` (`mdwarf_hunt.py:104`) — candidate dropped, pipeline survives.
- `vetter.py:19-26` — `vet_signal` returns `passed=False, tier="rejected", vetoes="invalid_signal"` on any non-finite `p/t0/dur/dep/sc/mes`; `vetter.py:28-32` filters non-finite `t/f/fe` and mask-aligns `sap/mdx/mdy`; `vetter.py:38` clips NaN `crowd` → 1.0.
- `report_v3.py:64-66` — certificate JSON is written with `allow_nan=False, sort_keys=True`: NaN upstream values now raise at reporting time instead of silently encoding `NaN` into artifacts (deliberate fail-closed crash, covered by `test_save_phase3_outputs_is_bit_deterministic_and_rejects_nan_json`).

## 2. BLS grid alignment & `calibrated_bls_sde` — sound

- `cool_io.py:87-94` — broadband grid now (a) raises `bg_lo` to `max(0.75, 0.42·pc, max_dur/0.84)` so durations can't exceed the broadband period mesh, (b) **excludes the fine window** `[p_lo, p_hi]` from `p_bg`, removing the old broadband/fine overlap that let the fine peak inflate the background calibration, and (c) falls back to fine-only stats when fewer than 20 background points survive.
- `cool_io.py:29-50` — `calibrated_bls_sde` is strictly conservative: since `mp_ref = max(mp_b, mp_f)` and `mad_ref = max(mad_b, mad_f)`, the result can only be ≤ the fine-grid-only SDE. All-NaN / non-positive-peak inputs → `0.0`; final `isfinite` guard.
- `hz_core.py:76-106` — mirrored hardening in `coherent_seed_bls`: `pc/rs` guard, finite mask, time-sorted, `any(pw > 0)` requirement, finite BLS output guard at :96, `dep > 0` finite at :100, and `beta = max(1.0, pont_beta(...))` at :104 — this clamp also closes an old inflation vector where `pont_beta < 1` would produce `mes_c > mes`. Final :106 rejects any non-finite `mes/mc/sde`.

## 3. TTV look-elsewhere & amplitude bound — sound

- `ttv_track.py:87-101` — 140 sinusoidal trials; accepted best-fit now carries a `2·log(140) ≈ +9.9` BIC penalty (:101) applied only when a trial actually won (`amp_t > 0.0`); if no trial beats the linear χ², `dBIC_ttv` stays 0.0 → cannot classify as `DYNAMICAL_TTV_CANDIDATE` (:102 requires `dBIC_ttv ≥ 10` and `amp_t ≥ 4`). Fail-closed in both directions.
- `ttv_track.py:88` — `max_amp = min(240, max(3·max|rl|, 25))`: a genuine sinusoid of amplitude A regresses out of a linear fit with residuals ~A, so `3·max|rl| ≥ 3A > A`; the 25-minute floor prevents over-tight truncation of small real TTVs. Trials with non-finite coefficients or `amp_c > max_amp` are skipped (:93-96), not trusted.
- Input guards: `extract_transit_times:6-7` → empty lists on invalid args; `fit_ephemeris_models:65-66` → `ValueError` on invalid `p0/t0`; `restack_and_siblings:110-111` → zeroed dict. `n < 2 or unique(E) < 2` → `INSUFFICIENT_EPOCHS` (:73).

## 4. Deterministic provenance & hashing — correct

- `report_v3.py:15-23` — `canonical_files_digest` hashes `json.dumps` with `sort_keys=True`, compact separators, `ensure_ascii`, `allow_nan=False` → byte-canonical.
- `report_v3.py:46-58` — the artifact list is now explicitly sorted by `relative_to(out_dir).as_posix()` before hashing, fixing the old unordered-glob dict nondeterminism; `convergence_certificates.json` excluded by name; `manifest_sha256` hashes only artifacts, so the timestamped certs remain metadata-only.
- `report_v3.py:36` — the report header no longer embeds `{el_s}` seconds, making report bytes reproducible; `cls_c` is now sorted by class name for deterministic table ordering (ordering change vs main is cosmetic).

## 5. Vetting logic — all five changes present and correct

| Change | Location | Assessment |
|---|---|---|
| MES≥15 alias amnesty removed | `vetter.py:44` | Veto fires unconditionally near 0.5/1.0/6.85/13.7 d; covered by `test_alias_veto_fires_even_when_mes_ge_15` |
| Non-finite fail-closed | `vetter.py:13-15, 19-26, 40-43, 115-118` | NaN `mes_c/sde/rp/drt` each veto (`not (isfinite and ok)` pattern); non-finite `heb/nfpp` → FPP 0.99 default |
| Close-blend 0.18 discount removed | `vetter.py:104-114` | sp≤3″ → near-unity weight (~0.98) and `close_beb=True`; |
| ≤3″ blocks Tier S-Val | `vetter.py:105` + tier line ~:114 | `close_beb` forces "Tier N" before the S-Val branch |
| `n_cov ≥ 2` + `pont_beta` inflation | `vetter.py:163-167, 175` | `beta = max(1, pont_beta(...))` scales er and matched-filter SNR (conservative); `CONFIRMED_ON_SCHEDULE` now requires `len(cov) >= 2`; new DATA_GAP guards when in/out samples are too thin |

## 6. Non-blocking observations

1. `ttv_track.py` inconsistency: `fit_ephemeris_models` raises `ValueError` on bad `p0`, while `restack_and_siblings` returns a zeroed dict for the same class of bad input. Both are fail-closed, but the calling code in `converge.py` should be checked to catch the exception path.
2. `vetter.py:111` — the no-centroid blend weight is discontinuous at 8″ (~0.83 just below, 0.18 just above). Conservative on the closer side, but a soft-step function would be cleaner.
3. Unconditional alias veto will also reject genuine ultra-short-period planets landing within 0.8% of 1.0 d — a real scientific trade-off, presumably intentional given the test coverage.
4. Residual (pre-existing, unchanged): `report_v3.py:46-52` will fold stale `*.json` artifacts from previous runs in a persistent `out_dir` into the manifest, and both old and new code assume `fig_d ⊆ out_dir` for `relative_to`.
5. I did not deep-audit `mast_data.stack_tic` / `deep_search` consumers of `hz_core.stack_dual` (outside the diff) — the NaN guarantees for the mdwarf lane rest on `norm_sap` and `vet_signal`'s guards, which cover the audited paths.
