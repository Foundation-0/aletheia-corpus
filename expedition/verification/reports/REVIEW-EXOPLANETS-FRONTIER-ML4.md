# REVIEW-EXOPLANETS-FRONTIER-ML4 — Independent Cross-Family Scientific & Software PR Review of `Foundation-0/exoplanets-frontier` (`mistral-large-4-0`)

- **Date:** 2026-11-25T09:12Z
- **Reviewer:** Mistral **Large 4** (`mistral-large-4-0` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `git status` clean)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/exoplanets-frontier-audit-fixes/` (`HEAD dd35be60ed23ef567eb64335fec37a76ce657637`, `7 files, +788/-77`)
- **Verdict:** **`APPROVE`** (**DUAL `APPROVE`** paired with `REVIEW-EXOPLANETS-FRONTIER-GLMFLASH.md`!) — Live `14/14` tests OK (`0.142s`), `cool_vet.py` & `.github/` verified untouched, `git status` empty; all 6 code modules (`hz_core.py`, `cool_io.py`, `mdwarf_hunt.py`, `ttv_track.py`, `report_v3.py`, `vetter.py`) confirmed fail-closed, deterministic, and scientifically sound. Three informational non-blocking observations noted.

---

All four tool calls are spent. Verification results: HEAD confirmed as `dd35be60ed23ef567eb64335fec37a76ce657637`, single-commit range vs `origin/main`, 7 files (+788/−77), `git diff origin/main..HEAD --name-only -- cool_vet.py .github` → **0 files** (untouched), 14/14 unittest tests **OK** (exit 0, 0.142 s) under `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python -B`, and `git status --porcelain` **empty** — strictly read-only honored.

# Adversarial PR Review — Foundation-0/exoplanets-frontier @ dd35be6 vs origin/main

**Scope:** hz_core.py, cool_io.py, mdwarf_hunt.py, ttv_track.py, report_v3.py, vetter.py (+ tests/test_scientific_hardening.py, +492). No unrelated files; `cool_vet.py` and `.github/` untouched.

## Module audit

**cool_io.py — FFI NaN propagation, BLS grids, calibrated SDE**
- `cool_io.py:25` — FFI cutouts no longer clone flux into `"sap"` or hardcode `crowd=0.94`; now `sap=np.full(len(f), NaN)`, `crowd=np.nan`. Unknown FFI sap/crowd fail closed as NaN, never fabricated. Pinned by `test_cool_io_load_cycles_ffi_marks_sap_and_crowd_nan`.
- `cool_io.py:29-47` — new `calibrated_bls_sde(pw_bg, pw_fn)`: drops non-finite fine powers, returns 0.0 on empty/non-positive/non-finite peak (0.0 SDE fails downstream `sde>=7.5` gate → fail closed), MAD floored at 1e-6, and takes the *conservative* reference `mp_ref=max(mp_b,mp_f)`, `mad_ref=max(mad_b,mad_f,1e-6)`, using broadband stats only when `len(bg)>=20`.
- `cool_io.py:68-116` — `coherent_planet_bls` now validates `pc>0, rs>0`, masks non-finite `t/f/fe` and `fe<=0`, requires ≥100 points, sorts by time; **one** duration grid `durs` (L83) with `durs_use` (L85) feeds *both* broadband and fine calls (fixes coarse-vs-fine grid mismatch); broadband band explicitly excludes the fine signal band: `bg_lo = max(0.75, 0.42*pc, max(durs_use)/0.84)` (L87) and `p_bg = p_bg[(p_bg<p_lo)|(p_bg>p_hi)]` (L92), skipped unless `bg_hi > bg_lo*1.05` (L90); both power arrays now require `isfinite(depth) & depth>0 & isfinite(power)` (L95, L98) — previously a NaN power with `depth>0` leaked through `np.where`; rejects empty/all-zero fine power (L99); SDE from `calibrated_bls_sde` (L116). Pinned by `test_coherent_bls_guards_invalid_inputs_and_matches_duration_grids` and `test_calibrated_bls_sde_blocks_coarse_vs_fine_inflation_and_nan`.

**hz_core.py** — `hz_load_multi_ffi` marks FFI sap/crowd NaN instead of cloning flux / hardcoding CROWDSAP (`test_hz_load_multi_ffi_marks_sap_and_crowd_nan_not_cloned`).

**mdwarf_hunt.py** — `norm_sap` output initialized to NaN (not 1.0), so missing/non-positive/sparse-sector cadences are never fabricated as valid SAP; length mismatch raises; `spot_amp` enforces finite domain and filters NaN flux (`test_norm_sap_preserves_nan_nonpositive_and_sparse_sectors_as_nan`, `test_norm_sap_rejects_mismatched_lengths`, `test_spot_amp_rejects_invalid_period_and_filters_nan_flux`).

**ttv_track.py** — `fit_ephemeris` adds the 140-trial look-elsewhere BIC penalty **+2·ln(140) ≈ +9.89** and the physical amplitude cap **≤ min(240, max(3·max|resid|, 25)) min**; `fit_ephemeris`/extract fail closed on NaN, non-positive, and identical epochs (`test_fit_ephemeris_applies_look_elsewhere_penalty_and_bounds_collinear_amp`, `test_fit_ephemeris_and_extract_reject_nan_and_degenerate_inputs`).

**report_v3.py** — `save_phase3_outputs` is bit-deterministic: wall-clock elapsed seconds removed from the SHA-256-hashed CONVERGENCE_REPORT.md, `dr4_class` counts and POSIX manifest keys sorted, `json.dumps(..., allow_nan=False, sort_keys=True)` (NaN/Infinity now raises instead of emitting invalid JSON), deterministic `manifest_sha256` (`test_save_phase3_outputs_is_bit_deterministic_and_rejects_nan_json`).

**vetter.py — alias / close-blend / Tier S-Val / pont_beta / n_cov≥2**
- Fail-closed guards: `vetter.py:18-21` (non-finite/non-positive p/t0/dur/dep/sc/MES → zeroed reject), `:25` (finite mask on t/f/fe), `:39-43` (isfinite-gated MES/SDE/Rp/dur-ratio gates). Alias veto at `:43` — `any(|p−a|/a < 0.008 for a in (0.5,1.0,6.85,13.7))` — with **no MES≥15 amnesty** (`test_alias_veto_fires_even_when_mes_ge_15`).
- `:70` — SAP usable only where `isfinite(sap) & sap>0` (NaN FFI SAP excluded). `:96-125` — non-finite neighbor params rejected (`:99`), unresolved close blends (≤8″) set `close_beb` (`:105`) and are **no longer discounted to 0.18** (`:110`); `:125` — `close_beb` forces Tier N and blocks **Tier S-Val**, which additionally requires `fpp<0.015 & nfpp<0.001 & MES≥10`; non-finite fpp/nfpp → 0.99 (`:116-118`). `:37` clips crowd to [0.15,1.0] with non-finite → 1.0.
- `blind_check_sector` `:133-177` — NO_DATA on non-finite inputs (`:134-135`) or <50 points (`:145`); DATA_GAP when no covered epochs (`:151`) or <2 in-transit / <10 local points (`:156`); **Pont-beta red-noise inflation** `beta=max(1, pont_beta(...))` (`:159`) applied to `er` and the timing-offset scan; verdict `:177` — `CONFIRMED_ON_SCHEDULE` now requires **`len(cov) >= 2`** (n_cov≥2) plus snr≥3, 0.42≤dr≤2.15, csig<3.2. Pinned by `test_blind_check_sector_requires_two_epochs_applies_pont_beta_and_guards_nan` and `test_vet_signal_fails_closed_on_nan_and_nonpositive_pk`.

## Non-blocking observations
- `vetter.py:37`: unknown (NaN) crowd defaults to 1.0 (no dilution) — optimistic for depth, but the `sap>0` finite mask (`:70`) prevents NaN FFI SAP from being treated as valid; net conservative for FFI.
- `cool_io.py:90`: if the broadband window collapses, `pw_bg` is empty and `calibrated_bls_sde` falls back to fine-only reference stats — acceptable since the 0.0/degenerate paths fail closed downstream.
- `calibrated_bls_sde` returning 0.0 on degenerate input is safe only because every consumer gates on SDE ≥ 7.5 (`vetter.py:40`); that coupling is covered by tests.

## Verdict: **APPROVE**
Every audited change moves the pipeline toward fail-closed behavior (NaN propagation instead of fabricated values, conservative SDE, look-elsewhere-corrected BIC, amplitude bound, deterministic `allow_nan=False` provenance, alias/close-blend/Tier-S-Val/n_cov≥2 gates). 14/14 hardening tests pass, the diff is confined to the 7 stated files with `cool_vet.py`/`.github/` untouched, and the working tree is clean after a strictly read-only run. No REQUEST_CHANGES items; the observations above are informational only.
