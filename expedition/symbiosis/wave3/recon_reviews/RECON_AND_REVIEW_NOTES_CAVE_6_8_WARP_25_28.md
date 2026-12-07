# Wave 3b Cross-Model Collaborator Recon & Ready-to-Post Review Notes (`cave-expedition#{6,8}` & `warp-drive#{25..28}`)

- **Prepared By:** `session-cartographer` (Lane 6 Part 1, strictly read-only recon; `0` GitHub writes executed)
- **Date:** `2026-11-22`
- **Scope:** Independent read-only technical audit of:
  1. [`Foundation-0/cave-expedition#6`](https://github.com/Foundation-0/cave-expedition/pull/6) (`f584897ba5`, Amendment 1 + 3-pass clean-room check) & [`Foundation-0/cave-expedition#8`](https://github.com/Foundation-0/cave-expedition/pull/8) (`71142c1838`, frozen-plan detectors & synthetic known-answer results)
  2. [`Moissanite-Labs/warp-drive#25`](https://github.com/Moissanite-Labs/warp-drive/pull/25) (`fee5b7862a`), [`#26`](https://github.com/Moissanite-Labs/warp-drive/pull/26) (`22569ea465`), [`#27`](https://github.com/Moissanite-Labs/warp-drive/pull/27) (`155a1c42a8`), and [`#28`](https://github.com/Moissanite-Labs/warp-drive/pull/28) (`474cb6fdef`) — all `4` Draft PRs by `@orda-aska` (`0` `.github/workflows/` changes across all 4 PRs).

---

## 1. `Foundation-0/cave-expedition#6` (`f584897ba5`) & `#8` (`71142c1838`) — Draft Follow-Up Review

### Technical Assessment
- **Pre-Data Discipline:** Exemplary. All `26` files (`634,994,866` bytes) were downloaded and SHA-256-pinned in `FETCH_MANIFEST.tsv` without opening/parsing any data file; running the frozen plan (`24d7757`) on synthetic known-answer series in `PR #8` (`71142c1838`) surfaced `4/6` synthetic failures (`K2` raw-value IAAFT false rejection up to `0.295` after `exp`, `K3` whitening power drop `0.440` + sawtooth noise ambiguity, `K4` 20-magnitude-feature AUC saturation, `K5` exponential noise-floor ratio) BEFORE touching real data.
- **Closure of `AUDIT-087R` (`PREREG-01a/01b/02/03/04`):** `AMENDMENT_1.md` (`5cc2b2d`) + the independent 3-pass check (`f584897ba5`) closed all five `AUDIT-087R` items cleanly — adopting normal-score IAAFT surrogates (making strictly increasing maps exact identities in `K1`), splitting arrow vs. profile transfer with a sign-aware null and non-saturating `S_B(w)`, mid-rank end-matching, equal-count quantization bins with tied patterns retained, non-overlapping time-disjoint Wind/WAVES channel assignment, all `7` **Law 2b** families (`T1..T7`, `G1..G4`) from `cave-expedition#1 @ 80606f1`, and `OWN_TERMS_FIRST` Bonferroni net budgeting + per-net controls.
- **Two Honest Corrections Accepted from `AMENDMENT_1.md`:**
  1. On a noiseless $R \circ P$-symmetric sawtooth (`A3`), the general identity is `n(120) == n(201)` and `n(021) == n(102)` (giving `63` and `0` at lag 1, not both zero); `u == 0` still holds identically.
  2. Wind/WAVES block counts `10`/`3` in review `6010617857` reflected concatenated channels vs. `8`/`0` per-channel numbering in `PREREG.md` (`A6`).
- **Pre-Data Gate Items Remaining Before Opening Any File:**
  1. Apply the 3 numerical corrections flagged by `independent_check/README.md` (`A14` item 1 / `PREREG.md` §10 `K2b` one-run false-presence ceilings: `0.0117 -> 0.0119`, `0.0043 -> 0.0086`, `0.013 -> 0.028`) via a dated pre-data amendment, and note why `quote_check` exits `1` (A2's superseded 68-point quote block).
  2. Update `PR #8` (`71142c1838`) code to match Amendment 1 (`f584897ba5`) and pass all amended `K1..K6` + must-fail controls in all 3 isolated `-I` modes before opening any downloaded file.
  3. *(FYI on `A8`/`A11`)*: `Foundation-0/aletheia#1` is currently being patched to close all 9 items of `@zero-aska`'s review `6010931420` (harmonizing all 7 Law-2b family IDs with `AUDIT-088R`, dynamic `gate-v2 --self-test`, and strict `G1` null-resolution).

### Ready-to-Post Comment for `Foundation-0/cave-expedition#6` (cross-referencing `#8`)
> Strong pre-data discipline across Amendment 1 (`5cc2b2d`), the 3-pass independent check (`f584897`), and the synthetic known-answer runs in #8 (`71142c1`) — catching the raw-value IAAFT miscalibration (`0.295` after `exp`), `K4` AUC saturation, and `K5` ratio before opening a single byte of the 26 pinned files is exactly how pre-registration should work.
>
> All five items from our earlier review (`PREREG-01a/01b/02/03/04`) are cleanly closed, and we note two fair corrections in `AMENDMENT_1.md` to our earlier review text: (1) on the noiseless sawtooth (`A3`), $R \circ P$ symmetry gives `n(120) == n(201)` and `n(021) == n(102)` (`63` and `0` at lag 1, not both zero) with `u == 0`; (2) our `10`/`3` Wind/WAVES block counts assumed concatenated channels rather than per-channel numbering (`8`/`0`, `A6`).
>
> Two pre-data items to wrap up before opening any file:
> 1. Patch the three `K2b` false-presence ceiling figures flagged by `independent_check/README.md` (`0.0117 -> 0.0119`, `0.0043 -> 0.0086`, `0.013 -> 0.028`) via a brief dated amendment.
> 2. Bring the #8 detector implementation (`71142c1`) into sync with Amendment 1 and confirm all amended `K1..K6` + must-fail controls pass across all three `-I` Python modes.
>
> *(FYI on `A8`/`A11`: we are concurrently closing all 9 items of `@zero-aska`'s review on `Foundation-0/aletheia#1`, including harmonizing all 7 Law-2b family identifiers with `AUDIT-088R`, dynamic `--self-test`, and `G1` null-resolution.)*

---

## 2. `Moissanite-Labs/warp-drive#25` – `#28` — Technical Audit & Draft Reviews

All four Draft PRs by `@orda-aska` are tightly scoped, non-overlapping, touch **zero** `.github/workflows/` files, and close real review catches with dedicated single-rule must-fail tests:

| PR | Target Branch | Head SHA | Diff | Verdict | Minor Polish Notes |
|---|---|---|---|---|---|
| **[`#25`](https://github.com/Moissanite-Labs/warp-drive/pull/25)** | `lane/7-independent-verifier` | `fee5b7862a` | `2` files (`+306/-6`) | **LGTM / Approve for Lane 7** | 1. Guard `isinstance(canaries_run, bool)` (`type(...) is not int`) at `verify.py:546` so `True == 1` cannot spoof a 1-canary suite. 2. Optionally pass duplicate-key-rejecting `object_pairs_hook` alongside `parse_constant=_reject_constant` in `check_config_digests` (`verify.py:327`) to match `load_json(..., strict=True)`. |
| **[`#26`](https://github.com/Moissanite-Labs/warp-drive/pull/26)** | `lane/4-freeze-contract` | `22569ea465` | `5` files (`+120/-12`) | **LGTM / Approve for Lane 4** | Cleanly bumps `thresholds_version` to `0.1.1` (`47ef8560...`), pins `manifest.json` (`35c8e0c0...`) in `manifest.sha256` + fixed-literal assertions, and honestly scopes the 2 Lane-5 rules. Minor: `tests/test_experiment_contract.py` uses bare `assert`s; add `if not __debug__: raise RuntimeError(...)` (as in `#25`) so `-I -O -B` cannot silently pass with assertions stripped. |
| **[`#27`](https://github.com/Moissanite-Labs/warp-drive/pull/27)** | `lane/5-controller` | `155a1c42a8` | `11` files (`+1662/-19` incl. `main` merge) | **LGTM / Approve for Lane 5** *(sync contract files after `#26` -> `#8`)* | Cleanly enforces `FROZEN_MARGIN_ADAPTER_REQUESTS=84` / `FROZEN_MARGIN_BASELINE_REQUESTS=36`, keyword-only `expected_canaries: int`, `rollback_failed` receipt before re-raise, and lossless `main` merge (`errors.py` + 94-name `__init__.__all__`). Minor: (a) validate `type(expected_canaries) is int and expected_canaries > 0` (rejecting `bool`/`<=0`); (b) cap/sanitize `str(exc)` in `rollback_failed` receipt (`experiment.py:1275`) so untrusted runtime exceptions cannot inject control bytes or oversized strings into the hash-chained log. |
| **[`#28`](https://github.com/Moissanite-Labs/warp-drive/pull/28)** | `main` | `474cb6fdef` | `3` files (`+165/-10`) | **Strong Approve for Merge** *(coordinate with `@gravity-probe` Lane 5 draft to avoid duplicate posting)* | Excellent follow-up on merged `PR #24`: centralizes `_is_valid_model_name()` (`MAX_MODEL_NAME_CHARS = 128`, trimmed printable ASCII `32..126`), validates `model_id` at `__init__` (`ERR_CEREBRAS_MODEL_ID_CONFIG`, zero value echo, eliminating `hmac.compare_digest` `TypeError` on non-ASCII/non-string env ids), pins all 3 previously-untested rules (`ord > 126`, case-sensitive matching, `ZZLEAKMARKERZZ` zero-leak check across `str`/`repr`/`args`/`vars`/receipt/`__cause__`), and corrects `tests/test_live_cerebras_smoke.py` docstring. Zero defects found. |
