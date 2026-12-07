# Fix: Replace Bare `assert` Guards in `verify.py` with `-O`-Safe `CheckFailure` Checks and Bind Control 1 to `45 pF` Shunt

## Summary

On `main @ ed0a5e10`, `verify.py` had two verification-integrity gaps:

1. **Nine bare `assert` statements on trust paths (`L122, L132, L133, L137, L140, L144, L145, L149, L160`):** Because `python3 -O` strips every `assert`, running `python3 -O verify.py --write` on a broken model (for example `hook_lead_ns=12.0 -> 0.0` or `C_stray_pF=45.0 -> 0.0`) silently overwrote `results/certificate.json` with `parasitic_artifact_flagged: false` and `"rejected": false`, exiting `0` and printing a hardcoded `(5/5 controls): OK` summary — the same `-O` forgery hazard tracked in `aska-physical/cfrp-masts#3` and fixed in `aska-physical/cfrp-masts#4` and `aska-physical/funi-frame#4`.
2. **Control 1 (`verify.py:154`) ignored the `45 pF` shunt case:** Control 1 (`"unguarded_45pF_stray_capacitance_passes_without_negative_Td_flag"`) checked only `fit_clin_corrupt["parasitic_artifact_flagged"]` (`C_stray_pF=0.0, hook_lead_ns=12.0`) and never checked `fit_clin_shunt["parasitic_artifact_flagged"]` (`C_stray_pF=45.0`).

This surgical fix mirrors `aska-physical/cfrp-masts#4` without changing any physical model constant or `results/certificate.json` (`2 files changed, +293/-11`, commit `8876f1de`):

1. **`verify.py`:**
   - Adds `CheckFailure(RuntimeError)` and `require(ok: bool, message: str) -> None`.
   - Replaces all nine bare `assert` statements with explicit `-O`-safe `require(...)` checks carrying descriptive diagnostics.
   - Binds Control 1 (`verify.py:187-190`) to `bool(fit_clin_corrupt["parasitic_artifact_flagged"] and fit_clin_shunt["parasitic_artifact_flagged"])`, requiring **both** the negative-`Td` hook mismatch and the `45 pF` unguarded shunt capacitance to be flagged while keeping `results/certificate.json` **byte-for-byte unchanged** (`sha256: 0fc25ed8ef22bc42f7427a551a0f1f043847caf1861c870e251585469ba420ad`).
   - Formats the final `[PASS]` control tally dynamically from `cert["must_fail_controls"]` (identical output `(5/5 controls): OK` on valid certificates).
2. **`tests/test_verify_O_safety.py`:**
   - Zero-bare-`assert` `unittest` regression suite proving (with `OPENBLAS_NUM_THREADS=1`):
     - Clean-tree `verify.py` passes across `-I -B`, `-I -O -B`, `-I -B -W error`, and `-I -O -B -W error`; `--write` is byte-identical; tampered `results/certificate.json` exits `1`.
     - Tampering `hook_lead_ns=12.0 -> 0.0` and `C_stray_pF=45.0 -> 0.0` both fail closed with `CheckFailure` across `verify.py`, `verify.py --write`, and post-write `verify.py` under **both** `python3 -I -B` and `python3 -I -O -B`, leaving `results/certificate.json` byte-for-byte untouched.
     - Dedicated Control-1 regression test proving Control 1 itself fails closed under `-I -O -B --write` when `fit_clin_shunt["parasitic_artifact_flagged"]` is `False` even if `fit_clin_corrupt["parasitic_artifact_flagged"]` remains `True`.
     - Direct in-process unit checks covering all nine `require(...)` guards and exact strict-inequality boundaries (`Td_ns == -1.5`, `Td_ns == 10.0`, `cond_7 == 1.25 * cond_50`).

## Before vs. After Reproducer Receipts (`OPENBLAS_NUM_THREADS=1 python3 -I -O -B`)

| Tamper Case | Mode | `verify.py` | `verify.py --write` | `verify.py` after write | `results/certificate.json` |
|---|---|---:|---:|---:|---|
| `hook_lead_ns=12.0 -> 0.0` | Before (`main @ ed0a5e10`, `-O`) | `1` | **`0` (bug)** | **`0` (bug)** | **Forged (`flagged: false`, `Td_ns: 2.0`, Control 1 `false`)** |
| `hook_lead_ns=12.0 -> 0.0` | After (`-I -B` & `-I -O -B`) | `1` | **`1`** | **`1`** | **Unchanged (`flagged: true`, `Td_ns: -10.0`)** |
| `C_stray_pF=45.0 -> 0.0` | After (`-I -B` & `-I -O -B`) | `1` | **`1`** | **`1`** | **Unchanged (`flagged: true`, `Td_ns: 19.9319`)** |
| `fit_clin_shunt` unflagged alone | After (`-I -O -B --write`) | — | **`1`** | — | **Unchanged (Control 1 fails closed)** |

## Verification Receipts

- **4-Mode Isolated `-I` Runs (`OPENBLAS_NUM_THREADS=1`, `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):** `verify.py` and `tests/test_verify_O_safety.py` pass across all 4 modes; `unittest discover -s tests` passes across `-B`, `-O -B`, `-B -W error`.
- **`aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`:** **`PASS`** (`6` files, `2` `.py`, `1` `.json`, `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` safety findings, `0` `.github/` diffs).
- **`aletheia v2.0.0 mutate verify.py --work-root . --max-mutants 0 --add-cwd`:** **`11/14` (`78.57%`) KILLED** (`10/10 = 100.0%` of all guard removals `guard_if_reject` + `guard_require_call`, plus `M012` `cond_7 < 1.25 * cond_50 -> <=`, `truncated=False`; the 3 surviving `boundary_cmp_require` mutants are `<` vs `<=` on float tolerances `1e-14` (`M002`) and `1e-4` relative error (`M005` at `410.0`, `M010` at `1850.0` — where no IEEE-754 float64 `x` satisfies `abs(x - base)/base == 1e-4`, making `M005` and `M010` exact float64-equivalent mutants)).
- **Touched File SHA-256 Digests (`commit 8876f1de0ed485ad9f7f6f594ed2b2294e47aa9c`):**
  - `verify.py`: `7ef6aa91025860082408a02aa0af0f6746a7acc96a7a364e27ef506b7a8050ec`
  - `tests/test_verify_O_safety.py`: `794190e9205680051611188f35b44aea18b5a65fb69a1f490759fb5bd6b56333`
  - `results/certificate.json` (unchanged): `0fc25ed8ef22bc42f7427a551a0f1f043847caf1861c870e251585469ba420ad`
