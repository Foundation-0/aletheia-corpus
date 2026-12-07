# Fix: Replace Bare `assert` Guards in `verify.py` with `-O`-Safe `CheckFailure` Checks

## Summary

`verify.py` previously used five bare `assert` statements (`L89`, `L116`, `L117`, `L118`, `L127` on `main @ d53f85a3`) to enforce the First-Law harvested-power ceiling (`< 20%` fluid loss), hybrid/piezo power thresholds, pressure-drop limit (`< 6.0 Pa`), and the all-controls-rejected gate before writing `results/certificate.json`. Because `python3 -O` strips every `assert` statement, running `python3 -O verify.py --write` on a broken model silently overwrote `results/certificate.json` with false claims / `"rejected": false` controls and exited `0` (printing a hardcoded `(5/5 controls): OK` summary) — the same hazard tracked in `aska-physical/cfrp-masts#3` and fixed in `aska-physical/cfrp-masts#4` and `aska-physical/funi-frame#4`.

This surgical fix mirrors `aska-physical/cfrp-masts#4` without altering any physical constant or `results/certificate.json` (`2 files changed, +197/-6`, commit `d165a3f0`):

1. **`verify.py`:**
   - Adds `CheckFailure(RuntimeError)` and `require(ok: bool, message: str) -> None`.
   - Replaces all five bare `assert` statements with explicit `-O`-safe `require(...)` checks carrying descriptive failure messages.
   - Formats the final `[PASS]` control tally dynamically from `cert["must_fail_controls"]` (identical output `(5/5 controls): OK` on valid certificates).
   - Leaves `results/certificate.json` **byte-for-byte unchanged** (`sha256: c93eb98b2431b2b733cb1702594c5dc1e00a77fc811d663cea561f20cb0c0170`).
2. **`tests/test_verify_O_safety.py`:**
   - Pure-stdlib, zero-bare-`assert` `unittest` regression suite proving:
     - Clean-tree `verify.py` passes across `-I -B`, `-I -O -B`, `-I -B -W error`, and `-I -O -B -W error`; `--write` is byte-identical; tampered `results/certificate.json` exits `1`.
     - Tampering `k_em = 1.85 -> 0.05` (low power: `P_1.8ms = 0.0032 mW < 0.08 mW`) and `k_em = 1.85 -> 15.0` (First-Law violation: `58.977 / 202.91 mW = 29.1% > 20%`) both fail closed with `CheckFailure` across `verify.py`, `verify.py --write`, and post-write `verify.py` under **both** `python3 -I -B` and `python3 -I -O -B`, leaving `results/certificate.json` byte-for-byte untouched.
     - Direct in-process unit checks covering all remaining guards (`piezo_only_4ms < 0.08`, `dP_total_Pa < 6.0`, and must-fail control rejection) including exact strict-inequality boundaries (`== 0.08 mW`, `== 6.0 Pa`).

## Before vs. After Reproducer Receipts (`python3 -I -O -B`)

| Tamper Case (`verify.py:83`) | Mode | `verify.py` | `verify.py --write` | `verify.py` after write | `results/certificate.json` |
|---|---|---:|---:|---:|---|
| `k_em = 1.85 -> 0.05` (low power) | Before (`main @ d53f85a3`, `-O`) | `1` | **`0` (bug)** | **`0` (bug)** | **Forged (`P_1.8ms = 0.0032 mW`, 1 control `false`)** |
| `k_em = 1.85 -> 0.05` (low power) | After (`-I -B` & `-I -O -B`) | `1` | **`1`** | **`1`** | **Unchanged (`P_1.8ms = 0.104 mW`)** |
| `k_em = 1.85 -> 15.0` (First Law `>20%`) | Before (`main @ d53f85a3`, `-O`) | `1` | **`0` (bug)** | **`0` (bug)** | **Forged (`58.977 / 202.91 mW = 29.1%`, 1 control `false`)** |
| `k_em = 1.85 -> 15.0` (First Law `>20%`) | After (`-I -B` & `-I -O -B`) | `1` | **`1`** | **`1`** | **Unchanged (`0.9244 / 202.91 mW`)** |

## Verification Receipts

- **4-Mode Isolated `-I` Runs (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):** `verify.py` and `tests/test_verify_O_safety.py` pass across all 4 modes; `unittest discover -s tests` passes across `-B`, `-O -B`, `-B -W error`.
- **`aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`:** **`PASS`** (`6` files, `2` `.py`, `1` `.json`, `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` safety findings, `0` `.github/` diffs).
- **`aletheia v2.0.0 mutate verify.py --work-root . --max-mutants 0 --add-cwd`:** **`9/10` (`90.0%`) KILLED** (`6/6 = 100.0%` of all guard removals `guard_if_reject` + `guard_require_call` and `3/4` `boundary_cmp_require`, `truncated=False`; sole survivor `M002` is the continuous-float `<` vs `<=` equality boundary on `P_tot_mW * 1e-3 < 0.20 * P_fluid_W` at `verify.py:99`).
- **Touched File SHA-256 Digests (`commit d165a3f0dc4bac5102bffec7dee9d2654e1406b2`):**
  - `verify.py`: `f3bfd4af8ac5ef7902751449fcf51ceb2d1598bed5aa9d399cc5a4ecf5691e25`
  - `tests/test_verify_O_safety.py`: `2bef53af834fb3aa3f18c267e0f32185b4c4ca216bfd131541dcfc6a3d6c068a`
  - `results/certificate.json` (unchanged): `c93eb98b2431b2b733cb1702594c5dc1e00a77fc811d663cea561f20cb0c0170`
