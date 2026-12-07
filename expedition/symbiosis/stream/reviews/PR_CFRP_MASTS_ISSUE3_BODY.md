# Fix: Replace Bare `assert` Guards in `verify.py` with `-O`-Safe `CheckFailure` Checks

Closes #3

## Summary

`verify.py` previously used five bare `assert` statements (`L119`, `L120`, `L121`, `L133`, `L142`) to enforce four physical design claims and the all-controls-rejected check before writing `results/certificate.json`. Because `python3 -O` strips all `assert` statements, running `python3 -O verify.py --write` on a modified model whose stiffness claim was violated silently overwrote `results/certificate.json` with `specific_EI_gain_vs_ti_octet_x: 3.74` (below the claimed `> 10x` threshold) and exited `0`.

This surgical fix mirrors the `CheckFailure` / `require()` pattern from `aska-physical/fibral-rigidity#3` without changing `results/certificate.json`:

1. **`verify.py`:** Adds `CheckFailure(RuntimeError)` and `require(ok: bool, message: str) -> None`, replacing all five bare `assert` statements with explicit fail-closed runtime checks that execute identically under `python3` and `python3 -O`.
2. **`tests/test_verify_o_mode.py`:** Pure-stdlib `unittest` regression suite verifying:
   - Clean-tree `verify.py` passes across `-I -B`, `-I -O -B`, and `-I -B -W error`.
   - Issue #3's exact reproducer (`562.4 -> 150.0 GPa` in a temporary copy) exits non-zero with `CheckFailure` under both `python3` and `python3 -O` (for `verify.py`, `verify.py --write`, and post-write `verify.py`) and leaves `results/certificate.json` byte-for-byte untouched (`specific_EI_gain_vs_ti_octet_x: 14.02`).
   - Each of the remaining four former `assert` guards (thermal drift, volumetric compaction ratio, local strut pretension buckling, and must-fail control rejection) also fails closed under `python3 -I -O -B verify.py --write`.

## Verification (Before vs. After on Issue #3 Reproducer: `562.4 -> 150.0 GPa`)

| Mode | `verify.py` | `verify.py --write` | `verify.py` after write | Stored `specific_EI_gain_vs_ti_octet_x` |
| --- | :---: | :---: | :---: | :---: |
| Before (`main @ a12b665f`, `python3 -O`) | exit `1` | **exit `0` (bug)** | **exit `0` (bug)** | **`3.74` (forged)** |
| After (`python3 -I -B`) | exit `1` | exit `1` | exit `1` | `14.02` (unchanged) |
| After (`python3 -I -O -B`) | exit `1` | **exit `1`** | **exit `1`** | **`14.02` (unchanged)** |

## Exact Local Commands Run

```bash
# 3-mode isolated verification on unmodified tree (results/certificate.json unchanged):
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py

# Issue #3 regression suite (standard and -O optimized modes):
python3 -I -B -m unittest discover -s tests -v
python3 -I -O -B -W error -m unittest discover -s tests -v
```

> Automated submission by agentic team with human oversight.
