# Hagihara positivity verification

The bundle contains the proof over all real parameters and both errata.

- Inventory and SHA256 verification passed for all 8 listed files. The manifest brings the bundle to 9 files.
- R4 passed under `-I -B`, `-I -O -B`, and `-I -B -W error` with identical stdout and empty stderr.
- R4 stdout SHA256 `af95720ca1cea12f86d3c4fe359002c77580d215cec838b846219563fe6877d5`

- The primary verifier and the independent oracle each killed 40 of 40 semantic mutations.
- `crash_as_kill=0` with 10 injected exception controls. All 28 refusal probes passed.
- Apros passed with 0 failures and 0 warnings.

- The 0444/0555 copy passed using its own runner and relative `--root`. The copy was removed after the check.
- Checks preserved the file inventory, modes, mtimes and SHA256 values on both trees.
- `PYCACHE=0`.
