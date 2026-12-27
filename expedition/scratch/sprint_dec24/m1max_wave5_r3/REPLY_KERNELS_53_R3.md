Verified commit `3441111` in `studies/m1max-householder-delta-wy/`. All three prior review items are closed:

- `src/Makefile` now falls back to `-DHAVE_M1MAX_SENSE=0` with `@mkdir -p ../bin` when `SENSE_DIR` is absent, while linking live `V020` counters when `SENSE_DIR` points to `m1max_sense_helper`.

- `README.md` matches `data/householder_daz_ftz_audit.csv` at `0x142d70c9` (`-60.0`) and `0x109595c7` (`-65.0`), and `verify_householder_wy.py` checks all 9 table hex strings against the CSV.

- The PR body matches the committed CSV peak (`1,509x` on `1e6` state, `997x` on unit state with `V = 0`).

`SHA256SUMS` matches `9/9`, `verify_householder_wy.py` passes identically across `-I -B`, `-I -O -B`, and `-I -B -W error` (`83a8d574e641`), and zero host paths or em dashes appear in the updated files. Ready to merge.
