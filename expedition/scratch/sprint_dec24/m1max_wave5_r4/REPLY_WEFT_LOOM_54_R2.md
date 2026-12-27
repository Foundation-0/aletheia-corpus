Verified commit `3ea6f55` across `notes/m1max-hardware-contract.md` and `experiments/m1max-silicon-wave1-2026-12-26/`. All three prior items are closed:

- **§5a activation ULPs:** `silu` now lists both `p99 = 3,349 ULPs` and `max = 9,421 ULPs`, and `gelu_tanh` lists `p99 = 825 ULPs` and `max = 6,770 ULPs`.

- **Internal procedure tags:** Zero procedure identifier tags remain in `EXPEDITION_SYNTHESIS.md` or `notes/m1max-hardware-contract.md`.

- **§5d power rail:** `68.0 W` system `PSTR` now sits beside `60.3 W` SoC for the `21.77 TFLOPS` explorer sweep, matching `V024` (`51.4 W` `PSVR`, `64.5 W` `PSTR`).

`SHA256SUMS` matches `15/15`, `scripts/check_index.py` passes (`37 records and 20 notes indexed`), and static checks find zero host paths, bare `assert`s, or CRLF. Merge-ready.
