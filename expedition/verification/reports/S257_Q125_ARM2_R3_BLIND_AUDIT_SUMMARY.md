# BLIND_AUDIT_Q125_ARM2_R3_VIBE

- Source log: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_Q125_ARM2_R3_VIBE.json` (`sha256:e65a0d637286caeb`)

All docstring literals verified against `ARM2_RESULTS.json`:

- Module docstring (lines 14–15): `3,106 test post-R5-quarantine from 3,115 raw` matches `summary.n_test = 3106`, `n_test_raw = 3115`. Consistent.
- Class docstring (lines 998–1002): `120,928 weights` matches `total_params = 120928`; `67,260 B / 66,236 B` (4 bpw), `52,144 B / 51,120 B` (3 bpw), `49,132 B / 48,108 B @ 2.801 payload bpw` (L1d-pinned) all match the `part_a_sp_resnet` per-seed impedance blocks exactly (including L2/L1d tiers and 284.90 GB/s). KiB conversions check out (65.68 / 50.92 / 47.98 KiB).

No P0/P1/P2 defects found in the audited regions.

DEFECTS: NONE
OVERALL VERDICT: PASS
