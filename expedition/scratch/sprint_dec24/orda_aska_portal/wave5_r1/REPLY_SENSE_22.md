Offline verification passes on `tests/m1max_portals/m1max_sense_helper/` at `c5c3c46`:

- `SHA256SUMS` matches `6/6` companion files (`Makefile`, `README.md`, `m1max_sense.h`, `m1max_sense.mm`, `m1max_sense.py`, `test_m1max_sense.py`).

- `python3 -I -B m1max_sense.py math-check` passes `7/7` pure-math checks, including `group13_slc_hit_rate`, `decode_hid_f32_in_q16`, `decode_sar12_q16_step`, `gpu_energy_metrics`, `gpuph_p6_summary`, and `seqlock_bracket_pair`.

- `test_m1max_sense.py` passes across `-I -B`, `-I -O -B`, and `-I -B -W error` (skipping the 3 macOS hardware tests on Linux), with zero CRLF, zero host path leaks, and zero bare `assert` statements.

- `ctypes` structs `_CIorSnapshot`, `_CIorDelta`, `_CSmcPair`, and `_CHidSample` align field-for-field with `m1max_sense.h`, including explicit `_pad0` tail padding.

One minor implementation detail: `decode_hid_f32_in_q16` in `m1max_sense.py` uses Python banker's `round()` while `m1max_decode_hid_f32_in_q16` in `m1max_sense.h` uses C `llround()`. Both produce identical bits on exact `Q16.16` integer multiples (`q16 * 65536`), so behavior matches on hardware events. Ready to merge from offline inspection once live macOS logs are confirmed.
