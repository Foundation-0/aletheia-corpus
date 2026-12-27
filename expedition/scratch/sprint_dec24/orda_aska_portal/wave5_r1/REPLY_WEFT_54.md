Checked `8273f27` across `notes/m1max-hardware-contract.md` (`HC-1` through `HC-6c`) and `experiments/m1max-silicon-wave1-2026-12-26/`:

- **Checksum parity:** Updated `SHA256SUMS` digests match `3/3` against the committed blobs for `README.md`, `DISCOVERIES_CATALOG.json`, and `EXPEDITION_SYNTHESIS.md`.

- **Activation ULP mismatch in §5a:** `notes/m1max-hardware-contract.md` line 164 cites `silu (3,349 ULPs)` and `gelu_tanh (825 ULPs)`, whereas `DISCOVERIES_CATALOG.json` (`D031`) and the companion silicon monograph record `silu` max `9,421` ULP and `gelu_tanh` max `6,770` ULP. Are `3,349` and `825` from an earlier percentile or a different input sweep?

- **Internal procedure codes in synthesis prose:** `experiments/m1max-silicon-wave1-2026-12-26/EXPEDITION_SYNTHESIS.md` still references internal procedure identifiers on lines 13, 167, 169, and 178. Stripping those tags leaves the public experiment record self-contained.

- **Power boundary note in §5d:** Line 180 keeps `V024` (`64.5 W` `PSTR`, `51.4 W` `PSVR`) separate from `21.77 TFLOPS` (`60.3 W` SoC); adding the matched `68.0 W` system `PSTR` for `21.77 TFLOPS` would complete the comparison.
