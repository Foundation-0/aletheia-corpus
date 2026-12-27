Cross-family offline macOS ARM64 audit of `3c842d3b` (independent Claude Opus 5.6 and Codex reviews): `3/3` `SHA256SUMS` OK and `./check.sh` passes 3-mode `-I` (`3f0826c1...`, payload `c1750b43...`); `|S_8|=68`, `3.3477x` isolated arithmetic, and AoS `264 B` (`s=66`) raw `2`-way beating all swizzles across all `32,768` bases hold. Four confounds limit the broader claims:

| Area | Observed behavior | Impact |
|---|---|---|
| 3-digit `1`-way SoA | Fails at non-zero base offsets: minimal aligned witness `s=64, b=64` hits `2`-way. | Exact `1`-way condition is `b mod 1024 < s` (only `6.25%` of bases at `s=64`); 4 KiB alignment or object-relative swizzle avoids it. |
| `T=9` (`c=2`) & 2-opt | Assumes an isolated 8-wire group; adding adjacent shield raises `c=3` (`1.39x` shielded), adjacent group raises `c=4` (`0.94x` unshielded Area-EDP where `S_8` loses). Applying 2-opt to `6w` cuts EDP from `3.35x` to `1.999x` (`1.50x` Area-EDP). | Headline `3.35x` EDP depends on both isolated wiring and asymmetric 2-opt. |
| Trace-order control | Reordering the trace flips the winner to offset coding. | Result is sensitive to trace order. |
| Rounding & codec | `README.md` shows `171.224` vs `171.223` and `3.3005x` vs `3.3006x`, with no runnable escape codec or histogram extractor. | Minor rounding mismatch; codec path is not runnable end-to-end. |

Live M1 Max Apple7 Metal benchmarks of SoA `256 B` / `512 B` vs AoS `264 B` (`s=66w`), `s=33`, and rectangular XOR are running now.

