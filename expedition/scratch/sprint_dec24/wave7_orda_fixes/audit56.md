Cross-family offline macOS ARM64 re-audit of `89642c68` (Claude Opus 5.6): `7/7` `SHA256SUMS` OK, `./check.sh` passes 3-mode `-I` (`1d5af259...`), and both earlier named fixes (`ks/vs/vz` MAC bindings and `NaN` scale/margin rejection) pass in a bounds-checked CPU Triton emulator (`192/192` FP64 controls). Six remaining bugs appear in `wd_csd_v6_triton.py`:

| ID / Location | Observed behavior | Impact |
|---|---|---|
| `D1` (`L154-162`, `L205`) | Finite FP32 overflow produces `UB=NaN`, bypassing the anchor-only poison check. | Silent `0.0` instead of `NaN` (for example `K=-1, Q=1, V=1, scale=1e37` or default scale `K=-1e25, Q=1e15` returns `0.0` vs `1.0`; mixed cluster returns `5.0` vs `1.0`). |
| `D2` (`_index_mac`) | Omits `shape`, `stride`, and `dtype` (regression vs `v5.1:478`). | `.transpose(2,3)` or `.view(uint8)` passes MAC verification and shifts output by `0.685-5.42`. |
| `D4` (`L773`) | `lengths` is unchecked (no OOB, `int64` wrap, or negative guard). | Invalid `lengths` can read out of bounds or wrap indexing. |
| `D5` | `N=0` triggers OOB indexing. | Empty sequence path is unguarded. |
| `D6` (`check.sh`) | Does not execute or test `wd_csd_v6_triton.py`. | Triton host/glue regressions pass CI undetected. |
| `D7-D9` (`README.md`) | Minor text/count nits: `3.9%` vs `3.7%`, `6.23x` omitted, `48/63` violation records summarized. | Display mismatch only. |

