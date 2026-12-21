# Tidepool v2.5 Implementation & Controlled 30s Pilot: Fixing `V4-3` + Breaking the `Eq. 10 R_ret = 0.3811` Readout Wall (`onóna` TwinHead + `Engram` Hashed N-Gram Memory + `chorus-grad` Sigsoftmax)

## Context & Verified Baseline (`REPORT_W24_LPI239_TIDEPOOL_V24_PILOT.md`)
`Tidepool v2.4` PASSED **5 out of 6 gates simultaneously**:
- `G1`: `33,683` vs AR `26,398 sites/s` (`1.276x` FASTER than AR; `V4-1` AVX-512 pressure solver `194.02 -> 71.18 us` = `2.726x`).
- `G3`: `distinct2 = 0.9646`, `0` invalid UTF-8.
- `G4`: `W4 KL = 0.000137`, `16/16` parity.
- `G5`: **`1.0255x`** (`V4-2` SIMD cert **`0.001697 ms/cert`**, `0` flips, `0` bound violations).
- `G6`: `replay = 1`.
- **Remaining Wall (`G2` Val BPB `5.059` vs AR `2.515`) has TWO exact certified roots:**
  1. `V4-3` caused `+0.241 BPB` regression (`C1 = 5.081` vs `C3 = 4.840`, while `V4-5` alone IMPROVED `4.861 -> 4.840`!).
  2. Fixed `GF(16)` readout `W in R^(256 x 64)` annihilates `61.89%` of cross-entropy gradient (`Eq. 10 R_ret = 0.381105`) AND lacks multi-gram conditional context.

## Your Surgical, Focused Mission (`v2.5` — Keep `V4-1` + `V4-2` + `V4-5`, Surgical Edits ONLY!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W24_LPI239_TIDEPOOL_V24_PILOT.md` first, then implement ONLY these clean `v2.5` additions in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (preserve `v2.3`/`v2.4` flags intact so all existing 171 self-tests still pass!):

1. **`V5-1` Disable `V4-3` & Decouple `V4-5` Slot 22:**
   - Default `V4-3` OFF (restoring full all-hidden-suffix training targets that kept `gate ~ 0.50` and `C3 = 4.840 BPB`).
   - Give `V4-5` learned per-site pressure weights their own dedicated parameter vector (eliminating the slot-22 dual-read aliasing observed in `v2.4` P1).
2. **`V5-2` `onóna` Post-Softmax Twin-Table Readout (`arXiv:2611.10556v2`, Directly Breaking `Eq. 10 R_ret = 0.3811`!):**
   - Replace the fixed `GF(16)` readout bottleneck with a learned low-overhead AVX-512 twin-table readout (`TwinHead`: two learned `256 x d` tables `E0, E1` + per-token or context-conditioned smooth mixing gate / dual-channel post-softmax or logit-mixture rank escape breaking the `d+1 -> 2d+1` rank wall!).
   - Must stay W4-quantizable (`G4` KL `< 0.01`, `16/16` parity!) and preserve exact `G5` certified early-exit upper bounds (`0` flips, `0` bound violations, `< 0.01 ms/cert`)!
   - Measure `arXiv:2603.10145v2` `Eq. 10 R_ret` on the trained `v2.5` head vs `v2.4`'s `0.381105` (target: **`R_ret >= 0.85`**!).
3. **`V5-3` `Engram` Hashed N-Gram Conditional Memory (`arXiv:2601.07372v2`, Zero-Matrix-Multiply O(1) Lookup!):**
   - Add an online-updated / gradient-trained O(1) hashed 2-gram, 3-gram, and 4-gram conditional logit table (`NgramMemory`) reading strictly from the already-revealed context bytes (ZERO leakage from masked/future bytes — verify strictly in `self_test_v2`!), quantized cleanly for `G4` W4 parity and bounded cleanly for `G5` cert!
   - Remember: keep lookup cache-friendly (L1/L2 sized, e.g., `4096` or `8192` buckets x compact rank/byte-projection or direct hashed top-k/low-rank byte deltas) so `G1` throughput stays **`>= 1.0x` AR**!
4. **`V5-4` `chorus-grad` Generalized Sigsoftmax Gate (`LPI-257B`):**
   - Apply the smooth `chorus-grad` multiplier / Sigsoftmax scaling on the residual-to-prior blend gate so gradient flow stays alive without collapsing `gate` or destabilizing training.
5. **Compile, Self-Test, Controlled 30s/Arm Interleaved Pilot & Report:**
   - Remove any stray debug files (`dbg_v24*`) in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`.
   - Compile with `make` (AVX-512), run full `self_test` (including new `v2.5` non-leakage, `TwinHead` W4 parity, `Engram` causality, `G5` cert soundness, and `R_ret` checks).
   - Run the controlled 30s/arm interleaved pilot (`Final_v25`, `AR_final`, `C3_v24_noV43` matched baseline!) wrapped in `host_resource_guard.py` (`MemAvailable >= 12 GiB`; stage JSONs in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v25_pilot/`, `WEIGHTS=0` in `expedition/` and `tidepool/`!).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W25_LPI239_TIDEPOOL_V25_PILOT.md` (**ZERO em dashes `\u2014`!**) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V25_PILOT.md` (`<=20L`, **ZERO em dashes!**) with exact `G1..G6`, `R_ret` jump (`0.3811 -> ?`), Val BPB jump (`4.840 -> ?` vs AR `~2.51`), ablation breakdown (`TwinHead` vs `Engram` vs `Sigsoftmax`), and verdict (`GO_TO_220S` if `G1..G6` pass or dramatic `G2` closure, else `NEXT_STRUCTURAL_PEEL`).
