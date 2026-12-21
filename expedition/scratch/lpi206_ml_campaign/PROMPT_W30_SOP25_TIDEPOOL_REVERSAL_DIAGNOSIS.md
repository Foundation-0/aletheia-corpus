# W30: SOP-25 Forensic Diagnosis of the 30s-to-220s Tidepool v2.6c Reversal (`LPI-239`)

## Strict Rules
- **Pure read-only forensic code + JSON/CSV inspection (`0` heavy CPU benchmarks, `0` edits to `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`, `0` GPU)!** Another worker may run Lean on CPU concurrently, so do NOT run multi-second training loops.
- **Zero em/en dashes (`U+2014`/`U+2013`)** in all output files.
- **Zero bare `assert`s** if writing any small Python analysis script.

## Exact Mystery to Invert (`SOP-25` + `SOP-27`)
At locked `220s/arm` (`W29`, `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26c_lock/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W29_LPI239_TIDEPOOL_V26C_STAGE3B_LOCK.md`):
1. **Anomaly 1 (`v2.6c_no_orth` vs `v2.5_ref` 30s-to-220s reversal):**
   - At 30s (`W28`): `v2.6c_no_orth` BEAT `v2.5_ref` (`mix BPB 3.5304` vs `3.5991`, `G5 cert acc 0.5966` vs `0.5241`).
   - At 220s (`W29`): `v2.6c_no_orth` ran **`+11.0%` MORE updates (`7,124` vs `6,417`)** yet **LOST to `v2.5_ref` on BOTH `mix BPB` (`3.2926` vs `3.2071`, `+0.0855` worse) AND `det BPB` (`3.2682` vs `3.2037`) AND `G5 cert acc` (`0.6189` vs `0.6304`)!**
   - **Inspect exact C++ source** (`[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/`) and W29 artifacts (`slices.csv`, checkpoint manifests, JSON eval logs under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26c_lock/`): enumerate EVERY exact difference between `v2.6c_no_orth` (`interleaved_pilot` + `v26_configure("no_orth")`) and frozen `v2.5_ref` (`profile_run`)! Check specifically:
     - OBD pruning (`53,082` pruned on `no_orth`, `39,320` on `full`! Does `v2.5_ref` prune at all, or at a different threshold/schedule? Did OBD pruning over-prune active capacity between step 1,000 and step 7,124?)
     - Bent FWHT / Hadamard transform differences
     - LR schedule / total-step horizon / cosine decay / warmup / EMA decay / slice-resume optimizer state / data-batch RNG stream!
2. **Anomaly 2 (`v2.6c_full` `G5 certified acc` regression `0.5568 -> 0.5137` + `27%` step deficit `5,219` vs `7,124`):**
   - Inspect exact compute cost breakdown of `B in ker(W^T)` rebuild & projection in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/`: how often is `B` rebuilt (`every step` vs every `K` steps?), how does `B` interact with OBD pruning & `G5` Lipschitz certification bound, and why did `Eq. 10 R_ret` jump `+47.4%` (`0.3835` vs `0.2602`) while `G5 certified acc` dropped from `0.5568` (30s) to `0.5137` (220s)?
   - Check whether **lazy/periodic `B` refresh (e.g., every `K = 8..32` steps + rank-1 update or deferred orthogonalization)** AND/OR **fixing Anomaly 1** gives a clean, mathematically principled `v2.6d` design that keeps `||W^T B||_F <= 1e-6`, keeps `R_ret` high, AND beats `v2.5_ref` at 220s!
3. **Anomaly 3 (Intermittent `v25.fd.ngram4` finite-difference self-test flake):**
   - Inspect `v25.fd.ngram4` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` and explain the exact root cause (random seed / floating-point step `eps` / near-kink activation / uninitialized state) and exact 1-line deterministic fix!

## Required Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`)
1. `REPORT_W30_SOP25_TIDEPOOL_V26C_REVERSAL.md`: exact file:line root causes for Anomalies 1, 2, and 3, exact `slices.csv`/manifest trajectory evidence, and concrete falsifiable `v2.6d` ablation matrix (1-2 minimal surgical levers with exact kill gates).
2. `RECEIPT_W30_SOP25_TIDEPOOL_V26C_REVERSAL.md` (`<=20L`: 1-line root cause each for Anomalies 1, 2, 3; exact `file:line` pointers; recommended `v2.6d` lever(s); `em=0 en=0`).
