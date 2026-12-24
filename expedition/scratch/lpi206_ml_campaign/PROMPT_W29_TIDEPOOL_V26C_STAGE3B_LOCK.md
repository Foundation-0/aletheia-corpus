# W29: Locked 220s/arm Contention-Free Stage-3B Execution for Tidepool v2.6c (`LPI-239`)

## Strict Constraints & Hygiene
- **Zero em/en dashes (`U+2014` / `U+2013`)** in all markdown reports, receipts, and scripts.
- **Zero bare `assert`s** in any Python verification/driver scripts (`if not cond: raise AssertionError(...)`).
- **Zero weight-like files inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`** (`WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` only; do NOT fail on unrelated historical scratch files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`!). Store ALL new W29 checkpoints, `slices.csv`, and JSONs under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26c_lock/` (the `tidepool` binary itself requires output outside `expedition/`).
- **Do NOT modify frozen reference binaries or `v2.6c` source/binary!** Verify before and after:
  - Frozen `v2.5_ref` SHA-256 = `4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb`
  - `v2.6c` binary (`[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool`) SHA-256 = `01acba059cf8832b3746225d1b7cd24925854cd4ed1b26ff10ed80570c36e456`
- **Pure CPU only (`CUDA_VISIBLE_DEVICES=""`)!** Do NOT touch GPU/CUDA.

## Exact Mission
1. **Inspect W28 driver & binary flags:** Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W28_LPI239_TIDEPOOL_V26C_PILOT_FIX.md` and inspect how W28 invoked the interleaved equal-time pilot (`v2.5_ref`, `v2.6c_full`, `v2.6c_no_orth`, `ar_ref`), evaluation (`G1..G6`, `Eq. 10 R_ret`), `G5` certified accuracy/flips, and `||W^T B||_F` orthogonality check.
2. **Execute Locked 220s/arm Contention-Free Stage-3B Benchmark:**
   - Wrap the full benchmark + evaluation under:
     `time env CUDA_VISIBLE_DEVICES="" python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --timeout-seconds 1350 -- <driver_cmd>`
   - Use **EXACTLY the immutable-binary W28 two-phase equal-wall-clock protocol** (do NOT alter either immutable binary, and do NOT pause to ask for confirmation; execute immediately!):
     - **Phase B1 (`interleaved_pilot` on immutable `v2.6c` binary):** Interleave the 3 `V26_LABELS` arms (`v26` = `v2.6c_full`, `ar` = `ar_ref`, `no_orth` = `v2.6c_no_orth`) using **`--slices 11 --slice-seconds 20.0`** (`220.0s` wall-clock budget per arm, `660s` total wall clock). Report BOTH elapsed wall-clock seconds AND actual `charged_ns` compute seconds per arm (and any compute-time delta/imbalance honestly!).
     - **Phase B2 (`profile_run` on immutable frozen `v2.5_ref` binary):** Run frozen `v2.5_ref` for **`220.0s` wall clock** (exact same W28 `phase_b_v25` invocation, scaled from `30s` to `220s`), reporting both wall clock and compute time honestly.
     - Store ALL checkpoints, `slices.csv`, and JSON artifacts under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26c_lock/` (`WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`; zero new checkpoints in `expedition/`).
   - Run full evaluation (`G1` sites/s & steps, `G2` mixture + deterministic BPB, `G3` invalid/128 + accuracy, `G4` W4 BPB, `G5` certified accuracy & flip count, `G6` random & central MSE, `Eq. 10 R_ret`, and `||W^T B||_F` on both `v2.6c_full` and `v2.6c_no_orth` checkpoints).
   - Verify `self-test-v2` passes (`279/279`), `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`, and both frozen and `v2.6c` binary SHA-256s match before and after.
3. **Apply `SOP-27` Why-Peel + Honest `Law-4` Verdict:**
   - Compare `v2.6c_full`, `v2.6c_no_orth`, `v2.5_ref`, and `ar_ref` strictly on the locked 220s/arm equal-time budget.
   - Peel any surprises (e.g., orthogonalization throughput vs retention vs BPB tradeoff, G5 certification margin, scaling from 30s pilot to 220s lock) via `SOP-27` to concrete architectural/mathematical mechanisms.
   - Emit an honest verdict (`STAGE3B_LOCKED_PROMOTE_TO_PAPER3_V2` or `STAGE3B_LOCKED_MIXED_NEEDS_FOLLOWUP`, stating exact wins and exact tradeoffs!).

## Required Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`)
1. `REPORT_W29_LPI239_TIDEPOOL_V26C_STAGE3B_LOCK.md` (full tables, phase timings, SHA-256s, verdict)
2. `SOP27_WHY_PEEL_W29_TIDEPOOL_V26C_STAGE3B.md` (deep `SOP-27` peel of 30s -> 220s scaling & `v2.6c_full` vs `v2.6c_no_orth` vs `v2.5_ref` vs `ar_ref`)
3. `RECEIPT_W29_LPI239_TIDEPOOL_V26C_STAGE3B_LOCK.md` (<=25 lines: verdict, binary SHAs, all G1..G6 / Eq.10 / `||W^T B||_F` numbers, `WEIGHTS=0`, `em=0 en=0`).
