# Task: Restage LPI-239 Stage-3 Corpus to Exact Locked `D3 A` Contract (`r3/`)

You are executing the exact locked `D3 A` external restage contract for **`LPI-239` (`Tidepool`)** so Stage-3 pure C++20 training and benchmarking has zero trajectory-prefix leakage and meets every data gate.

## Required Primary Specification (READ EXACTLY!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md` — **Section 3 (`D3 A | External restage interface`)** AND Section 4 (continuous visual files).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R1_ASTRA_ARCHITECTURE.md` — **Section 8.1 (`Data staging, outside the training binary`)** steps 1..3 (exact integrity, review, complete consistent groups, sanitation, exact serialization).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_R2_MISTRAL_CRITIQUE_AND_LOCK.md` — **Attack 4 repair `R4`** (`32 B` substring exclusion, trajectory longest-turn dedup, window sampling).

## Strict Hygiene & Boundary Rules
1. **ZERO dataset/binary/parquet files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.** ALL code and staged outputs go strictly under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/` (output subdirectory `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/`).
2. Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (NOT `/usr/bin/python3`). Do NOT set `HF_HUB_OFFLINE=1` while downloading needed shards.
3. **ZERO bare `assert`s** in `stage_lpi239_r3.py`; raise explicit `ValueError`/`RuntimeError` on any violation.
4. **ZERO em dashes** in any generated report or text file.
5. **Smart shard bandwidth:** Pull shards sequentially/in small batches from `DSFFGFG456/fable-5-coding-and-debugging-traces` at pinned revision `dd283de3f8b7ab5ecb2f4a26a22717f162d71557` into `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/data/` ONLY as far as needed OR across `00000:00254` efficiently (note: all 255 parquet files total ~679 MB, whereas pulling shards cleanly in order or a deterministic prefix/stride until BOTH `train >= 4,000,000 B & >= 150 trajectories & >= 4,096 surviving windows` AND `val >= 500,000 B & >= 20 trajectories & >= 512 surviving windows` — wait: check `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md` Section 3 carefully! If Section 3 requires scanning `--shards 00000:00254`, check how big the actual Parquet files are on Hub! Earlier shards `00000-00003` + `00250` totaled only `776 KB`, wait — 5 shards = 776 KB means 255 shards might only be ~40-60 MB total or check exact byte size via `HfApi`! If all 255 shards are <= 150 MB total and fast with `--workers 16`, pull the full `00000:00254` range cleanly as specified; if larger, pull cleanly with deterministic early-stop ONLY if allowed by Section 3, otherwise honor Section 3 literally!).

## Mandatory Deliverables
1. Implement `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage_lpi239_r3.py` implementing the exact CLI flags and rules in Section 3 of `SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md` (preserving existing verified `vis2d_train.f32`, `vis2d_train_meta.u8`, `vis2d_val.f32`, `vis2d_val_meta.u8` via `--visual-root .`).
2. Run `stage_lpi239_r3.py` to generate `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/` including `MANIFEST.json`, `SHA256SUMS`, `code_train.bin`, `code_train.index.jsonl`, `code_val.bin`, `code_val.index.jsonl`, frozen `4,096` train and `512` val window offset arrays, and verified references/hashes to the visual files!
3. Independently verify:
   - `sha256sum -c SHA256SUMS` PASS inside `r3/`
   - `train`: `>= 4,000,000 B`, `>= 150` distinct trajectories, `4,096` frozen 64-byte windows
   - `val`: `>= 500,000 B`, `>= 20` distinct trajectories, `512` frozen 64-byte windows
   - **`shared32 == 0`** (exact verification that ZERO 32-byte substrings appear in both `code_train` windows/payloads and `code_val` windows/payloads per Section 3!)
   - Exact zero trajectory-ID overlap between train and val
   - `WEIGHTS=0` / zero `.bin`/`.parquet` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
4. Write a concise `<= 35`-line receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_R3_DATA_STAGED.md`
   with exact paths, `MANIFEST.json` SHA-256, `(bytes, trajectories, survivors, selected)` tuples for train and val, `shared32`, and binary layout confirmation for the C++20 `tidepool` loader.
