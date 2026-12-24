# Task: Stage Pinned LPI-239 Stage-3 Training & Validation Corpus (Text/Code Bytes + 2D Visual Patches)

You are executing a bounded, reproducible data-staging task for `LPI-239` (our from-scratch pure C++20 bare-metal spherical relaminarizing diffusion architecture with swappable external codecs).

## Strict Hygiene & Boundary Rules
1. **NEVER** place dataset shards, `.bin`, `.parquet`, or weights inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`. ALL staged dataset files MUST go strictly under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/`.
2. Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` for `huggingface_hub` / `pyarrow` / `numpy` (NOT `/usr/bin/python3`). Do NOT set `HF_HUB_OFFLINE=1` while downloading the pinned shards.
3. **ZERO em dashes** anywhere in generated markdown/text files.
4. **ZERO bare `assert`s** in any Python script you write; raise explicit `ValueError`/`RuntimeError` exceptions with diagnostic messages.
5. Keep total downloads tiny (~15-20 MB): download ONLY the specific pinned Parquet shards needed, NEVER the whole 680 MB dataset.

## Step 1: Stage Pinned `DSFFGFG456/fable-5-coding-and-debugging-traces` Byte Slice
- Dataset repo: `DSFFGFG456/fable-5-coding-and-debugging-traces`
- Exact pinned revision SHA: `dd283de3f8b7ab5ecb2f4a26a22717f162d71557`
- Read lines 148-170 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI240_PORTALS_AND_FABLE_DATASET.md` first so your schema validation matches the verified Parquet schema.
- Download ONLY:
  - Train shards: `data/train-00000.parquet` through `data/train-00004.parquet` (stop once you have `>= 8,388,608` clean UTF-8 bytes, or use up to `train-00005.parquet` if needed; cap `train.bin` cleanly at ~8-10 MB on a complete record boundary).
  - Held-out val shard: `data/train-00250.parquet` (distinct tail shard for zero overlap; cap `val.bin` cleanly at ~1-1.5 MB on a complete record boundary).
- Serialize each validated record deterministically into clean UTF-8 bytes (preserving role headers, code/tool blocks, diffs, and newline boundaries; record exact serialization format in `MANIFEST.json`).
- Output under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/`:
  - `code_train.bin` (raw UTF-8 bytes, 8-10 MB) + `code_train_offsets.u32` (little-endian `uint32` record start/end byte offsets)
  - `code_val.bin` (raw UTF-8 bytes, 1-1.5 MB) + `code_val_offsets.u32`
  - `LICENSE_NOTICE.txt` (exact CC BY 4.0 attribution for `DSFFGFG456/fable-5-coding-and-debugging-traces` at commit `dd283de3f8b7ab5ecb2f4a26a22717f162d71557`, plus explicit provenance caveat that teacher-model origin is unattested in the dataset rows).

## Step 2: Generate Deterministic 2D Visual-Patch Dual-Modality Benchmark (`LPI-238` x `LPI-239`)
Generate a clean, non-trivial, reproducible 2D image-patch dataset (fixed PRNG seeds, zero external downloads) so Stage 3 can prove the EXACT same continuous spherical C++20 core denoises BOTH UTF-8 code/debug bytes AND 2D visual patches simply by swapping the external codec:
- Format: `8x8` single-channel continuous grayscale patches (`64` floats in `[-1, 1]`, or `16x16` if better; pick `8x8` = 64 floats per patch so a sequence of `N=16` patches forms a `32x32` structured 2D image tile!).
- Content: procedural structured 2D scenes (`32x32` tiles split into `4x4 = 16` patches of `8x8 = 64` floats each): oriented edges, multi-frequency sinusoidal gratings, geometric polygons/circles/checkerboards with random subpixel shifts, phase, scale, and smooth lighting gradients, plus paired easy (clean low-frequency) vs hard (multi-object occluded high-frequency) complexity tags (`uint8` tag per tile) so Stage 3 can ALSO benchmark adaptive relaminarization scan-cycle compute savings!
- Output under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/`:
  - `vis2d_train.f32` (`4096` tiles x `16` patches x `64` float32 LE = `16,777,216` bytes = 16 MB) + `vis2d_train_meta.u8` (`4096` complexity tags: `0=easy`, `1=hard`)
  - `vis2d_val.f32` (`512` held-out tiles with disjoint seed, `2,097,152` bytes = 2 MB) + `vis2d_val_meta.u8` (`512` complexity tags).

## Step 3: Verify & Write Receipts
1. Compute `SHA256SUMS` for every generated file in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/` and verify `sha256sum -c SHA256SUMS`.
2. Write `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/MANIFEST.json` with exact file sizes, byte/record/tile counts, endianness, byte-frequency entropy (bits/byte), train/val disjointness proof, and C++20 binary layout spec.
3. Verify zero files were placed in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` other than the compact report below (and if you save the staging script, put it in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage_lpi239_data.py` so `expedition/` stays pristine).
4. Write a concise summary report (`<= 45` lines, zero em dashes) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_DATA_STAGED.md`
   including exact file paths, byte counts, SHA-256 digests, unigram byte entropy, and exact binary struct layout for the Stage-3 C++20 loader.
