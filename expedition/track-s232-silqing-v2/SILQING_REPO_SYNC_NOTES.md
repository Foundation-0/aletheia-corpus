# Silqing Phase 1a Sync & `Moissanite-Labs/silqing` Reconciliation Notes

## 1. Phase 1a Local vs. Live HF Sync (`ahrazzle/Silqing` @ `8102497a`)

- **Live Hugging Face HEAD (`ahrazzle/Silqing`):** `8102497a5f40966d0a48f156c46a94d22274e8ba` (`private: false`, `has_config: true`, `trackDownloads: true`, `11` siblings including root `config.json` and `.gitattributes`).
- **Local Staging Sync (`$HOME/hf-releases/staging-silqing-1.0/`):**
  - Synced exact upstream root `config.json` (`2,722` B, SHA-256 `a7a349601f0984c4abf999c480ef775d8567d21f5f84b4e8a3e035b44f288dc2`, bit-identical to `thinkingmachines/Inkling-2-Mini` snapshot `c9d028302cd0f035fdf8e7e91f089a4ce94d2195`) into `$HOME/hf-releases/staging-silqing-1.0/config.json`.
  - All `8` pre-existing `SHA256SUMS` entries (`LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `README.md`, `inkling2_formb.slqi`, `silqing_verification_receipt.json`, `special_tokens_map.json`, `tokenizer.json`, `tokenizer_config.json`) pass `sha256sum -c SHA256SUMS` unchanged.
  - **Remaining Atomic Phase 1a Action (Pre-Upload, Held Pending Audit/Coordinator Sign-Off):** Before pushing any Phase 1a sync commit to `ahrazzle/Silqing`, add `"config.json": "a7a349601f0984c4abf999c480ef775d8567d21f5f84b4e8a3e035b44f288dc2"` to `$HOME/hf-releases/staging-silqing-1.0/silqing_verification_receipt.json["file_sha256"]`, regenerate `$HOME/hf-releases/staging-silqing-1.0/SHA256SUMS` to cover all `9` top-level non-sum files (100% coverage incl. `config.json`), confirm `publish_hf_artifact.sh --dry-run` PASS, and update `VALUE_CAPTURE_LEDGER.json` from `2303a7aafa7bb58b50a942e72874027daa20908e` to the resulting commit SHA.

## 2. Exact Reconciliation Diff for `Moissanite-Labs/silqing` (`main`, `PR #2`, `#3`, `#4`)

- **Current GitHub State (Verified Read-Only):**
  - `main`: `9fa33b768bf6f6442a31894944e70068de819340` (V1 pre-audit head).
  - Open `PR #2` (`silqing-v2` -> `main`): `e2afdae57a6d8432621d02220535d7ccd6ccdcc0` (`mergeable: MERGEABLE`, `reviewDecision: CHANGES_REQUESTED`).
  - Open Issue `#3`: Follow-ups from proof review of `#2` (`e2afdae5`).
  - Open Issue `#4`: HF upload checklist — include root `config.json` so Hub download tracking (`trackDownloads: true`) is active from day one.
  - Security setting: `code-scanning/default-setup` currently `not-configured`.

### 2.1 Phase 1a Diff Required to Unblock & Merge `PR #2` (Closes `#3` & `#4`)

1. **`README.md` (`L39-L51`, `L72` — `CLAIMS-RULING F(c)` & Issue `#3` Item 1):**
   - Remove uncontrolled RTX 3080 Laptop `V2 Energy / Efficiency` (`1.653 J/tok`, `1.251 J/tok`, `0.847 J/tok`, `0.514 J/tok`, `tok/J`, `Wh`) and `V2 Thermal / Power` (`76.65 W`, `76.18 W`, `72.49 W`, `73.98 W`) columns from the public GitHub `README.md` table (`L41-L46`) and inline prose (`L72`).
   - Keep explicit uncontrolled-laptop provenance labels on throughput rows (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`) and point readers to machine-readable `docs/V2_BENCHMARK_RECEIPT.json` for provisional `100 Hz` NVML telemetry plus the verbatim disclaimer (`L50-L51`).
2. **`README.md` (`L114` — Issue `#3` Item 3):**
   - Update the `HoloEmit` row in the infrastructure stack table to explicitly reference cross-repo compiler provenance (`Moissanite-Labs/holoemit`, linked to its verified receipt SHA) and clarify that `Moissanite-Labs/silqing` V2 at `e2afdae5` is verified by `verify_silqing.py` + `sm_86` SASS/C11 tests, not itself Lean-certified at this commit.
3. **`verify_silqing.py` (`L59-L113` & R5 negative controls — Issue `#3` Item 2):**
   - Bind EVERY published benchmark, parity, VRAM, cache, and prefetch number in `README.md` (`46.38`, `60.93`, `85.60`, `144.13`, `9.06e-6`, `2.35e-4`, `3.81e-5`, `1.06e-3`, `96.22%`, `95.07%`, `89.67%`, `0.3165`, `6.179 GiB`) directly to `docs/V2_BENCHMARK_RECEIPT.json` inside `_validate_receipt_and_readme()`, and add negative-control mutation tests confirming that tampering either the receipt or `README.md` throughput/parity/cache strings fails `--check` with named error codes.
4. **PR `#2` Body & Issue `#4` Checklist:**
   - Refresh the PR `#2` description body to match `docs/V2_BENCHMARK_RECEIPT.json` verbatim (`46.38`/`60.93`/`85.60`/`144.13 tok/s`, `96.22%` filtered cut, `95.07%` hit, `2.35e-4` `B=16` err) with zero uncontrolled laptop power/energy claims.
   - Add a `docs/HF_UPLOAD_CHECKLIST.md` (or release-hygiene subsection) encoding the `silqing#4` day-one root `config.json`, full-repo `hf download <repo> --local-dir ...`, 100% `SHA256SUMS` coverage, and live `trackDownloads: true` check.
   - Enable `code-scanning/default-setup` on `Moissanite-Labs/silqing`, merge `PR #2`, and close Issues `#3` and `#4`.

### 2.2 Phase 1b Follow-Up PR (`feat/silqing-v2-0-had163-kv` -> `ahrazzle/Silqing-2.0`)

- After `PR #2` merges and the blinded 2-CLI R2 audit of `Silqing-2.0` (`$HOME/Projects/expedition/track-s232-silqing-v2/` + `$HOME/hf-releases/staging-silqing-2.0/`) clears `0H/0M`:
  1. Port the upgraded C++20/CUDA `sm_86`/C11 `AVX-512` sources (`silqing_arena.hpp`, `silqing_slqi.hpp`, `silqing_avx512.c`, `silqing_kernels_sm86.cu`, `silqing_runtime_sm86.cuh`, `silqing_engine.hpp`, `silqing_bench_sm86.cu`, `Makefile`) delivering:
     - Full-128D `H_8 x Had.16.3` quantized KV ring (`3bK/3bV` `3.0625 bpw` default + `3bK/2bV` `2.5625 bpw` compact, `T=32,768` live fit inside `6.122 GiB` VRAM, `100%` `40/40` Passkey Needle at `L=1024/2048`, `WT2` `+0.0124`/`+0.0434` nats vs FP32, `pos=32767` exercised & `pos=32768` rejected).
     - `B=2 (pos=0..259)` FP32-precision split-KV & 3-term BF16 `W_o` parity cure (`1.055e-3 -> 3.529e-5`, `29.9x` error cut, `cos_min = 1.0000000`).
     - `S216` C11 `AVX-512`/`AVX2` hardening (`16x16` AVX2 transpose, fail-closed `u <= 128` `VPMADDUBSW` guard `rc = -2` on `u = 129`, `64/64` `GF(2^61-1)` Freivalds, ASan/UBSan clean).
     - Zero-spill `sm_86` SASS across `40` main / `141` bench / `141` shared kernels (`max_regs = 48`, `0 B` stack/spill, `0` `LDL`/`STL`).
  2. Add clean public `docs/V2_0_BENCHMARK_RECEIPT.json`, bound `verify_silqing.py --check`, pure-CPU `tests/test_silqing_cpu.py`, and updated `README.md` (zero internal IDs, zero public GitHub energy columns per `CLAIMS-RULING F(c)`, honest disclosure of `GSM8K` `+0.0258` delta, `B=1 K=3` `36.47 tok/s` / `cold_stall = 0.3439`, and `B=16 K=3` `134.07 tok/s` `+11.0%` over same-run FP32 KV `120.74 tok/s`).
  3. Update Breakthrough Tracker `#1` once `ahrazzle/Silqing-2.0` is live (`trackDownloads: true`) and registered in `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`.
