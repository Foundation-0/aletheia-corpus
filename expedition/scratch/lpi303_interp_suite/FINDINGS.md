# LPI-303A Findings — Live PyTorch Weight-Cloud Steering & Pacing Backend (`PROTOCOL_V2`)

**Status:** VERIFIED PASS (`WEIGHTS_DISK_UNMODIFIED=TRUE`, `STRAY_SERVER=FALSE`, `GPU_VRAM=2 MiB < 50 MiB`)
**Runtime Note:** Host RTX 3080 is in `GPU_NEEDS_RESET` (`nvidia-smi` `ERR!`, `2 MiB / 8192 MiB`, `torch.cuda.is_available()=False`). CUDA (`bfloat16`/`float16`, `expandable_segments:True`, `empty_cache()`) is implemented and probed cleanly; all real-model tests ran via automatic CPU `float32` fallback under `host_resource_guard.py --min-mem-gib 12` (`heavy_model_loader.lock`).

## Deliverable SHA-256 Registry (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi303_interp_suite/`)
| Artifact | SHA-256 | Notes |
|---|---|---|
| `geometry_extractor.py` | `a2e60591f0476f28600e544b5ba510840872436fbe460888d7e725146a21257d` | 6 models + streaming Base->Instruct `delta_mode` |
| `hook_engine.py` | `5bcaddbb0082c68b52835a9b7a15fa51ea92ce53b8701cc2fd223d956367c248` | `hook_program_v1` (5 ops, `patch_id` + `patch_vector`, training-ready) |
| `live_interp_server.py` | `705d197efa0637bb0af70dac3e77a644ff8ecd9095da7f1dcc888f77af81bd4c` | Pure stdlib HTTP/SSE/REST (`127.0.0.1:8766`) |
| `launch_suite.sh` | `b58209b2223cfb8a6f3fdb6f6c7f7d19a8b4fd416270cdc0f331076b045e3e4b` | `bash -n` PASS, headless, zero browser launch |
| `verify_backend_v2.py` | `f2cc2559c36eeb255865a513c758a679034aab5e30009fcc215098887f4bd51b` | 0 bare `assert`s; R4 3-mode + full live suite |
| `app/data/demo_geometry_smollm2.json` | `af2cd6503ca8554a803358f59e4b6850cf93bb1b66962aced907b3f9e347c1aa` | 2,576 real nodes (`var3=0.045471`, 501 KiB) |
| `app/data/demo_capture_smollm2.json` | `64eb083a363295efb01ec9179754c2459ef53ceb688b4635e5e8dfc77a0e43a9` | Real steered capture (`mean_kl=0.252409`, 20 KiB) |

## Verification Results (Real Local Checkpoints + Live HTTP/SSE)
- **Geometry (all 6 models extracted & cached in `cache/`):** `smollm2-360m` `2576` nodes (`480H/2048M/48R`, `var3=0.04547`, `1.75s`); `qwen2.5-0.5b` `1920` (`var3=0.03154`, `1.69s`); `qwen3-0.6b-diffusion` `2288` (`var3=0.03135`, `2.87s`); `me5-small` `960` (`var3=0.06407`, `0.48s`); `qwen2.5-1.5b-base` `2176` (`var3=0.04204`, `6.86s`); `qwen2.5-1.5b-instruct` `2208` (`+32` streaming `delta_mode`, `var3=0.04154`, `17.17s`).
- **Zero-Hook Exact Parity (`smollm2-360m`):** empty & disabled `hook_program_v1` -> `max_abs_diff=0.0`, `kl=0.0`.
- **Causal Hook Suite (`smollm2-360m`, target `L16`, all `pre_layer_ripple=0.0`, `repeat_diff=0.0`):**
  - `scale=0.0` KO: `KL=0.004664`, `max_ripple=59.16` | `scale=2.5` amp: `KL=0.004008`, `max_ripple=22.84`
  - `clamp=+3.0` poke: `KL=1.027193`, `max_ripple=527.07` (flipped top-1 `" Rome" -> " the"`)
  - `add_vec=+4.0`: `KL=0.000142`, `max_ripple=10.20` | `isolate` solo: `KL=0.045307`, `max_ripple=110.75`
  - `patch` (`A->B` via `patch_id`): `KL=0.000073`, `max_ripple=15.34`
- **Live HTTP/SSE, Hot Hooks & Pacing (`smollm2-360m`, load `0.70s`, ephemeral port `45993`):**
  - `tok_per_sec=2.0` (`target=0.500s`): intervals `[0.5063, 0.5367, 0.5131, 0.5240, 0.5262]`, **mean `0.5213s`** (`+4.3%`, inside `[0.45, 0.65]`).
  - Mid-gen hot-hook injection after tok 1: pre-hook KLs `[0.0, 0.0]` -> post-hook KLs `[0.1403, 0.0498, 0.1507, 0.2321]`; `192/192` `layer_frame` + `6/6` `token_emitted` + `run_done` SSE received; `pace_wake=0.19 ms`, `stop_latency=1.72 ms`.
  - Capture bridge (`save` + `deep_probes` -> `list` -> `get` -> `replay`) PASS; baseline `" Tokyo.\n\nThe capital of the"` -> steered `" Tokyo.\n\nThe capital of France"` (`mean_kl=0.252409`, `max_ripple_layer=31`).
- **Disk Weight Integrity (`WEIGHTS_DISK_UNMODIFIED=TRUE`):** pre/post full SHA-256 + mtime identical (`smollm2-360m` `7aaff666...e540f`, `qwen2.5-0.5b` `88c14255...d342`).
- **R4 3-Mode Hygiene (`verify_backend_v2.py --offline-unit`):** `-I -B` PASS (`0.092s`), `-I -O -B` PASS (`0.079s`), `-I -B -W error` PASS (`0.079s`); `0` bare `assert`s across all 4 Python files; UI files (`app/index.html`, `app/js/*`) untouched.
