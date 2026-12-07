# Brief: `eka1-mla-adapter` — Isolated `A3-MLA + LatentMoE` Adapter for `soketlabs/EKA-1` (`Apache-2.0`, 26.3B)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`).

## Context & Hard Isolation Rules
- Portal `P471` (`soketlabs/EKA-1`, `Apache-2.0`, `26.30B` total / `3.59B` active, `gcd=64`) fits **100% ON GPU AT 64K CONTEXT INSIDE 8 GiB RTX 3080 (`7.112 GiB` NVFP4 / `7.280 GiB` BF16) for `$3.85` HF Jobs**, blocked ONLY by `~105 LOC` (`A3-MLA` + `LatentMoE` adapter support).
- **DO NOT MODIFY** `$HOME/Projects/sili-vertical` or `$HOME/Projects/expedition/scratch/track2b_v2/`! Another live worker (`run-track2b-live`) is actively running HF Jobs from them.
- **DO NOT DOWNLOAD** full `soketlabs/EKA-1` weights locally (`MemAvailable ~6.2 GiB`, `8 GiB` VRAM; zero local GPU loads, `$0` CPU-only!). Only fetch tiny JSON metadata (`config.json`, `model.safetensors.index.json`, `tokenizer_config.json` — or read already-cached portal notes in `scratch/PORTAL_DEC05_W3B_REPORT.md` & `cartography/operator_cards.json`).
- Build ALL code, tests, and dry-run manifests in a completely isolated directory: `$HOME/Projects/expedition/scratch/eka1_adapter/`.

## Objectives
1. **Exact Upstream Schema Inspection (`$0`, Metadata-Only):**
   - Read the `P471` section of `$HOME/Projects/expedition/scratch/PORTAL_DEC05_W3B_REPORT.md` and inspect `soketlabs/EKA-1` `config.json` + `model.safetensors.index.json` (and any `modeling_*.py` if `trust_remote_code` exists on HF Hub, respecting `Apache-2.0` attribution — NEVER copy code blindly, write clean original adapter logic matching exact tensor names/shapes/dtypes).
   - Read (READ-ONLY, `<=120L` slices) how Track 2B `.slqw v5` adapters work in `$HOME/Projects/sili-vertical` (`feat/track2b-v5-adapters`, specifically the adapter registry, tensor classifier, codec planner, `CrossShardScaleResolver`, and Stage-2 SQNR verifier) so our new adapter drops straight in with zero interface mismatch once Track 2B finishes.
2. **Exact `A3-MLA + LatentMoE` Adapter (`scratch/eka1_adapter/`):**
   - Implement clean, fail-closed `Eka1MLALatentMoEAdapter` (and exact VRAM/KV/disk `fractions.Fraction` exact-arithmetic estimator verifying 64K context fits inside `<= 8 GiB` VRAM with zero hidden rounding).
   - Explicitly handle:
     - MLA projections (`q_a_proj`, `q_a_layernorm`, `q_b_proj`, `kv_a_proj_with_mqa`, `kv_a_layernorm`, `kv_b_proj`, `o_proj` — exact tensor names from `model.safetensors.index.json`!), ensuring absorbed/compressed KV cache math matches upstream architecture exactly (`0` guessed dims!).
     - `LatentMoE` projections (latent down/up projections, router gates, shared + routed experts — exact tensor names/shapes from `model.safetensors.index.json`!), preserving `gcd=64` block alignment and router/norm `FP32` / high-precision protection (`MXFP8_G32`/`E8`/`D4*` tiering consistent with Track 2B v5).
     - Bidirectional `CrossShardScaleResolver` compatibility if any quantized tensor / scale spans shards.
     - Exact `.slqw v5` pack -> dequant -> forward/SQNR synthetic roundtrip test on a scaled-down mock `EKA-1` safetensors checkpoint (100% CPU, `<100 MB` RAM, zero GPU, zero downloads!).
3. **Verification Gates (`Laws 3 & 4`, `$0`):**
   - Run `test_eka1_adapter.py` **`3x -I -B`** (bit-exact SHA-256 across all 3 runs, plus `-I -O -B` and `-I -B -W error` parity, `0` bare `assert`s, domain-valid R5 negative controls catching misaligned MLA dim, missing LatentMoE latent proj, router under-quantization, and VRAM > 8 GiB overflow).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/eka1_adapter --safety-scan`.
   - Generate exact `$3.85` (or exact calculated `Fraction`) HF Jobs dry-run manifest (`DRY_RUN_EKA1_MANIFEST.json`, `0` live jobs submitted!) + concise drop-in integration patch checklist in `$HOME/Projects/expedition/scratch/eka1_adapter/EKA1_ADAPTER_RECEIPT.md`.
4. **Final Turn (`SOP-17`):**
   - Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` with receipt path, SHA-256, exact tensor coverage (`covered/total` against `model.safetensors.index.json`), exact 64K VRAM `Fraction`, exact HF Jobs USD estimate, and `3x -I` + `audit-check` verdicts, followed by `swarm_wait` in the same final turn.
