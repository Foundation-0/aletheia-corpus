# LPI-353 Ground-Truth Models Audit Receipt (2026-12-25T23:05Z)

CPU-only, `$0` GPU, `$0` paid API, `0` HF upload, `0` push, `H4` 0-Claude. HF Hub API read-only + local caches.
Prereg SHA-256 `953333e2f0c32abdf971a6c05e55643aa9525eb41ea65a07e080bd665502a6ba` (`AUDIT_LOG.md`).

**Confirmed open weights (5/5 targets; ZERO API-only):**
- `Dory-2.0`: `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-{BF16 7.685,NVFP4 3.278,GGUF 7.680} GiB`, `4.116B`, `OpenMDW-1.1`; BF16 cached; `beta=sigmoid(b)` GDP, `relu2`, `last_loop` KV shift. **FIT via NVFP4 / our W4A16 2.874 GiB.**
- `Glimmer 1.5`: `meta-models/Muse-Glimmer-1.5-30B` `apache-2.0`, `~29.6B`, BF16 `55.490` / NVFP4 `16.233` / INT4 `14.947 GiB`. **NO `HOLD_PRIVATE_TOS` on weights** (only legacy Meta API §10.1 theorem outputs stay `0600`). Not 8 GiB-native.
- `Qwen4`: `Qwen/Qwen4-35B-A3B` `105.869 GiB` / `-FP8` `56.067 GiB`, `35B-A3B`, `apache-2.0`. No official smaller Qwen4. Not 8 GiB-native.
- `Inkling-2-Mini`: `thinkingmachines/Inkling-2-Mini` `apache-2.0`, `18.805 GiB` NVFP4/MXFP8, `5.4B` effective active looped params. **OPEN WEIGHTS, NOT API-only**; fully cached. S-01 slice needed for 8 GiB.
- `Mistral-5-Nano`: `mistralai/NemoChonk-Nano-95B-A7B-Preview`, `95.2B-A7B` MXFP4 `58.980 GiB`, Mistral 5 Ecosystem license (commercial trigger); needs H100/H200. **EXCLUDED from RTX 3080.**

**Bonus 8 GiB fits:** `google/gemma-4-12B-it-qat-q4_0-gguf` `6.660 GiB`, `gemma-4-E4B-it-qat-q4_0-gguf` `5.724 GiB`, `nvidia/NVIDIA-Nemotron-3.5-Decision-8B-NVFP4` `6.619 GiB`.

**Disk / VRAM:** `/home` `211 GiB` free; ranked downloads `80.952 GiB`; RTX 3080 budget `<= 7.5 GiB`; Stage-1 guard `scripts/host_resource_guard.py --min-mem-gib 12 --require-gpu-idle`.

**Ranked build order:** #1 `Dory2.0-4B-NVFP4` (`3.278 GiB`, fit, `SQ4-E8Y+FWHT+A3` + `CrystalSpec v7`) → #2 `Gemma-4-12B-it-Q4_0-GGUF` (`6.660 GiB`, fit) → #3 `Inkling-2-Mini` (cached, `S-01` `5.4B` active slice) → #4 `Qwen4-35B-A3B-FP8` (`56.067 GiB`, `S-01` `3B` expert slice) → #5 `Glimmer-1.5-30B-INT4` (`<=2.1 bpw` research kill gate).

**Gates:** `A3` `0` prefix leakage, WT2/C4 `<=1.10x`, tok/s + NVML J/tok, `host_resource_guard` parity; paid Modal `$32.6443`/Nebius `$87`/HF `$7.19` and `ahrazzle/...` uploads require PI approval (`SOP-13`).

**`epistemic_health_check.py`:** `overall HEALTHY`, `K-09 PASS` `queue_open_rows=25` (`<=25` confirmed after 1-for-1 archival of 4 closed/superseded rows to `EXPERIMENTATION_QUEUE_ARCHIVE_DEC25.md`); `K-12 PASS`, `K-15 PASS`; 1 advisory `K-11 WARN` (P801–P807).
