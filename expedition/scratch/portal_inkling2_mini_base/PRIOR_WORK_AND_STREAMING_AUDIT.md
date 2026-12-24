# PRIOR WORK & STREAMING AUDIT — Inkling-2-Mini Base vs Post-Trained (2026-12-18, strict H4, zero Claude)

## 1. Prior work located (all ours)
- **Repos/PRs:** `Moissanite-Labs/siliquant` PR **#169 MERGED** (EXP-LPI60B: looped-MoE USWS + control-plane REM + Schmitt-PAC on post-trained `thinkingmachines/Inkling-2-Mini`) and PR **#177 MERGED** (EXP-LPI61A: SilInkling-3.0 ancestry-first, fail-closed NO-GO). HF `ahrazzle`: SilInkling-1.0/2.0/2-Mini-FormA, Silqing, Silqing-2.0; local kernel repo `[REDACTED_SECRET:unix_home_path]/Projects/silqing` (AVX-512/SM86).
- **Key files:** `scratch/FINDINGS_LPI60B_INKLING2_MINI_DEC13.md`, `scratch/FINDINGS_LPI61A_SILINKLING_3_DEC13.md`, `scratch/portal_inkling2_mini_base/REPORT.md` (P711/LPI-142 excavation), `scratch/silinkling3_work/`, `scratch/lpi60b_inkling2_receipts/`, `scratch/WAVE34_INKLING_FLAGSHIP_REPORT.md`, `scratch/w34_ours_SiliInkling-2-Mini-FormA_README.md`.
- **Prior discoveries on post-trained final form:** 26.4B params, 24 stored layers, middle 12 (**layers 6–17 looped 3× = 48 logical steps**); **rank-64 inter-pass loop gates** (`layers.N.controllers.{attn,k,v,mlp}.{down,forget,gain}_weight`, 144 BF16 tensors ~56 MiB) + **attention residuals** (`attn_res.*`, `middle_cycle_cross_pass_*`); 128 routed experts top-8; **native NVFP4 experts (layers 0–19) vs MXFP8 last 4 layers (20–23)**; 192 BF16/FP32 control-plane weights (644M params); router USWS co-activation 7/2032, Fiedler 0.6774→0.6255; **FormA recipe**: A16 Block-H4 [16,11,4] Extended-Hamming lattice, 3.0bpw L0–19 / 4.5bpw L20–23, 168 BF16 loop tensors kept unquantized, 10.02 GiB wire / 6.1 GiB VRAM, KILL_FALSIFIED (1/4 gates).
- **Anomalies/walls:** Gate-2 REM honest NO_GO (safe-eps suppression capped, router perturbation flips DreamRed negative); SilInkling-3.0 NO-GO (−5pp 2048-token reasoning); **base checkpoint is itself teacher-distilled (healing) → base-vs-post diff slightly confounded**.

## 2. Local cache & disk
- **Post-trained `Inkling-2-Mini` 18.18 GiB safetensors blob IS already cached** (`~/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini`, 19G). Base NOT cached. SilInkling/Silqing caches are metadata-only (no weights).
- Disk: **515 GiB free** on /home (952G volume, 46% used).

## 3. Exact header diff (HTTP Range `bytes=0-148415` only, ~290 KB total downloaded)
- Both files: **1,244 tensors, identical names, shapes, dtypes, AND identical `data_offsets`/key order — byte-aligned twins**, 18.1849 GiB data each. dtypes: 994 BF16, 154 F32, 48 F8_E4M3, 48 U8.
- **Experts = 14.59 GiB** (NVFP4 L0–19 U8-packed weights + MXFP8 L20–23 F8_E4M3 weights + scales). **Non-expert core = 3.59 GiB** = embed+unembed 1.73 GiB + vision tower 0.59 GiB + LLM text core (attention Q/K/V/O, rank-64 loop controllers, routers, RMSNorms, attn_res) ~1.27 GiB.

## 4. $0 Local Streaming Feasibility Verdict
- **Full non-expert diff via HTTP range requests: FEASIBLE but NOT <200 MB** — minimum 3.59 GiB from Base (post-trained already local), streamed tensor-by-tensor in RAM, no disk writes; ~1–2 min at HF CDN speeds. LLM-core-only diff (excl. vision+embed) = 1.27 GiB.
- **Best path: download the Base 18.18 GiB shard once** (fits 515 GiB free disk), then **100% local mmap diff of all 1,244 byte-aligned tensors, CPU-only, $0 marginal cost**, fits 31 GiB RAM (mmap, one tensor at a time; no VRAM needed).
- Byte-identical offsets mean aligned chunk-wise streaming compare of both files needs no index lookups.
