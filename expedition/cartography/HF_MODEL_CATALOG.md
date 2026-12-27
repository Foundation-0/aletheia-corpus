# Hugging Face Model Lineage Catalog (`ahrazzle/*` — `LPI-61` Ancestry-First Registry)

> **Live Snapshot (`huggingface_hub` API + Cycle-58 `V3.2` sync, `2026-12-14T08:25Z`):** `59` repositories (`58` public, `1` private), `20,302` baseline recent Hub downloads (`20,297` public + `5` private; `+6` live Dec-13/14 flagships in `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`: `SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit`, `SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit`, `SiliNanbeige-4.3-3B-v2`, `SiliGoedel-V3.1`, `caelis-v2`, **`SiliGoedel-V3.2`**).
> **Compounding Law (`LPI-61`):** Never start a flagship experiment or HF publish from stock weights in isolation. Look up the highest-downloaded / latest `ahrazzle/*` ancestor below first, stack post-quant/control-plane/runtime operators (`REM`, `Schmitt-PAC`, `Schmitt-MultiBand`, `OrthTriad LoRA`, `Caelis` Faddeev–LeVerrier) directly onto the `Sili*` checkpoint where algebraically valid, or run the cumulative pre-quant stack head-to-head against the prior `ahrazzle/Sili*` checkpoint when changing the quant basis.

---

## Summary by Lineage

| Lineage Group | Count | Total Dls | Top / Latest Anchor | Recommended Compounded Target (`v(n) -> v(n+1)`) |
| :--- | :---: | :---: | :--- | :--- |
| **SiliGoedel** | `3` | `1,307` | [`SiliGoedel-V3.2`](https://huggingface.co/ahrazzle/SiliGoedel-V3.2) (`06726556`, LIVE) / [`SiliGoedel-V3`](https://huggingface.co/ahrazzle/SiliGoedel-V3) (`1,307` dls) | **SHIPPED Flagship #7 (`siliquant#180`, `VIBE-E35`):** `SiliGoedel-V3.2` (masked-assistant `K=1` LoRA KL+CE + `PC-WSC+DRQ` + Schmitt: **`Pass@1 8->19/80` `p=0.00739`**, **`Pass@4 20->37/80` `p=7.63e-5`**, **`73/320` Lean**, loops `-73.3%` vs `V3.1`, `0/73` FP) |
| **SilInkling** | `3` | `1,830` | [`SilInkling-2-Mini-FormA`](https://huggingface.co/ahrazzle/SilInkling-2-Mini-FormA) (`1,166` dls) | **`EXP-LPI61A` Honest `NO-GO` (`siliquant#177`, fail-closed):** `v2_baseline 20/20` beat `v2_schmitt_pac 18/20` & `v2_loop_rem 19/20` (shadow `Schmitt-PAC` `1/1` prec/rec -> opt-in only); `FormA` remains anchor |
| **SiliQwen** | `7` | `2,046` | [`SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit`](https://huggingface.co/ahrazzle/SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit) (`6b07447a`, LIVE) / [`B2-Pro`](https://huggingface.co/ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro) (`934` dls) | **SHIPPED Flagship #2 (`siliquant#173`):** `SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit` (`23.532 GiB`, `PPL 9.7502 < BF16`, `KLD 0.068006`, `12/12` OCR, `6.86 tok/s`, `345 KB` Vision Guard); next: `SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw` -> `v2` (+ `REM` + `Schmitt`) |
| **SiliGemma** | `11` | `3,927` | [`SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit`](https://huggingface.co/ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit) (`24474243`, LIVE) / [`E2B-FormA`](https://huggingface.co/ahrazzle/SiliGemma-4-E2B-FormA) (`886` dls) | **SHIPPED Flagship #3 (`siliquant#174`):** `SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit` (`14.59 GiB`, `KLD 0.064847`, `8.23 tok/s`, `12/12` OCR+prompts); next: `SiliGemma-4-E4B-v2` (+ `REM` + `Schmitt-C3b`); **Dec-26 wave Public HF Flagship #3 SHIPPED:** [`Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`](https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4) (`00d9ab40b09b`, H₆₄ IH-4 `4.25` bpw, `30.695` vs `3.249` tok/s vs BF16, blinded R2 `PASS`) |
| **SiliNanbeige** | `2` | `0` | [`SiliNanbeige-4.3-3B-v2`](https://huggingface.co/ahrazzle/SiliNanbeige-4.3-3B-v2) (`1cd45561`, LIVE) / [`DualLoop-v1`](https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit) (`71b4ecaa`) | **SHIPPED Flagship #4 (`siliquant#175`):** `SiliNanbeige-4.3-3B-v2` (bit-frozen `v1` + `REM(0.30,k=64)` + `Schmitt v2`, `WT2 PPL 31.82->31.20`, `DreamAmp -9.53%`, `AdvPost -5.34%`, `10.59 tok/s`) |
| **Caelis/HoloSphere/SiliSphere** | `7` | `1,694` | [`caelis-v2`](https://huggingface.co/ahrazzle/caelis-v2) (`05d61f8d`, LIVE) / [`holosphere-v2-cayleysu2-15m`](https://huggingface.co/ahrazzle/holosphere-v2-cayleysu2-15m) (`486` dls) | **SHIPPED Flagship #6 (`holosphere#28`):** `caelis-v2` (`109/109` frozen `v1` + `66,892` `v2`, `E5 640/640 = 1.0000`, All-4 `0.992969` `+18.75 pp`, `0.0%` FL fail, `56.02x` speed / `119.46x` VRAM at `N=512`); next: `holosphere-v5` |
| **Hone** | `2` | `75` | [`Hone-X-v3-50M-Byte`](https://huggingface.co/ahrazzle/Hone-X-v3-50M-Byte) (`41` dls) | `ahrazzle/Hone-X-v3-50M-Byte` (`41` dls) & `ahrazzle/Hone-0-v2-600Cell-Muon-125M` (`34` dls) -> `Hone-0-v3` (`hone#17` Harvard-GDN + `hone#18` episodic epoch-carry + `hone#19` Tikhonov `PC-WSC×DRQ` stacked on `Hone-0-v2`) |
| **OrthTriad LoRAs** | `3` | `89` | [`muse-glimmer-30b-orthtriad-lora`](https://huggingface.co/ahrazzle/muse-glimmer-30b-orthtriad-lora) (`45` dls) | `ahrazzle/muse-glimmer-30b-orthtriad-lora` (`45` dls) & `ahrazzle/gemma-4-31b-it-orthtriad-lora` (`39` dls; `wave2` private) -> post-HALO merge/stack `gemma-4-31b-it-orthtriad-lora` onto `siligemma4-31b-v2` + `Schmitt-C3b` gate |
| **Sili-Vertical 8GB-VRAM Series (Muse/Nemotron/Mistral/GPT-OSS)** | `4` | `342` | [`silimuse-30b-v2`](https://huggingface.co/ahrazzle/silimuse-30b-v2) (`106` dls) | `silimuse-30b-v2` (`106` dls), `silinemotron35-30b-v2` (`96`), `silimistral-24b-v2` (`84`), `siligptoss-20b-v2` (`56`) -> stack `USWS` + `REM` + GGUF packaging on top of `slqw-v5` vertical series |
| **Aletheia Specialists & Micro-Models** | `9` | `2,137` | [`aletheia-weaver-0.5b`](https://huggingface.co/ahrazzle/aletheia-weaver-0.5b) (`655` dls) | `aletheia-weaver-0.5b` (`655`), `scribe` (`640`), `prover` (`633`) + 6 pure-stdlib CPU `int8` micro-models -> distill `EXP-SUBQ-ISLAND1` `P_CTW` + `LPI-59` Schmitt triggers into `v2` |
| **Legacy Qwen2.5/SmolLM2** | `10` | `6,855` | [`Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-p0375-4.5bpw`](https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-p0375-4.5bpw) (`786` dls) | 9 early `A16-BlockH4` validation releases (`650–786` dls each) -> frozen archival reference baselines; supersede via `SiliQwen-3.5/4` & `SiliNanbeige-4.3` |

---

## SiliGoedel (`3` repos, `1,307` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** **LIVE Flagship #7 (`EXP-LPI61B-V32B` SHIPPED):** `ahrazzle/SiliGoedel-V3@ef8dafdd2f8d` -> `SiliGoedel-V3.1@020dcc236658` -> **`ahrazzle/SiliGoedel-V3.2@06726556b10b`** (`siliquant#180`, `VIBE-E35`, assistant-only masked `K=1` LoRA + `PC-WSC+DRQ` + Schmitt: `Pass@1 19/80`, `Pass@4 37/80`, `73/320` verified Lean, `0` axiom violations, loops `-73.3%` vs `V3.1`, `0/73` FP)

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/SiliGoedel-V3.2`](https://huggingface.co/ahrazzle/SiliGoedel-V3.2) | `0` | `2026-12-14` | `06726556b10b` | `ahrazzle/SiliGoedel-V3.1` (`PrincetonPLI/Goedel-Prover-V3`) | custom-cuda / PC-WSC+DRQ + Masked LoRA + Schmitt (`Pass@4 37/80`) | **Flagship #7 Anchor (`siliquant#180`)** |
| [`ahrazzle/SiliGoedel-V3.1`](https://huggingface.co/ahrazzle/SiliGoedel-V3.1) | `0` | `2026-12-13` | `020dcc236658` | `ahrazzle/SiliGoedel-V3` | custom-cuda / Bit-Frozen V3 + SchmittProofLoopStabilizer | Superseded by `SiliGoedel-V3.2` |
| [`ahrazzle/SiliGoedel-V3`](https://huggingface.co/ahrazzle/SiliGoedel-V3) | `1,307` | `2026-12-06` | `ef8dafdd2f8d` | `PrincetonPLI/Goedel-Prover-V3` | custom-cuda / E8 / D4 | Anchor -> stack `v(n+1)` |

## SilInkling (`3` repos, `1,830` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** `ahrazzle/SilInkling-2-Mini-FormA` (`1,166` dls) / `SilInkling-2.0` (`283` dls) -> `ahrazzle/SilInkling-3.0` (`EXP-LPI61A`: stack `Schmitt-PAC` + `loop_controllers_only` + `A16`/4b `PC-WSC` preserving `92.7%` untouched NVFP4/MXFP8 experts)

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/SilInkling-2-Mini-FormA`](https://huggingface.co/ahrazzle/SilInkling-2-Mini-FormA) | `1,166` | `2026-12-05` | `5c3f5a3cbcac` | `thinkingmachines/Inkling-2-Mini` | transformers / A16 | Anchor -> stack `v(n+1)` |
| [`ahrazzle/SilInkling-1.0`](https://huggingface.co/ahrazzle/SilInkling-1.0) | `381` | `2026-12-05` | `234952ce3144` | `thinkingmachines/Inkling-2-Mini` | custom-cuda / A16 | Compare / fold into lineage anchor |
| [`ahrazzle/SilInkling-2.0`](https://huggingface.co/ahrazzle/SilInkling-2.0) | `283` | `2026-12-05` | `72792978f55a` | `thinkingmachines/Inkling-2-Mini` | custom-cuda / A16 | Compare / fold into lineage anchor |

## SiliQwen (`7` repos, `2,046` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** **LIVE Flagship #2:** `ahrazzle/SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit@6b07447a844f` (`siliquant#173`, `VIBE-E19`); next: `SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw` -> `v2` (+ `REM` + `Schmitt`)

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit`](https://huggingface.co/ahrazzle/SiliQwen-4-35B-A3B-v3-OnlineFWHT-4bit) | `0` | `2026-12-13` | `6b07447a844f` | `Qwen/Qwen4-35B-A3B` | transformers / Online-FWHT / PC-WSC+DRQ / 4-bit + 345 KB Vision Guard | **Flagship #2 Anchor (`siliquant#173`)** |
| [`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`](https://huggingface.co/ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro) | `934` | `2026-12-05` | `2f64b5c2d05e` | `Qwen/Qwen4-35B-A3B` | custom-cuda / E8 / D4 / slqw4ple | Anchor -> stack `v(n+1)` |
| [`ahrazzle/SiliQwen-1.0`](https://huggingface.co/ahrazzle/SiliQwen-1.0) | `749` | `2026-11-28` | `e2b20439e696` | `Qwen/Qwen2.5-1.5B` | transformers / A16 | Compare / fold into lineage anchor |
| [`ahrazzle/SiliQwen-2.0`](https://huggingface.co/ahrazzle/SiliQwen-2.0) | `167` | `2026-11-28` | `1075f43cc7a6` | `Qwen/Qwen2.5-1.5B-Instruct` | custom-cuda / A16 | Compare / fold into lineage anchor |
| [`ahrazzle/siliqwen4-v2-b2pro`](https://huggingface.co/ahrazzle/siliqwen4-v2-b2pro) | `111` | `2026-12-05` | `2c8db33296c3` | `Qwen/Qwen4-35B-A3B` | custom-cuda / slqw-v5 | Compare / fold into lineage anchor |
| [`ahrazzle/SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw`](https://huggingface.co/ahrazzle/SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw) | `59` | `2026-12-12` | `0a5c0a094d25` | `Qwen/Qwen3.5-9B` | transformers / PC-WSC / E8 / 4.5bpw | Compare / fold into lineage anchor |
| [`ahrazzle/SiliQwen-3.0`](https://huggingface.co/ahrazzle/SiliQwen-3.0) | `26` | `2026-11-30` | `6a2b16fd4f7d` | `Qwen/Qwen2.5-1.5B-Instruct` | custom / Ternary | Compare / fold into lineage anchor |

## SiliGemma (`11` repos, `3,927` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** **LIVE Flagship #3:** `ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit@24474243fd1e` (`siliquant#174`, `VIBE-E22`); next: `SiliGemma-4-E4B-v2` (+ `REM` + `Schmitt-C3b`); **Dec-26 wave Public HF Flagship #3 SHIPPED (2026-12-26):** [`ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`](https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4) @ `00d9ab40b09bafaaf614ff31adfd0f8e23bd1651` (public, root `config.json` live, `trackDownloads=True`; LFS `model.safetensors` SHA-256 `e018cda0e2a955a26eef800cf4dee4f100f85b68404ec10829fb6cdbf5bfbbff`, `5,631,805,476` B, byte-exact vs local `SHA256SUMS` 13/13 OK; member of collections `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768` (14 items) + `ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008` (18 items), both verified via `get_collection`; blinded R2 audit **PASS**, 0 blocking defects; live README apros gate 0/0). RTX 3080 Laptop 8 GiB metrics: `30.695324` vs BF16 `3.249265` tok/s (`9.45x`), peak board `2,931` vs `6,281` MiB, chat PPL `98.16254449` vs `79.64655876`, KL `0.34211513` nats, top-1 `191/255` (`74.90%`), `5.99282124` file bpw.

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4`](https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4) | `0` | `2026-12-26` | `00d9ab40b09b` | `google/gemma-4-E4B-it` | custom-cuda+triton / SphereMap H₆₄ IH-4 / 4.25 bpw (5.9928 file bpw) | **Dec-26 wave Public HF Flagship #3** (blinded R2 `PASS`; collections A+B verified) |
| [`ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4`](https://huggingface.co/ahrazzle/Gemma-4-E4B-it-SphereMap-v3-LUT4) | `0` | `2026-12-27` | `836a746ce981` | `google/gemma-4-E4B-it` | triton / SphereMap-v3 LUT4 (H₆₄/8 + 16-centroid Lloyd–Max) + selective W8 / ~4 bpw | **Dec-27 wave LUT4 release** (PPL `86.392` vs BF16 `87.344`, KL `0.05948`, `40.34` vs `30.81` tok/s; blinded audit FAIL on workspace hygiene only, release dir clean) |
| [`ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit`](https://huggingface.co/ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit) | `0` | `2026-12-13` | `24474243fd1e` | `google/gemma-4-26B-A4B-it` | transformers / Online-FWHT / PC-WSC+DRQ / 4-bit + 5-bit attn/vis | **Flagship #3 Anchor (`siliquant#174`)** |
| [`ahrazzle/SiliGemma-4-E2B-FormA`](https://huggingface.co/ahrazzle/SiliGemma-4-E2B-FormA) | `886` | `2026-11-28` | `df0348e3ae72` | `google/gemma-4-E2B-it` | transformers / A16 | Anchor -> stack `v(n+1)` |
| [`ahrazzle/SiliGemma-4-E2B-FormB-Native`](https://huggingface.co/ahrazzle/SiliGemma-4-E2B-FormB-Native) | `860` | `2026-11-28` | `949de2b66f4a` | `google/gemma-4-E2B-it` | custom-cuda / A16 | Compare / fold into lineage anchor |
| [`ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw`](https://huggingface.co/ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw) | `723` | `2026-12-08` | `e17e9e074b98` | `google/gemma-3-27b-it` | gguf / A16 / 4.5bpw | Compare / fold into lineage anchor |
| [`ahrazzle/SiliGemma-2.0`](https://huggingface.co/ahrazzle/SiliGemma-2.0) | `692` | `2026-11-28` | `d50c1c238187` | `google/gemma-4-E2B-it` | custom-cuda / A16 | Compare / fold into lineage anchor |
| [`ahrazzle/SiliGemma-1.0`](https://huggingface.co/ahrazzle/SiliGemma-1.0) | `416` | `2026-11-27` | `4927f4c82588` | `google/gemma-4-E2B-it` | custom-cuda / A16 | Compare / fold into lineage anchor |
| [`ahrazzle/SiliGemma-3.0`](https://huggingface.co/ahrazzle/SiliGemma-3.0) | `217` | `2026-11-30` | `eb8dabfd5d85` | `google/gemma-4-E4B-it` | custom-cuda | Compare / fold into lineage anchor |
| [`ahrazzle/siligemma4-31b-v2`](https://huggingface.co/ahrazzle/siligemma4-31b-v2) | `99` | `2026-12-05` | `636082540696` | `google/gemma-4-31B-it` | custom-cuda / slqw-v5 | Compare / fold into lineage anchor |
| [`ahrazzle/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw`](https://huggingface.co/ahrazzle/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw) | `34` | `2026-12-12` | `91d9ccaa4dfb` | `google/gemma-4-E4B-it` | transformers / E8 / 4.5bpw | Compare / fold into lineage anchor |

## SiliNanbeige (`2` repos, `0` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** **LIVE Flagship #4 (`EXP-LPI61C` SHIPPED):** `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit@71b4ecaa68c5` (`v1`) -> **`ahrazzle/SiliNanbeige-4.3-3B-v2@1cd45561ba62`** (`siliquant#175`, `VIBE-E24`, bit-frozen `154/154` `v1` + `88` `REMInputProjector(0.30,k=64)` + `Schmitt v2`)

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/SiliNanbeige-4.3-3B-v2`](https://huggingface.co/ahrazzle/SiliNanbeige-4.3-3B-v2) | `0` | `2026-12-13` | `1cd45561ba62` | `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit` | transformers / Bit-Frozen v1 + REM(0.30,k=64) + Schmitt v2 | **Flagship #4 Anchor (`siliquant#175`)** |
| [`ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit`](https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit) | `0` | `2026-12-13` | `71b4ecaa68c5` | `Nanbeige/Nanbeige4.3-3B` | transformers / PC-WSC / DRQ / 4-bit | Anchor -> stack `v(n+1)` |

## Caelis/HoloSphere/SiliSphere (`7` repos, `1,694` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** **LIVE Flagship #6 (`EXP-LPI61D` SHIPPED):** `ahrazzle/caelis-v1@88efa4facc68` -> **`ahrazzle/caelis-v2@05d61f8d4857`** (`holosphere#28`, `VIBE-E28`, `109/109` frozen `v1` + Zero-Cholesky FL + $O(4)$ chiral head + Schmitt-Cayley); next: `holosphere-v5`

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/caelis-v2`](https://huggingface.co/ahrazzle/caelis-v2) | `0` | `2026-12-14` | `05d61f8d4857` | `ahrazzle/caelis-v1` | transformers / Frozen v1 + Zero-Cholesky FL + Chiral + Schmitt-Cayley | **Flagship #6 Anchor (`holosphere#28`)** |
| [`ahrazzle/holosphere-v2-cayleysu2-15m`](https://huggingface.co/ahrazzle/holosphere-v2-cayleysu2-15m) | `486` | `2026-11-27` | `1f3301fa85f9` | From-scratch / custom | pytorch / Cayley | Anchor -> stack `v(n+1)` |
| [`ahrazzle/holosphere-v4-monarch2-sm86-15m`](https://huggingface.co/ahrazzle/holosphere-v4-monarch2-sm86-15m) | `322` | `2026-11-27` | `a72c3eb4fab9` | From-scratch / custom | pytorch / Cayley-SU(2) | Compare / fold into lineage anchor |
| [`ahrazzle/holosphere-v3-unified-sm86-15m`](https://huggingface.co/ahrazzle/holosphere-v3-unified-sm86-15m) | `307` | `2026-11-27` | `6db890899edc` | From-scratch / custom | pytorch / Cayley-SU(2) | Compare / fold into lineage anchor |
| [`ahrazzle/SiliSphere`](https://huggingface.co/ahrazzle/SiliSphere) | `294` | `2026-11-28` | `1a9d546f41fb` | From-scratch / custom | transformers / A16 | Compare / fold into lineage anchor |
| [`ahrazzle/SiliSphere-2.0`](https://huggingface.co/ahrazzle/SiliSphere-2.0) | `207` | `2026-11-30` | `c9ff0dc1ecf8` | From-scratch / custom | transformers / Cayley | Compare / fold into lineage anchor |
| [`ahrazzle/caelis-v1`](https://huggingface.co/ahrazzle/caelis-v1) | `78` | `2026-12-12` | `88efa4facc68` | From-scratch / custom | transformers / Cayley-Menger | Compare / fold into lineage anchor |

## Hone (`2` repos, `75` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** `ahrazzle/Hone-X-v3-50M-Byte` (`41` dls) & `ahrazzle/Hone-0-v2-600Cell-Muon-125M` (`34` dls) -> `Hone-0-v3` (`hone#17` Harvard-GDN + `hone#18` episodic epoch-carry + `hone#19` Tikhonov `PC-WSC×DRQ` stacked on `Hone-0-v2`)

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/Hone-X-v3-50M-Byte`](https://huggingface.co/ahrazzle/Hone-X-v3-50M-Byte) | `41` | `2026-12-12` | `0cb765fb7676` | From-scratch / custom | safetensors | Anchor -> stack `v(n+1)` |
| [`ahrazzle/Hone-0-v2-600Cell-Muon-125M`](https://huggingface.co/ahrazzle/Hone-0-v2-600Cell-Muon-125M) | `34` | `2026-12-12` | `236404e2e1c1` | From-scratch / custom | transformers / 600-cell / 2-bit | Compare / fold into lineage anchor |

## OrthTriad LoRAs (`3` repos, `89` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** `ahrazzle/muse-glimmer-30b-orthtriad-lora` (`45` dls) & `ahrazzle/gemma-4-31b-it-orthtriad-lora` (`39` dls; `wave2` private) -> post-HALO merge/stack `gemma-4-31b-it-orthtriad-lora` onto `siligemma4-31b-v2` + `Schmitt-C3b` gate

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/muse-glimmer-30b-orthtriad-lora`](https://huggingface.co/ahrazzle/muse-glimmer-30b-orthtriad-lora) | `45` | `2026-12-11` | `01752d06de01` | `meta-models/Muse-Glimmer-30B` | peft / LoRA | Anchor -> stack `v(n+1)` |
| [`ahrazzle/gemma-4-31b-it-orthtriad-lora`](https://huggingface.co/ahrazzle/gemma-4-31b-it-orthtriad-lora) | `39` | `2026-12-11` | `b343c12831ab` | `google/gemma-4-31B-it` | peft / LoRA | Compare / fold into lineage anchor |
| [`ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2`](https://huggingface.co/ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2) *(private)* | `5` | `2026-12-06` | `6a3f60923c1c` | `google/gemma-4-31B-it` | peft / PRIVATE / LoRA | Compare / fold into lineage anchor |

## Sili-Vertical 8GB-VRAM Series (Muse/Nemotron/Mistral/GPT-OSS) (`4` repos, `342` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** `silimuse-30b-v2` (`106` dls), `silinemotron35-30b-v2` (`96`), `silimistral-24b-v2` (`84`), `siligptoss-20b-v2` (`56`) -> stack `USWS` + `REM` + GGUF packaging on top of `slqw-v5` vertical series

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/silimuse-30b-v2`](https://huggingface.co/ahrazzle/silimuse-30b-v2) | `106` | `2026-12-05` | `32db33cb5924` | `meta-models/Muse-Glimmer-30B` | custom-cuda / slqw-v5 | Anchor -> stack `v(n+1)` |
| [`ahrazzle/silinemotron35-30b-v2`](https://huggingface.co/ahrazzle/silinemotron35-30b-v2) | `96` | `2026-12-05` | `556f806b8383` | `nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` | custom-cuda / slqw-v5 | Compare / fold into lineage anchor |
| [`ahrazzle/silimistral-24b-v2`](https://huggingface.co/ahrazzle/silimistral-24b-v2) | `84` | `2026-12-05` | `480215a1741a` | `mistralai/Devstral-Small-2-24B-Instruct-2512` | custom-cuda / slqw-v5 | Compare / fold into lineage anchor |
| [`ahrazzle/siligptoss-20b-v2`](https://huggingface.co/ahrazzle/siligptoss-20b-v2) | `56` | `2026-12-05` | `fba8bacbd4e7` | `openai/gpt-oss-20b` | custom-cuda / slqw-v5 | Compare / fold into lineage anchor |

## Aletheia Specialists & Micro-Models (`9` repos, `2,137` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** `aletheia-weaver-0.5b` (`655`), `scribe` (`640`), `prover` (`633`) + 6 pure-stdlib CPU `int8` micro-models -> distill `EXP-SUBQ-ISLAND1` `P_CTW` + `LPI-59` Schmitt triggers into `v2`

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/aletheia-weaver-0.5b`](https://huggingface.co/ahrazzle/aletheia-weaver-0.5b) | `655` | `2026-11-27` | `9cee2bd7f716` | `Qwen/Qwen2.5-0.5B` | transformers / Specialist | Anchor -> stack `v(n+1)` |
| [`ahrazzle/aletheia-scribe-0.5b`](https://huggingface.co/ahrazzle/aletheia-scribe-0.5b) | `640` | `2026-11-27` | `da44d3a761be` | `Qwen/Qwen2.5-0.5B` | transformers / LoRA / Specialist | Compare / fold into lineage anchor |
| [`ahrazzle/aletheia-prover-0.5b`](https://huggingface.co/ahrazzle/aletheia-prover-0.5b) | `633` | `2026-11-27` | `a18057e48467` | `Qwen/Qwen2.5-0.5B` | transformers / LoRA / Specialist | Compare / fold into lineage anchor |
| [`ahrazzle/aletheia-lean-triage`](https://huggingface.co/ahrazzle/aletheia-lean-triage) | `40` | `2026-12-01` | `543e134056db` | From-scratch / custom | custom / INT8-micro | Compare / fold into lineage anchor |
| [`ahrazzle/aletheia-harness-oracle`](https://huggingface.co/ahrazzle/aletheia-harness-oracle) | `39` | `2026-12-01` | `54e28cbf7d5c` | From-scratch / custom | custom / INT8-micro | Compare / fold into lineage anchor |
| [`ahrazzle/aletheia-vacuity-radar`](https://huggingface.co/ahrazzle/aletheia-vacuity-radar) | `36` | `2026-12-02` | `5c42541eda87` | From-scratch / custom | custom / INT8-micro | Compare / fold into lineage anchor |
| [`ahrazzle/aletheia-operator-fingerprint`](https://huggingface.co/ahrazzle/aletheia-operator-fingerprint) | `33` | `2026-12-01` | `7a5c0e6bb14e` | From-scratch / custom | custom / INT8-micro | Compare / fold into lineage anchor |
| [`ahrazzle/aletheia-homing-cx`](https://huggingface.co/ahrazzle/aletheia-homing-cx) | `31` | `2026-12-01` | `f1cfce9b7749` | From-scratch / custom | custom / INT8-micro | Compare / fold into lineage anchor |
| [`ahrazzle/aletheia-steelman-lens`](https://huggingface.co/ahrazzle/aletheia-steelman-lens) | `30` | `2026-12-01` | `09e933fe7394` | From-scratch / custom | custom / INT8-micro | Compare / fold into lineage anchor |

## Legacy Qwen2.5/SmolLM2 (`10` repos, `6,855` dls)

- **Compounding Path (`v(n) -> v(n+1)`):** 9 early `A16-BlockH4` validation releases (`650–786` dls each) -> frozen archival reference baselines; supersede via `SiliQwen-3.5/4` & `SiliNanbeige-4.3`

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-p0375-4.5bpw`](https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-p0375-4.5bpw) | `786` | `2026-11-28` | `9e0fba7c05b9` | `Qwen/Qwen2.5-3B` | transformers / A16 / 4.5bpw | Anchor -> stack `v(n+1)` |
| [`ahrazzle/SmolLM2-360M-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw`](https://huggingface.co/ahrazzle/SmolLM2-360M-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw) | `711` | `2026-11-28` | `61db113ad397` | `HuggingFaceTB/SmolLM2-360M` | transformers / A16 / 4.5bpw | Compare / fold into lineage anchor |
| [`ahrazzle/Qwen2.5-3B-Siliquant-A16-ProjTypeUniform-ZeroCal-4.5bpw`](https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-ProjTypeUniform-ZeroCal-4.5bpw) | `687` | `2026-11-28` | `44d5410e5d12` | `Qwen/Qwen2.5-3B` | transformers / A16 / 4.5bpw | Compare / fold into lineage anchor |
| [`ahrazzle/SmolLM2-360M-Siliquant-A16-BlockH4-AdaptZeroCal-4.5bpw`](https://huggingface.co/ahrazzle/SmolLM2-360M-Siliquant-A16-BlockH4-AdaptZeroCal-4.5bpw) | `683` | `2026-11-28` | `23d18a3d03b9` | `HuggingFaceTB/SmolLM2-360M` | transformers / A16 / 4.5bpw | Compare / fold into lineage anchor |
| [`ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-3.0bpw`](https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-3.0bpw) | `680` | `2026-11-28` | `f63ce4263711` | `Qwen/Qwen2.5-3B` | transformers / A16 / 3.0bpw | Compare / fold into lineage anchor |
| [`ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw`](https://huggingface.co/ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw) | `679` | `2026-11-28` | `c9dfb1b17fa9` | `Qwen/Qwen2.5-1.5B` | transformers / A16 / 4.5bpw | Compare / fold into lineage anchor |
| [`ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw`](https://huggingface.co/ahrazzle/Qwen2.5-1.5B-Siliquant-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw) | `661` | `2026-11-28` | `b89d7e46ac03` | `Qwen/Qwen2.5-1.5B` | transformers / A16 / 4.5bpw | Compare / fold into lineage anchor |
| [`ahrazzle/Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw`](https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw) | `660` | `2026-11-28` | `f80bdea4edff` | `Qwen/Qwen2.5-0.5B` | transformers / A16 / 4.5bpw | Compare / fold into lineage anchor |
| [`ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-4.5bpw`](https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadSnake-4.5bpw) | `658` | `2026-11-28` | `ea9024a00811` | `Qwen/Qwen2.5-3B` | transformers / A16 / 4.5bpw | Compare / fold into lineage anchor |
| [`ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-Sqrt-4.5bpw`](https://huggingface.co/ahrazzle/Qwen2.5-3B-Siliquant-A16-BlockH4-QuadLPT-Sqrt-4.5bpw) | `650` | `2026-11-28` | `e0385ccbe4a9` | `Qwen/Qwen2.5-3B` | transformers / A16 / 4.5bpw | Compare / fold into lineage anchor |

## Dory 2.0 SphereMap (`2` repos, Dec-26/27 wave)

- **Compounding Path (`v(n) -> v(n+1)`):** `ahrazzle/Dory-2.0-4B-CrystalSpec-v2` (`816e5e58`, Dec-26) -> **`ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4`** (Dec-27 LUT4 wave; stack kurtosis/max-rms cliff predictor + Puli-style ternary codec at matched bpw next)

| Repo ID | Dls | Modified | Commit SHA | Base Model | Method / Format | Next Compounded Target |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| [`ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4`](https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4) | `0` | `2026-12-27` | `468308a5d6c6` | `Dory-2.0-4B` | triton / SphereMap-v3 LUT4 (H₆₄/8, seed `20261227+23*layer+index`) + 6 down_proj symmetric W8 (full-vocab KL) | **Dec-27 wave LUT4 release** (PPL `16.096` vs BF16 `15.592`, KL `0.05542`, `13.02` vs `8.78` tok/s `1.48x`, NVML `3,473` vs `7,175` MiB; LFS SHA-256 `fdebde35d5d4942e4af790c4214005f9f4501c494e5aea45311981dba134c098`; blinded audit `PASS`) |
| [`ahrazzle/Dory-2.0-4B-CrystalSpec-v2`](https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-v2) | `0` | `2026-12-26` | `816e5e58` | `Dory-2.0-4B` | custom-cuda / CrystalSpec-v2 | Superseded by SphereMap-v3-LUT4 for decode speed |
