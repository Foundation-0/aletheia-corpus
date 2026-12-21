---
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE
task_categories:
  - text-generation
language:
  - en
  - ar
  - zh
  - ja
  - ko
  - multilingual
size_categories:
  - 100K<n<1M
pretty_name: Qwen4-35B-A3B Linguistic TokenPage & SLQW4PLE Layout Map
tags:
  - qwen4
  - tokenpage
  - bayt-al-hikma
  - per-layer-embeddings
  - ple
  - lattice-quantization
  - slqw4ple
  - qwen
  - parquet
configs:
  - config_name: default
    data_files:
      - split: train
        path: data/qwen4_linguistic_clusters.parquet
---

<p align="center">
  <a href="https://huggingface.co/datasets/ahrazzle/Qwen4-Linguistic-Tokenpage-PLE-mlabs">Dataset</a> |
  <a href="https://github.com/Moissanite-Labs/tokenpage">TokenPage GitHub</a> |
  <a href="https://github.com/Moissanite-Labs/qwen">Moissanite Qwen GitHub</a> |
  <a href="https://github.com/Foundation-0/bayt-al-hikma">Bayt al-Hikma</a> |
  <a href="https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE">Apache-2.0 License</a>
  <br>
  <b>Status</b>: <code>[BLINDED PASS]</code> |
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen4-35B-A3B/blob/main/LICENSE">Apache 2.0</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen4-35B-A3B Linguistic TokenPage & `SLQW4PLE` Layout Map

> **[BLINDED PASS]:** Independent multi-architecture blinded audit completed (`0 P0 | 0 P1`; deterministic `248,320`-token vocabulary cluster maps, `39.31 MiB / 5.04 MiB` `SLQW4PLE` layout ledger, `184/168/160` `--vram-experts` headroom tables, live pretrained `Qwen/Qwen4-35B-A3B@849378c8` `38.15 GiB` `layers.1.ple` & `embed_tokens` Hardware Diagnosis `data/real_qwen4_ple_diagnosis.json`, and `SHA256SUMS` parity verified).

Deterministic **`248,320`-token** cross-script code-page partition, `Bayt al-Hikma` morphological cluster map, Arabic *rasm* homography audit, bijective `TokenPage` virtual-page slot assignments, `SLQW4PLE` `64`-bit binary ABI specification, and standalone cloud-GPU weight diagnostic for **`Qwen/Qwen4-35B-A3B`** (`rev 849378c8db0d4537b7c6731738147378729d8920`).

This dataset contains **zero model weights** — only deterministic tokenizer-derived structural tables, exact integer memory/ABI specifications, and standalone verification scripts.

---

## **1. Measurement Scope & Strict Separation of Real vs. Synthetic Evidence**

To prevent conflating tokenizer structure with pretrained weight statistics, every result below is partitioned into three explicit scopes:

1. **Real `Qwen/Qwen4-35B-A3B@849378c8` Tokenizer & Architecture Measurements (Directly Verified Here):**
   - Exact `248,320`-token vocabulary (`248,044` base BPE + `33` named added + `243` reserved slots, `tokenizer.json` SHA-256 `acfb8b5f1aefe5b6705cb33f4bd82e0525efcd6c26658f26a15397696983262e`).
   - **`80.79%` (`200,630 / 248,320`)** of all tokens belong to **`35,068`** multi-token morphological clusters (`82,758` total clusters across `7` mutually exclusive `TokenPage` code-pages).
   - **Arabic *Rasm* Homography Audit (`8,712` real Arabic tokens):** Pointed morphological light stemming maps `7,836` distinct trimmed Arabic forms (`6,639` distinct pointed *rasm* skeletons) to `4,598` light stems (`1.704x` reduction from trimmed forms; `1.444x` from pointed *rasm*), whereas stripping consonant dots (`dotless_rasm`) collapses `6,639 -> 5,125` — an extra **`22.80%`** false homograph collision rate. Morphological clustering therefore accelerates page locality and centroid sharing **only when paired with per-token residuals**.
   - **Held-Out Real-Token Page Locality (`16` disjoint `512`-token documents across `4` domains):** Tiered `L2_plus` beats native BPE order (`L0`) on `4/4` domains (`1.208x` overall `4 KiB`, `1.479x` overall `64 KiB`, `2.309x` on `arabic_multilingual` `64 KiB` at `512 B/row` and `3.358x` at `34 B/row`). Co-locating all `8` prime-hashed heads of calibration-observed bigrams/trigrams into contiguous **N-Gram-Major `TokenPage`** blocks cuts `4 KiB` page faults by **`10.03x-14.28x`** on covered n-grams.
   - **Exact Integer `layers.1.ple` Anatomy & `D4` Spherical Ball:** `128` shards x `[1,250,028, 128]` BF16 = `20,480,458,752` params = **`38.1478 GiB`** (`16` coprime prime-hashed heads, `262,144`-DOF `GL(128)^16` offline gauge); exact `256`-point shifted `D4+(1/2)^4` ball `||y||^2 <= 9` (`8 + 32 + 48 + 64 + 104 = 256`, exact `D^1 = D^3 = 0`, `D^2 = 432 I_4`).
2. **Controlled Synthetic Weight-Regime Benchmarks (`Reg-A` & `Reg-B`, `15/15` Blind Seeds):**
   - Evaluated on synthetic multi-head embedding regimes (`Reg-A`: globally high-rank clustered manifold; `Reg-B`: adversarial unclustered isotropic kill gate) across `15` held-out blind seeds (`10..14`, `20..24`, `30..34`) with hyperparameters frozen strictly on primary seeds `0..4`.
   - **Not pretrained `Qwen4` weights:** These benchmarks establish the compression algorithm's behavior and prove the automatic `R^2_adj >= 0.30` gate turns centroid storage **off** with `0/15` false positives in unclustered `Reg-B`.
3. **Real Pretrained `Qwen/Qwen4-35B-A3B@849378c8` hardware Weight Diagnosis (Directly Verified Here — `data/real_qwen4_ple_diagnosis.json`):**
   - Full streaming FP64 scan of all **`160,003,584`** rows across all **`128`** `layers.1.ple` shards (`38.15 GiB` BF16) plus `embed_tokens` (`248,320 x 2,048`) on real `NVIDIA RTX PRO 6000 Blackwell` hardware (`217.31 s` scan + `81.92 s` `G0..G4` SQNR & coherence eval, SHA-256 `f491729814fcefeddebdeed111fe675a9263b751eed19200a37ec491a7c1d74e`).
   - **High-Rank Wall Confirmed on Real Pretrained Weights (`16/16` Heads):** `min_eta_half = 0.6252`, `mean_eta_half = 0.6373`, `mean_eff_rank = 92.79 / 128` (bigram heads `0..7`: `94.56-100.69`; trigram heads `8..15`: `84.94-91.73`), clamped `cond(M_h^*) = 1.33-1.37`, `GL(128)^16` forward invariance max delta = `2.72e-15`. Naive rank-64 SVD collapses to **`3.321 dB`** SQNR.
   - **Real Cluster Coherence & Auto-Gate (`tau_r2_enable = 0.30`):** Real `embed_tokens` (`200,630` multi-cluster tokens / `35,068` clusters) achieves `R^2_raw = 0.3339`, **`R^2_adj = 0.1928`**, **`delta_cos = +0.2806`** (`English_Latin_Prose R^2_adj = 0.2824`, `European R^2_adj = 0.2548`, `Arabic_Semitic R^2_adj = 0.1985`). Real prime-hashed `layers.1.ple` (`4,096` WikiText-2 tokens): bigram head-0 `R^2_raw = 0.3285`, **`R^2_adj = 0.2350`**, `delta_cos = +0.2857` (`Math_LaTeX_Digits R^2_adj = 0.4877`); trigram head-8 **`R^2_adj = 0.0830`**, `delta_cos = +0.1555`. Because overall `R^2_adj < 0.30`, the fail-closed auto-gate correctly selected **`Reg-B_Isotropic_Unclustered`** (`B2_PRO_SLQW4PLE_FULLRANK_TOKENPAGE_GL_D4`, `ple_mode = 0`, global centroids OFF, `mxfp8_ple_proj = true`) — validating the exact kill-gate design proven on synthetic `Reg-B`!
   - **Real `layers.1.ple` End-to-End Impact:** Compressing all `38.15 GiB` of real `layers.1.ple` to **`5.07 GiB`** (`7.53x`) with **`G3` (`D4_SHIFT256 + H64`, `2.125 bpw`, `9.916 dB` GL128 / `10.007 dB` raw, `0.0` lattice round-trip error)** incurs only **`+0.00564` NLL** (`2.047602 -> 2.053243`) on real held-out WikiText-2 (`4` chunks).

---

## **2. Real `Qwen/Qwen4-35B-A3B` Vocabulary Anatomy (`248,320` Tokens)**

| `TokenPage` Code-Page | Exact Tokens | Vocab Share | Total Clusters | Multi-Token Clusters (`>=2`) | Multi-Token Coverage | Mean / Max Size |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `English_Latin_Prose` | `104,198` | `41.961%` | `43,935` | `18,508` | `75.60%` | `2.37` / `70` |
| `CJK_EastAsian` | `65,927` | `26.549%` | `5,480` | `3,604` | `97.15%` | `12.03` / `1,303` |
| `European_Cyrillic_Indic_Other` | `42,408` | `17.078%` | `22,967` | `7,831` | `64.31%` | `1.85` / `114` |
| `Code_Identifiers_Ops` | `21,012` | `8.462%` | `5,349` | `2,981` | `88.73%` | `3.93` / `502` |
| `Arabic_Semitic` | `9,388` | `3.781%` | `4,581` | `1,920` | `71.66%` | `2.05` / `267` |
| `ByteFallback_Control_Special` | `2,858` | `1.151%` | `52` | `27` | `99.13%` | `54.96` / `1,309` |
| `Math_LaTeX_Digits` | `2,529` | `1.018%` | `394` | `197` | `92.21%` | `6.42` / `741` |
| **TOTAL (`Qwen/Qwen4-35B-A3B`)** | **`248,320`** | **`100.000%`** | **`82,758`** | **`35,068`** | **`80.79%`** | **`3.00` / `1,309`** |

---

## **3. Controlled Synthetic Weight-Regime Summary (`15/15` Blind Seeds, `0..4` Frozen)**

*(Scope: synthetic multi-head weight regimes `[V=2048, G=64, H=16, d_h=16]` and `T=1024..4096` QSA trajectories — NOT real pretrained 35B weights.)*

| Benchmark Regime | Method | Eff. Rate / Footprint | Blind `10..14` / `20..24` / `30..34` Metrics | Gate / Behavior |
| :--- | :--- | ---: | :--- | :--- |
| **PLE `Reg-A`** *(Clustered High-Rank)* | Flat `Z1` 4-bit ref | `4.125 bpw` | `15.39` / `15.59` / `15.44 dB` SQNR | 4-bit baseline |
| **PLE `Reg-A`** *(Clustered High-Rank)* | Global SVD (`r=8`) | `2.065 bpw` | `3.02` / `3.20` / `3.25 dB` SQNR | Collapses (`15/15` high-rank wall) |
| **PLE `Reg-A`** *(Clustered High-Rank)* | **`SLQW4PLE` Auto-Gated (`G4_2b`)** | **`1.875 bpw`** | **`16.72` / `16.90` / `16.91 dB` SQNR** | Centroids ON (`15/15`); beats 4-bit `Z1` at `2.20x` fewer bytes |
| **PLE `Reg-B`** *(Adversarial Isotropic)* | Unconditional Centroid (`G3_2b`) | `1.715 bpw` | `6.53` / `6.57` / `6.28 dB` SQNR | Loses `15/15` vs unclustered `D4` (kill gate fires) |
| **PLE `Reg-B`** *(Adversarial Isotropic)* | **`SLQW4PLE` Auto-Gated (`G4_2b`)** | **`2.043 bpw`** | **`13.29` / `13.22` / `13.18 dB` SQNR** | Centroids OFF (`0/15` false positives); beats all arms `15/15` |
| **QSA Indexer (`Q5`)** | **`Q5-D4` (`D4/4D4+H64` + Fix A + Pre-RoPE `D3`-EMA)** | **`85 B/tok`** | `1/20` (`0` ULP), `3.64x-4.00x` fewer scans, `100%` recall, `0.21%-0.23%` L2 vs `Q0` | Unlocks `128K` on a **nominal `8.00 GiB` headless GPU oracle** with `packed_q5` KV (`110.02 MiB` = `62.02 MiB` recurrent + `48.00 MiB` static scratch, plus `280.00 MiB` CUDA ctx; `+5.04 MiB` free incl. `39.31 MiB` combined SLQW4PLE GPU cache & MXFP8-proj + `7,680 B` tail; `+34.05 MiB` shipped MXFP8-proj only; `+44.36 MiB` base) |

#### Nominal `8.00 GiB` Oracle vs. Desktop/Laptop `8 GiB` Hardware Headroom (`--vram-experts`, `31.875 MiB/expert`)

All `B2 Pro` `184/256`-expert totals in `data/qwen4_slqw4ple_layout.json` assume a **nominal `8.00 GiB` headless GPU oracle** (`6.8724 GiB` weights + `110.02 MiB` recurrent/scratch + `280.00 MiB` CUDA ctx + `5,845 B/tok` `packed_q5` KV + `7,680 B` tail; `128K` = `7.9668 GiB` shipped MXFP8-proj / `7.9772 GiB` incl. `10.66 MiB` LoRA / `7.9951 GiB` incl. `39.31 MiB` combined `SLQW4PLE` GPU cache). On a real desktop/laptop `8 GiB` GPU with display compositor overhead — such as the showcased `NVIDIA GeForce RTX 3080 Laptop GPU` exposing **`7.7087 GiB` CUDA-usable / `7.5418 GiB` initial-free** — `184/256` fits `32K` (`7.4316 GiB`) as-delivered, while `64K` (`7.6100 GiB`) and `128K` (`7.9668 GiB`) require lowering `--vram-experts` (`33,423,360 B` = `31.875 MiB` saved per offloaded expert across `40` layers) to stay strictly `<= 7.50 GiB`:

| `--vram-experts` | GPU Weights (`.slqw`) | `32K` (Alloc / +`280 MiB` Ctx) | `64K` (Alloc / +`280 MiB` Ctx) | `128K` (Alloc / +`280 MiB` Ctx) | `128K` incl. `10.66 MiB` LoRA | Target Hardware Envelope |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| **`184 / 256`** *(default)* | `6.8724 GiB` | `7.1582 / 7.4316 GiB` | `7.3366 / 7.6100 GiB` | `7.6933 / 7.9668 GiB` | `7.9772 GiB` | Nominal `8.00 GiB` headless GPU oracle (`>= 7.97–7.98 GiB` usable; fits `32K` on `7.5418 GiB`-free laptop) |
| **`168 / 256`** (`-510.00 MiB`) | `6.3743 GiB` | `6.6601 / 6.9336 GiB` | `6.8385 / 7.1120 GiB` | `7.1953 / 7.4687 GiB` | **`7.4791 GiB`** | Tested RTX 3080 Laptop (`7.5418 GiB` free): strictly **`<= 7.50 GiB`** at `64K` & `128K` |
| **`160 / 256`** (`-765.00 MiB`) | `6.1253 GiB` | `6.4111 / 6.6846 GiB` | `6.5895 / 6.8629 GiB` | `6.9462 / 7.2197 GiB` | **`7.2301 GiB`** | Recommended desktop/laptop `128K`: strictly **`<= 7.25 GiB`** (`> 310 MiB` compositor headroom) |

---

## **3b. Real Pretrained `Qwen/Qwen4-35B-A3B@849378c8` Hardware Diagnosis (`data/real_qwen4_ple_diagnosis.json`)**

*(Scope: real pretrained `Qwen/Qwen4-35B-A3B@849378c8` weights — all `160,003,584` `layers.1.ple` rows across `128` shards scanned in FP64; `G0..G4` SQNR evaluated on `32,768` stratified real rows across all `16` heads.)*

### Real `layers.1.ple` Codec Ladder (`G0..G4` vs. Rank-64 SVD, `38.15 GiB` BF16 Source)

| Arm / Codec | Effective Rate | Full `layers.1.ple` Footprint | Compression vs. BF16 | Real `layers.1.ple` SQNR | Max Round-Trip Err | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| **SVD (`r=64`, raw)** | `2.0625 bpw` | `4.91 GiB` | `7.76x` | **`3.321 dB`** | — | High-rank wall (`eff_rank = 92.79/128`) causes collapse |
| **`G4` (`D4/4D4* + H64`, `GL128`)** | `1.5625 bpw` | `3.73 GiB` | `10.24x` | `6.696 dB` | `0.0` | Ultra-compact `1.56 bpw` fallback |
| **`G2` (`D4/4D4 + H64`, `GL128`)** | `2.1250 bpw` | `5.07 GiB` | `7.53x` | `9.240 dB` | `0.0` | Unshifted `D4` 256-codebook |
| **`G3` (`D4_SHIFT256 + H64`) — Selected for `B2 Pro`** | **`2.1250 bpw`** | **`5.07 GiB`** | **`7.53x`** | **`9.916 dB` (`GL128`) / `10.007 dB` (raw)** | **`0.0`** | **Real WT2 `Delta_NLL = +0.00564` (`2.0476 -> 2.0532`)** |
| **`G0` (Flat `Z1` 4-bit)** | `4.1250 bpw` | `9.84 GiB` | `3.88x` | `19.366 dB` (raw) / `19.371 dB` (`GL128`) | — | Scalar 4-bit reference |
| **`G1` (`E8 + H64`, offline `GL128`)** | `4.1250 bpw` | `9.84 GiB` | `3.88x` | **`21.422 dB`** (`21.414 dB` raw) | `0.0` | **`+2.05 dB`** over flat 4-bit `Z1` at identical bytes |

### Real Morphological Cluster Coherence (`embed_tokens` & Hashed `layers.1.ple`)

| Real Weight Tensor / Scope | Evaluated Tokens | Multi-Token Clusters | `R^2_raw` | **`R^2_adj`** | `intra_cos` | `inter_cos` | **`delta_cos`** | Auto-Gate (`tau=0.30`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| **`embed_tokens` (Overall)** | `200,630` | `35,068` | `0.3339` | **`0.1928`** | `0.3247` | `0.0442` | **`+0.2806`** | `Reg-B` (Centroids OFF) |
| `embed_tokens` — `English_Latin_Prose` | `78,771` | `18,508` | `0.4510` | `0.2824` | `0.3532` | `0.0481` | `+0.3052` | Below `0.30` |
| `embed_tokens` — `European_Cyrillic_Indic_Other` | `27,272` | `7,831` | `0.4688` | `0.2548` | `0.3386` | `0.0499` | `+0.2887` | Below `0.30` |
| `embed_tokens` — `Arabic_Semitic` | `6,727` | `1,920` | `0.4272` | `0.1985` | `0.3030` | `0.0728` | `+0.2302` | Below `0.30` |
| `embed_tokens` — `Code_Identifiers_Ops` | `18,644` | `2,981` | `0.2896` | `0.1544` | `0.2346` | `0.0661` | `+0.1685` | Below `0.30` |
| `embed_tokens` — `CJK_EastAsian` | `64,051` | `3,604` | `0.1670` | `0.1174` | `0.2348` | `0.0857` | `+0.1491` | Below `0.30` |
| **`layers.1.ple` Bigram Head-0** *(WT2 `4,096` tok)* | `3,525` | `432` | `0.3285` | **`0.2350`** | `0.3805` | `0.0949` | **`+0.2857`** | `Reg-B` (`Math_LaTeX = 0.4877`) |
| **`layers.1.ple` Trigram Head-8** *(WT2 `4,096` tok)* | `3,525` | `432` | `0.1951` | **`0.0830`** | `0.2301` | `0.0746` | **`+0.1555`** | `Reg-B` (Centroids OFF) |

---

## **4. Dataset Files & Schema**

| File | Description | Format |
| :--- | :--- | :--- |
| `data/qwen4_linguistic_clusters.parquet` | Complete `248,320`-row cluster & `TokenPage` bijection table (`14` columns, `zstd` Parquet) | Apache Parquet |
| `data/qwen4_cluster_summary.json` | Machine-readable real-vocab summary & Arabic *rasm* homography audit | JSON |
| `data/qwen4_slqw4ple_layout.json` | Exact integer `SLQW4PLE` 64-bit ABI, 128-B header, shifted `D4` 256-ball, & `B2 Pro` `8 GiB` budget ledger | JSON |
| `data/real_qwen4_ple_diagnosis.json` | Live cloud-Hardware Diagnosis of all `160,003,584` real `Qwen/Qwen4-35B-A3B@849378c8` `layers.1.ple` rows, `16`-head spectrum, `embed_tokens` & PLE cluster coherence, and `G0..G4` SQNR | JSON |
| `scripts/build_qwen4_clusters.py` | Standalone deterministic script regenerating the Parquet & JSON files from `tokenizer.json` | Python 3 |
| `scripts/diagnose_real_qwen4_ple.py` | Standalone streaming GPU diagnostic for real `Qwen/Qwen4-35B-A3B` `embed_tokens` + `layers.1.ple` weights | Python 3 |
| `LICENSE` / `NOTICE` / `SHA256SUMS` | Apache-2.0 license, upstream attributions, and full SHA-256 manifest | Text |

### Parquet Columns (`data/qwen4_linguistic_clusters.parquet`)

- `token_id` (`int32`): Exact `Qwen/Qwen4-35B-A3B` vocabulary ID (`0..248319`)
- `token_kind` (`string`): `"base_bpe"` (`248,044`), `"added"` (`33`), or `"reserved"` (`243`)
- `byte_length` (`int32`): Decoded UTF-8/raw byte length (`-1` for reserved slots)
- `is_valid_utf8` (`bool`): Whether raw BPE bytes decode cleanly as UTF-8
- `codepage_id` (`int8`) & `codepage` (`string`): Mutually exclusive `TokenPage` code-page (`0..6`)
- `cluster_key` (`string`), `cluster_id` (`int32`), `cluster_size` (`int32`), `is_multi_token_cluster` (`bool`): Deterministic morphological/script cluster assignment (`82,758` clusters; `35,068` multi-token)
- `arabic_pointed_rasm` (`string`) & `arabic_dotless_rasm` (`string`): Pointed vs. dotless Arabic *rasm* skeletons (reproduces the `22.80%` dotless collision measurement directly from the table)
- `l2_pure_slot` (`int32`) & `l2_plus_bpe_slot` (`int32`): Verified exact bijective virtual-page slot permutations over `0..248,319`

---

## **5. Getting Started & Offline Reproduction**

Download the full repository and verify `SHA256SUMS`:

```bash
hf download ahrazzle/Qwen4-Linguistic-Tokenpage-PLE-mlabs --repo-type dataset --local-dir ./Qwen4-Linguistic-Tokenpage-PLE-mlabs
cd ./Qwen4-Linguistic-Tokenpage-PLE-mlabs
sha256sum -c SHA256SUMS
```

Load directly in Python with `datasets` or `pyarrow`:

```python
from datasets import load_dataset

ds = load_dataset("ahrazzle/Qwen4-Linguistic-Tokenpage-PLE-mlabs", split="train")
print(len(ds), ds.column_names)
```

Regenerate from a local `Qwen/Qwen4-35B-A3B` `tokenizer.json` or run the live PLE diagnostic on cloud GPU:

```bash
# Self-test cluster builder (zero external files)
python3 -I -B scripts/build_qwen4_clusters.py --self-test

# Rebuild all 248,320 rows deterministically from local Qwen4 tokenizer.json
python3 -I -B scripts/build_qwen4_clusters.py \
  --tokenizer /path/to/Qwen4-35B-A3B/tokenizer.json \
  --out-dir ./rebuilt_data

# Run CPU-only Regime A / Regime B mock selftest of the live PLE diagnostic
python3 -I -B scripts/diagnose_real_qwen4_ple.py --mock-selftest

# Run live ~60-150s streaming diagnostic on real Qwen/Qwen4-35B-A3B safetensors
python3 -I -B scripts/diagnose_real_qwen4_ple.py \
  --model-dir /path/to/Qwen4-35B-A3B \
  --clusters ./data/qwen4_linguistic_clusters.parquet \
  --out-json ./real_qwen4_ple_diagnostic.json
```

---

## **6. Custom Infrastructure Stack & Public Source Repositories**

| Component | Role | Public Repository |
| :--- | :--- | :--- |
| **TokenPage** | Code-page taxonomy, `tokenpage_ple` package, `SLQW4PLE` ABI & live diagnostic | [`Moissanite-Labs/tokenpage`](https://github.com/Moissanite-Labs/tokenpage) |
| **Moissanite Qwen** | `.slqw v4` packer/runtime (`SLQW4PLE` + `Q5` QSA Indexer + `B2 Pro` Brev builder) | [`Moissanite-Labs/qwen`](https://github.com/Moissanite-Labs/qwen) |
| **Bayt al-Hikma** | Arabic *rasm* normalization, morphological stemming & homography residual theory | [`Foundation-0/bayt-al-hikma`](https://github.com/Foundation-0/bayt-al-hikma) |
| **NullModem** | Shared latent anchor-plus-residual memory model & gauge-invariant preconditioning | [`Moissanite-Labs/nullmodem`](https://github.com/Moissanite-Labs/nullmodem) |
| **Aletheia** | Isolated execution parity & safety/hygiene audit harness | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |

---

## **7. Usage, Scope & License**

- **License:** Apache-2.0 (see `LICENSE` and `NOTICE`), inheriting upstream `Qwen/Qwen4-35B-A3B` (Apache-2.0) and attributing `Foundation-0/bayt-al-hikma` (Apache-2.0), `Moissanite-Labs/tokenpage` (MIT), and `Moissanite-Labs/nullmodem` (MIT).
- **Honest Scope:** No pretrained `Qwen4` weight tensors are distributed in this dataset repository; `data/real_qwen4_ple_diagnosis.json` reports compact statistical diagnostics computed directly from real `Qwen/Qwen4-35B-A3B@849378c8` weights on cloud GPU, explicitly separated from tokenizer-only measurements and synthetic control benchmarks.

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen4tokgroup,
  title={Qwen4-35B-A3B Linguistic TokenPage and SLQW4PLE Layout Map},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/datasets/ahrazzle/Qwen4-Linguistic-Tokenpage-PLE-mlabs}}
}
```
