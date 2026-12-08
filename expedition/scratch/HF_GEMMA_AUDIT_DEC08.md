# Live Hugging Face Model Audit & Siliquant Alignment (`2026-12-08`)

## Executive Summary (`<= 30L`)
- **Live Repo Discovered:** [`ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw`](https://huggingface.co/ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw) @ commit `a593754e07e63ceead5a8af834d8be2a1d89b78b` (created `2026-12-08T16:02:14Z`, modified `17:31:42Z`, `private=False`, `gated=False`, `trackDownloads=True`, `15` files, `0` downloads, `0` discussions). Zero weight files downloaded (`K-06` compliant; GGUF v3 header verified via `16 MiB` Range read).
- **Overall `SOP-13` / Technical Verdict:** **`FAIL — DO NOT PROMOTE AS-IS`** (`4` Critical technical/integrity blockers + `3` High methodology/provenance defects + `4` Medium `SOP-13` gaps). **Zero** secret, host-path, or internal expedition-ID leaks were found in the HF repo itself (good!), and the `49.09 GiB` GGUF LFS OID (`1a20138f...`) matches `SHA256SUMS`.
- **4 Critical Blockers Proven Directly From Binary GGUF Header + `run.py@7868b979` + `ggml-org/llama.cpp@7fe450e19`:**
  1. **`[CRIT-1]` False "packed BG128 / 434 F16 attention matrices / siliquant llama.cpp fork" claims:** Binary GGUF v3 header proves the `52,706,436,192 B` (`49.09 GiB`) file contains **ZERO packed BG128 tensors**. All `434` quantized linear matrices (**`248` attention = `7.63 GiB` + `186` FFN/MLP = `40.05 GiB`** = `25,598,361,600` weights) are **dequantized and stored as standard `F16`**, plus `1` `Q8_0` `token_embd.weight` (`1.39 GiB`) and `373` `F32` norms (`5.17 MiB`). Commit `7fe450e19` is **vanilla upstream `ggml-org/llama.cpp` v0.5.0 (PR `#29333`)** — no `siliquant` `llama.cpp` fork exists! The file runs out of the box in standard `llama.cpp`, and a true bit-packed `4.5018` bpw binary would be `~14.82 GiB` (`3.31x` smaller).
  2. **`[CRIT-2]` False "Hadamard pre-rotation" / `block-hadamard` claim:** In `run.py:315-360, 673-694`, lowercase `h` in `hA16BG128`/`hEBG128`/`hZBG128` means **quarter-power (`p=0.25`) diagonal imatrix column scaling**, NOT Hadamard rotation (`HBG` only; `group_hamming_ball_round` performs zero Hadamard transforms).
  3. **`[CRIT-3]` Wrong parameter definition (`"560 weights per ball"`, `"block gauge 128"`):** `BG128` = `n = 128` weights per ball; `b560` = `560` **code bits** per 128-weight ball (`560/128 = 4.375` code bpw + `16/128 = 0.125` scale bpw + `0.0018` overhead = `4.5018` modeled bpw).
  4. **`[CRIT-4]` `sha256sum -c SHA256SUMS` FAILS out of the box:** `SHA256SUMS:1` hashes `.gitattributes` as `4cf00e98...` vs. live `d00c84a7...` (HF Hub normalized `.gitattributes`; `SOP-13` excludes dotfiles from `SHA256SUMS`).
- **3 High Methodology/Provenance Defects:** (5) Card omits de-biased matched-`ngl 4` control `file:Q4_K_M-imat@16` (`0.031029 ± 0.001252`, true gain **`-9.47 SE` / `-42.40%`** vs. raw `-11.87 SE`), and mislabels 3 of 4 table rows as `--ngl 4` (actual: `20`, `8`, `8`, `4`); (6) Undisclosed stale GGUF KV metadata inherited from Unsloth (`general.quantized_by="Unsloth"`, `general.file_type=7` (`Q8_0`), `quantize.imatrix.file=".../imatrix_unsloth.dat"`); (7) Rebuilt artifact not re-scored (`llama_decode ret = -3` Metal OOM) AND sweep `results.jsonl` lacked `file_sha256` on ball arms (bug fixed in PR `#144`).
- **4 Medium `SOP-13` Gaps:** (8) YAML `license: other` + dead redirect `gemma_3_license -> gemma.ai/` (upstream `google/gemma-3-27b-it` uses `license: gemma` + `https://ai.google.dev/gemma/terms`); (9) `vocab_size` mismatch (`262144` in README vs. `262208` in `config.json` & `token_embd.weight`) + undisclosed text-only GGUF vs. `vision_config`; (10) Missing mandatory `SOP-13` `### Energy Efficiency & Power Profile` + verbatim disclaimer; (11) Model duplicated in BOTH `Best in Class (Custom Stack)` AND `Best in Class (Standard Stack)` with `note=None` (belongs in **Standard Stack** because it runs on vanilla `llama.cpp`!).
- **Siliquant PR `#143` (`cdf1884e8b3c`, `6/6` CI) & `#144` (`7a6c8b61b44b`, `7/7` CI):** Both `OPEN`, `MERGEABLE`, `CLEAN`, `0` reviews. PR `#143` now has the HF link in Comment 3 (`#issuecomment-7525511485`) and `experimenter-m1.md:543-593`, **but propagates `[CRIT-1]`** (`siliquant llama.cpp fork`, `434 F16 attention matrices`), introduces **`2` macOS host-path leaks** (`L555, L576`, `1e-rebuild-out` user-home literal), and retains 3 earlier doc/math errors (`L118`, `L360-361`, `L273/412/512`).
- **Staged Ready-to-Push Candidate Card:** `$HOME/Projects/expedition/scratch/HF_GEMMA_CARD_PROPOSED.md` (`apros` + `SOP-13` compliant; **zero** unapproved HF/GitHub writes performed).

---

## 1. Discovery & Full Live HF Inventory (`2026-12-08`)

Queried `ahrazzle`, `Moissanite-Labs`, `M-Labs`, and `Foundation-0` on Hugging Face Hub (`huggingface_hub` `HfApi`), local `$HOME/hf-releases/` (no local staging folder for this model — built/uploaded from the macOS M1 Max host), and `Moissanite-Labs/siliquant` PRs `#143`/`#144` + issue `#58`.

### 1.1 Live Model Metadata
| Field | Verified Live Value |
| :--- | :--- |
| **Repo ID** | `ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw` |
| **HEAD Commit SHA** | `a593754e07e63ceead5a8af834d8be2a1d89b78b` (`7` commits total, `16:02:14Z` -> `17:31:42Z`) |
| **Visibility / Gated** | `private: false`, `gated: false`, `disabled: false` |
| **Hub Download Tracking** | `trackDownloads: true` (confirmed via live HTML + root `config.json` in `siblings`, `0` downloads so far) |
| **Library / Pipeline** | `library_name: gguf`, `pipeline_tag: text-generation` |
| **Hub Auto-Tags** | `gguf`, `gemma3`, `siliquant`, `aletheia`, `lattice-quantization`, `a16-lattice`, `extended-hamming`, `block-hadamard` *(FALSE)*, `quantization`, `text-generation`, `conversational`, `en`, `multilingual`, `base_model:google/gemma-3-27b-it`, `base_model:quantized:google/gemma-3-27b-it`, `license:other`, `endpoints_compatible`, `region:us`, `imatrix` *(triggered by inherited Unsloth KV!)* |
| **Live Collections** | Listed in **BOTH** `ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008` (`mod 17:30:25Z`, `note=None`) **AND** `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768` (`mod 17:29:25Z`, `note=None`) |
| **Discussions / PRs** | `0` open/closed |

### 1.2 Live HF Commit History
1. `0fc21c8cd245` (`16:02:14Z`) — `initial commit`
2. `abd2a36b83e1` (`16:02:31Z`) — `Upload folder using huggingface_hub`
3. `928f276c375b` (`17:02:57Z`) — `Upload gemma-3-27b-it-hA16BG128-b560s16.gguf with huggingface_hub`
4. `ebcf9612578b` (`17:28:52Z`) — `Upload README.md with huggingface_hub`
5. `d7966fc5c56d` (`17:28:54Z`) — `Upload SHA256SUMS with huggingface_hub`
6. `98a853e1a2ee` (`17:31:39Z`) — `Upload README.md with huggingface_hub`
7. `a593754e07e6` (`17:31:42Z`) — `Upload SHA256SUMS with huggingface_hub` *(HEAD)*

### 1.3 Complete File Tree, Sizes, LFS OIDs & `SHA256SUMS` Audit (`15` Files)
| File | Size (B) | Storage | Live SHA-256 (Local / LFS OID) | `SHA256SUMS` Status |
| :--- | ---: | :---: | :--- | :---: |
| `.gitattributes` | `94` | Git | `d00c84a70eb1ea38...c340c5` | **`FAIL`** (pins `4cf00e98...`) |
| `LICENSE` | `8,431` | Git | `3e2c24001f9ef57b...bdd132` | `PASS` |
| `NOTICE_UPSTREAM_LICENSE.txt` | `605` | Git | `72e3bf4897b7263e...c57975` | `PASS` |
| `README.md` | `6,177` | Git | `6a59f9a76d13456b...a0364c` | `PASS` |
| `SHA256SUMS` | `1,204` | Git | *(manifest itself)* | n/a |
| `added_tokens.json` | `35` | Git | `50b2f405ba56a26d...21ba946` | `PASS` |
| `chat_template.jinja` | `1,532` | Git | `7de1c58e208eda46...8dd3c4` | `PASS` |
| `config.json` | `1,661` | Git | `a7d75383e1089a27...ac17f5` | `PASS` |
| `gemma-3-27b-it-hA16BG128-b560s16.gguf` | `52,706,436,192` | LFS | `1a20138f82a47dc1...5121fb` | `PASS` (LFS OID verified) |
| `generation_config.json` | `210` | Git | `031fdd1faee68cf7...2f7b5c` | `PASS` |
| `preprocessor_config.json` | `570` | Git | `f688d6bb20c50176...cc918d` | `PASS` |
| `processor_config.json` | `70` | Git | `3ffd5f11778dc73e...fbaa53` | `PASS` |
| `special_tokens_map.json` | `670` | Git | `45a857d8a2495d0b...65f05` | `PASS` |
| `tokenizer.json` | `33,384,568` | LFS | `4667f2089529e8e7...ad795` | `PASS` (LFS OID verified) |
| `tokenizer_config.json` | `1,158,492` | Git | `8925eabb556c1897...706f9c` | `PASS` |

### 1.4 Direct Binary GGUF v3 Header Parse (`16 MiB` HTTP Range Read, Zero Weights Downloaded)
- **Header:** `GGUF v3`, `n_tensors = 808`, `n_kv = 40`, KV ends at `6,514,800 B`, tensor directory ends at `6,562,889 B`.
- **Exact Tensor Inventory (`27,009,346,304` total params — exact `0`-param match to HF `gguf.total`):**
  - **`434` `F16` tensors** = **ALL 62 layers × 7 quantized linear matrices**:
    - `248` attention tensors (`62 × {attn_q [5376,4096], attn_k [5376,2048], attn_v [5376,2048], attn_output [4096,5376]}`) = `4,095,737,856` params = **`8,191,475,712 B` (`7.63 GiB`)**.
    - `186` FFN/MLP tensors (`62 × {ffn_gate [5376,21504], ffn_up [5376,21504], ffn_down [21504,5376]}`) = `21,502,623,744` params = **`43,005,247,488 B` (`40.05 GiB`)**.
    - Subtotal active quantized weights = `25,598,361,600` params = **`51,196,723,200 B` (`47.68 GiB`)** (identical byte layout to `file:Q4_K_M-imat@16` FP16 surrogate!).
  - **`1` `Q8_0` tensor** = `token_embd.weight` (`[5376, 262208]`) = `1,409,630,208` params = **`1,497,732,096 B` (`1.39 GiB`)**.
  - **`373` `F32` tensors** = 1D RMSNorm vectors (`62 × 6` layer norms + `1 × output_norm.weight`) = `1,354,496` params = **`5,417,984 B` (`5.17 MiB`)**.
  - **Theoretical bit-packed size at `4.5018` bpw:** `13.42 GiB` active + `1.39 GiB` `Q8_0` embeddings + `5.17 MiB` `F32` norms ≈ **`14.82 GiB`** (`3.31x` smaller than the uploaded `49.09 GiB` F16 surrogate!).
- **Inherited Stale KV Keys (copied verbatim from `unsloth/gemma-3-27b-it-Q8_0.gguf`):**
  - `general.quantized_by = "Unsloth"`, `general.repo_url = "https://huggingface.co/unsloth"`
  - `general.file_type = 7` (`MOSTLY_Q8_0`, NOT `F16`!)
  - `quantize.imatrix.file = "gemma-3-27b-it-GGUF/imatrix_unsloth.dat"`, `quantize.imatrix.dataset = "unsloth_calibration_gemma-3-27b-it.txt"`, `quantize.imatrix.entries_count = 156` *(this is why HF Hub auto-added the `imatrix` tag and shows `imatrix_unsloth.dat` in `info.gguf` — even though Siliquant used WikiText imatrix `c8c8bdfa...`!)*

---

## 2. Exact Ground-Truth Technical & Metric Parity Audit (`Law 3` & `Law 4`)

Every claim in live `README.md` (`6a59f9a7...`) checked directly against `results.jsonl` (`47dfb1e3b98dbeb3bc1a0e3d4a863355f1bdf2f626e9a4dd96b8ffe9a51f64`, `26/26` rows), `run.py@7868b979`, live GGUF header, and `ggml-org/llama.cpp@7fe450e19`:

| Claim / Field | Live HF `README.md` | Verified Ground Truth | Verdict |
| :--- | :--- | :--- | :---: |
| **Algorithm (`h` prefix)** | `"Hadamard pre-rotation"`, `"Hadamard-rotated A_16 ball"`, `"beats both Hadamard ball arms"`, tag `block-hadamard` (`L19,40,45,53`) | **`FALSE`:** `h` = quarter-power (`p=0.25`) diagonal imatrix column scaling (`run.py:676,683`). `group_hamming_ball_round` (`run.py:315-360`) has **zero** Hadamard rotation (`HBG` only). | **`FAIL [CRIT-2]`** |
| **Ball spec (`BG128:b560s16`)** | `"128-wide blocks (560 weights per ball, 16-bit scales)"`, `"block gauge 128, 560 weights per ball"` (`L40,53`) | **`FALSE`:** `BG128` = `n=128` **weights per ball**; `b560` = `560` **code bits per ball** (`560/128 = 4.375` code bpw + `16/128 = 0.125` scale bpw + `0.0018` overhead = `4.5018` modeled bpw). | **`FAIL [CRIT-3]`** |
| **File format & size cause** | `"25.6B block weights are packed ... Attention matrices stay at 16 bits and the remaining tensors at 32 bits, so the file is 52.7 GB"` (`L40,42`); `"434 F16 attention matrices"` (`L54`) | **`FALSE`:** Zero packed BG128 blocks. All `434` quantized linear matrices (**`248` attn = `7.63 GiB` + `186` FFN = `40.05 GiB`**) are stored **unpacked as `F16`** (`47.68 GiB` total) + `1` `Q8_0` embedding (`1.39 GiB`) + `373` `F32` norms (`5.17 MiB`) = `49.09 GiB`. | **`FAIL [CRIT-1]`** |
| **Required runtime** | `"Run the GGUF with the siliquant llama.cpp fork (build 11146, commit 7fe450e19), which reads the BG128 block format"` (`L82`) | **`FALSE`:** `7fe450e19305` is **vanilla upstream `ggml-org/llama.cpp` v0.5.0 (PR `#29333`)**. No `siliquant` `llama.cpp` fork exists in `Moissanite-Labs`; standard `llama.cpp` reads `F16`/`F32`/`Q8_0` directly. | **`FAIL [CRIT-1]`** |
| **Vocab size / Modality** | `"62 layers, 262144 vocab"` (`L52`) | `config.json:42` & GGUF `token_embd.weight` = **`262208`** (`262144` + `64` extra tokens). GGUF is text-only despite `vision_config` in `config.json`. | **`FAIL [MED-9]`** |
| **`hA16BG128:b560s16` bpw** | `4.5018` (`L40,44,68`) | `4.501768526...` (`results.jsonl` rows 25-26) | **`PASS`** |
| **`hA16BG128` WikiText KL** | `0.017873 ± 0.000603` (`L44,68`) | `0.017873 ± 0.000603` (PPL `7.3964`, `top1 = 94.833%`, `ngl = 4`) | **`PASS`** |
| **`hA16BG128` Python KL** | `0.012369 ± 0.001602` (`L44,68`) | `0.012369 ± 0.001602` (PPL `3.8432`, `top1 = 97.199%`, `ngl = 4`) | **`PASS`** |
| **`hA16BG128` Mean W-err** | `-23.45 dB` (`L70`) | `-23.4508 dB` mean (`-20.4949 dB` pooled; `ffn_gate=-23.09`, `ffn_up=-23.36`, `attn_output=-25.12`) | **`PASS`** |
| **Comparison vs. stock** | `"11.87 combined SE below stock"` (`L44,70`), omits `@16` control | Exact vs. **raw** `ngl 20` `file:Q4_K_M-imat` (`-11.8691 SE`, `-48.32%`), **BUT omits matched-`ngl 4` de-biased control `file:Q4_K_M-imat@16` (`0.031029 ± 0.001252`)**, where true de-biased gain is **`-9.4672 SE` (`-42.40%`)** on WikiText and `-1.1187 SE` (`-14.95%`) on Python. | **`PARTIAL [HIGH-5]`** |
| **Benchmark table `--ngl`** | `"measured on a 64 GB M1 Max at --ngl 4"` (`L61`) | **Wrong for 3/4 rows:** `file:Q4_K_M-imat` ran at `--ngl 20`, `hZBG128`/`hEBG128` at `--ngl 8`, only `hA16BG128` (and omitted `@16`) at `--ngl 4`. | **`FAIL [HIGH-5]`** |
| **Other arms' KL numbers** | `Q4_K_M-imat`, `hZBG128`, `hEBG128` (`L65-67`) | All 6 KL ± SE pairs and bpw values match `results.jsonl` to all 6 decimal places! | **`PASS`** |
| **`"no unintended tensor changes"`** | Claimed for `"All 26 rows"` (`L70`) | `imatrix_fallback_count == 0` verified `26/26`; `other_tensors_that_differ == []` logged on only `12/26` (`file:`/`@16` rows), absent on `14/26` ball-arm rows (copied verbatim by construction; fixed in PR `#144`). | **`PARTIAL [HIGH-7]`** |
| **Source / Imatrix / Results SHAs** | `4f8cb992...`, `c8c8bdfa...`, `47dfb1e3...`, `1a20138f...` (`L55-56,92-94`) | Every single 64-hex SHA-256 verified bit-exact against `PREREG-1E.md`, `results.jsonl`, and HF LFS OID. | **`PASS`** |

---

## 3. `SOP-13` (`aletheia-hf-publish`) + `SOP-24` (`apros`) Release Audit

| Gate / Criterion | Status | Verified Detail |
| :--- | :---: | :--- |
| **`GATE_ROOT_CONFIG` & `trackDownloads`** | **`PASS`** | Valid root `config.json` (`model_type="gemma3"`, `architectures=["Gemma3ForConditionalGeneration"]`), live `trackDownloads: true`, no missing-tracking banner. *(Minor: retains `vision_config` despite text-only GGUF.)* |
| **`GATE_LICENSE` & Upstream Notice** | **`PARTIAL`** | `LICENSE` (8,431 B full Gemma Terms of Use) & `NOTICE_UPSTREAM_LICENSE.txt` (605 B) bundled and accurate; `base_model: [google/gemma-3-27b-it]` declared. **Defects:** YAML uses `license: other` (missing `license_name`) instead of HF's native `license: gemma` (used by `google/gemma-3-27b-it` & `unsloth/gemma-3-27b-it-GGUF`), and `license_link` (`.../gemma_3_license`) 301-redirects to generic `https://gemma.ai/` instead of `https://ai.google.dev/gemma/terms` (`-> gemma.ai/resources/terms/`). |
| **`GATE_README_FETCH`** | **`PASS`** | Getting Started uses full-repo `hf download ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw --local-dir ./gemma3-27b-siliquant`. |
| **`GATE_NO_PYCACHE`** | **`PASS`** | Zero `.pyc` / `__pycache__` files in repo tree. |
| **`GATE_LEAK_SCAN` (Secrets / Host Paths)** | **`PASS`** | `0` hits across all 14 non-GGUF repo files (no Unix/macOS home-path literals, tokens, or API keys). |
| **`GATE_INTERNAL_IDS` & Vendor Leaks** | **`PASS`** | `0` hits for `Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#3xxx-#5xxx`, worker/vendor names across all 14 non-GGUF files. *(Minor clarity: `"amendment 6"` in `README.md:61,95` is unexplained sweep shorthand.)* |
| **`GATE_SHA256SUMS` & Completeness** | **`FAIL`** | `sha256sum -c SHA256SUMS` **fails immediately on `.gitattributes`** (`4cf00e98...` vs. live `d00c84a7...`). All other 13 files match. Remove `.gitattributes` from `SHA256SUMS` per `publish_hf_artifact.sh:584` and re-hash `README.md` atomically. |
| **Energy Efficiency & Power Profile (`SOP-13 §3.4`)** | **`FAIL`** | Mandatory `### Energy Efficiency & Power Profile` subsection, `UNCONTROLLED_LAPTOP_NOT_CLAIMED` label, explicit `Not recorded` fields, and verbatim disclaimer (*"Energy readings are not guaranteed to be consistent..."*) are **completely absent**. |
| **Verification Receipt & Stack Table** | **`FAIL`** | Missing machine-readable JSON receipt (`verification_receipt.json`) and `Custom Infrastructure Stack & Source Repositories` table linking verified public GitHub repos (`siliquant`, `llama.cpp`). |
| **Collection Placement & Notes** | **`FAIL`** | Duplicated in BOTH `Best in Class (Custom Stack)` AND `Best in Class (Standard Stack)`, both with `note=None`; card links stale renamed slug `siliquant-flagships-6b09fd34...`. Because the GGUF runs on vanilla `llama.cpp`, keep it in **Standard Stack** (remove from Custom Stack) and add a concise note. |
| **`SOP-24` (`apros`) Prose Check** | **`PARTIAL`** | Concise, zero hype/AI slop, honest about rebuild OOM caveat. **Needs revision:** factual misstatements (`[CRIT-1..3]`), stock opening sentence (`"is an independent post-training quantized release of..."`), unexplained `"amendment 6"`, and missing upfront format warning before downloaders pull `49.09 GiB`. All addressed in `HF_GEMMA_CARD_PROPOSED.md`. |

---

## 4. `Moissanite-Labs/siliquant` PR `#143` & PR `#144` Live Status (`2026-12-08T17:45Z`)

### 4.1 PR `#143` (`exp/gemma-27b-1e` @ `cdf1884e8b3c`)
- **State:** `OPEN`, non-draft, `MERGEABLE` (`CLEAN`), `+659/-7` across `7` files, `0` reviews, `3` comments, `6/6` CI GREEN (still lacks `test_run.py`/`test_analyze.py`/`checks/*` workflow — covered by PR `#144`).
- **New commits since `04f6a1e8`:**
  - `ab07d1edbdc2` (`15:03:31Z`): `26/26` rows complete (`hA16BG128:b560s16` landed, confirming zero-coset prediction: `wdb=-23.45 dB`, WikiText KL `0.017873 ± 0.000603`).
  - `8a2bfac4127d` (`15:05:29Z`): Fixed `1.98 -> 1.99` SE rounding for `Q4_K_M-imat@16` vs `Q4_K_M-imat`.
  - `cdf1884e8b3c` (`17:37:11Z`): Added HF publication log to `notes/experimenter-m1-15b0964-2026-11-24.md:543-593` and posted Comment 3 (`#issuecomment-7525511485`) linking the live HF repo.
- **Defects Remaining on PR `#143` (`cdf1884e8b3c`) — Needs 1 Cleanup Commit + Comment 3 Correction:**
  1. **Propagated `[CRIT-1]` errors:** `experimenter-m1.md:570-571` & Comment 3 claim the GGUF needs a `"siliquant llama.cpp fork"` for `"BG128 format"`, and `experimenter-m1.md:581` repeats `"434 F16 attention matrices"` (actual: `248` attn + `186` FFN = `434` F16 matrices, standard upstream `llama.cpp`).
  2. **2 macOS host-path leaks in public GitHub:** `experimenter-m1.md:555` (`<mac-home>/work/1e-rebuild-out/hf-upload.log`) and `L576` (`<mac-home>/work/1e-rebuild-out`) expose the raw macOS `/Users/<user>` home prefix.
  3. **3 earlier doc/math defects still unfixed:** `experimenter-m1.md:360-361` (`7.536`/`3.864` vs. actual JSONL `7.4886`/`3.8841`), `L118` (`PPL(base) ≈ 7.97` vs. actual `7.2990`), and `L273,412,512` + `PREREG-1E.md:148` (`file:Q4_0@16` vs `Q4_0` tilt `0.29` SE instead of exact `0.207` combined SE).
  4. **PR body de-biasing:** Empty backtick slots were fixed in the new PR body, **but** the body still reports only raw `13.52%`/`14.58%` (`-11.87 SE`) without noting matched `@16` (`11.81%`/`12.95%`, `-9.47 SE`) and claims `"no other_tensors_that_differ violations"` without noting the 14 ball-arm rows omit the field.

### 4.2 PR `#144` (`fix/1e-ball-invariant-wishart-ci` @ `7a6c8b61b44b`)
- **State:** `OPEN`, non-draft, `MERGEABLE` (`CLEAN`), `+463/-41` across `5` files, `0` comments, `0` reviews, **`7/7` CI GREEN** (including `Gemma Ball Tests & Repo Checks (3x -I -B)`).
- **Alignment:** Directly resolves the `run.py` ball-arm `file_sha256` + `other_tensors_that_differ` omission that prevented hash-proving bit-identity between the sweep temp and the uploaded HF rebuild, plus Wishart `--imatrix-ridge` for `hEBG128` and 27B log-linear `analyze.py`. No live HF link is required on `#144` (tooling PR); ready for review/merge alongside `#143`.

---

## 5. Staged Candidate Card & PI Action Plan (`0` Unapproved Pushes Made)

### 5.1 Summary of Changes in `$HOME/Projects/expedition/scratch/HF_GEMMA_CARD_PROPOSED.md`
- **Frontmatter:** `license: gemma`, `license_link: https://ai.google.dev/gemma/terms`; removed false `block-hadamard` tag, added `imatrix-preconditioned`.
- **Upfront Format Notice & `apros` Rewrite:** Explicitly identifies the `49.09 GiB` file as a dequantized FP16 evaluation GGUF (`~14.82 GiB` if bit-packed) runnable in vanilla upstream `llama.cpp`; opens directly with the 27B $A_{16}$ vs. $E_8$ zero-coset result in composed Raz research prose.
- **Algorithm & Tensor Layout Corrections:** Replaces false Hadamard / `"560 weights per ball"` / `"434 F16 attention matrices"` / `"siliquant llama.cpp fork"` statements with exact `run.py` + binary GGUF v3 facts (`p=0.25` diagonal imatrix, `128` weights/ball, `560` code bits/ball, `248` attn + `186` FFN `F16` + `1` `Q8_0` + `373` `F32`, `vocab_size=262208`, upstream `ggml-org/llama.cpp@7fe450e19`).
- **Benchmarks & Provenance:** Adds de-biased matched-`ngl 4` control `file:Q4_K_M-imat@16` (`-9.47 SE` / `-42.40%`), per-row `--ngl` column, collapsible 7-kind weight-error table, mandatory `SOP-13` `### Energy Efficiency & Power Profile` with verbatim disclaimer, inherited Unsloth GGUF KV disclosure, text-only disclosure, rebuild `file_sha256` caveat, and public GitHub stack table.

### 5.2 Recommended PI Approval Actions (1-Line Sign-Off Ready)
1. **Push fixed `README.md` + corrected `SHA256SUMS` (dropping `.gitattributes` and updating `README.md` hash) to `ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw`** (and optionally fix `NOTICE_UPSTREAM_LICENSE.txt:4` `gemma_3_license -> terms`).
2. **Clean up HF collections:** Remove the model from `best-in-class-custom-stack-6b09fd348ec8b911eb469008` (since it uses vanilla `llama.cpp`), keep it in `best-in-class-standard-stack-6b060e6988afd65942cd7768`, and add a collection note (e.g., `Gemma-3-27B-it hA16BG128:b560s16 (4.5018 modeled bpw, 49.09 GiB F16 eval GGUF for vanilla llama.cpp): Wiki KL 0.0179 (-9.47 SE vs @16)`).
3. **Follow up on `siliquant#143`:** Fix `experimenter-m1.md` (`[CRIT-1]` fork/attention text, `2` macOS home-path leaks at `L555/L576`, `3` doc/math typos) and post a short correction below Comment 3.
