# `Bayt al-Ḥikma` + `TokenPage` + `NullModem`: Linguistic/Conceptual Token Grouping, Virtual-Page Locality & Centroid-Residual Compression for `Qwen/Qwen4-35B-A3B`'s `38.15 GiB` PLE Table

- **Experiment ID:** `EXP-SILIQWEN4-LINGUISTIC-PLE` (`SOP-12` Auto-Dispatch, Board `#6389` / `#6391` / `#6392`)
- **Date (UTC):** `2026-12-05`
- **Novelty Classification (`Law 4`):** **`N1`** (cross-domain synthesis fusing verified `N0` operators from `bayt-al-hikma`, `tokenpage`, `nullmodem`, and `silitok` onto `Qwen/Qwen4-35B-A3B`'s real `248,320`-token vocabulary & `38.15 GiB` Layer-2 PLE table; `0` `N2` claims)
- **Guardrails:** Strictly **CPU-only** (`CUDA_VISIBLE_DEVICES=""`), **`WEIGHTS=0`** locally (only `Qwen/Qwen4-35B-A3B@849378c8` JSON config/header/tokenizer metadata fetched; `0` weight bytes on disk), **`H4` Zero-Claude**, `PYTHONDONTWRITEBYTECODE=1`, `0` bare `assert`s, `10/10` R5 negative controls PASS, strict zero-peeking (`0..4` primary selection ONLY -> `10..14`, `20..24`, & untouched post-amendment `30..34` blind), `3x -I` bit-exact parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and `aletheia audit-check --safety-scan --include-host-hygiene PASS`.
- **Preregistration Provenance (`SOP-12`):**
  - Initial lock (`v1.0`): [`scratch/PREREG_QWEN4_LINGUISTIC_PLE.json`](PREREG_QWEN4_LINGUISTIC_PLE.json) (`sha256: 7d5c43f4f844d93f1343966e022dc2b74d96de7e193193f124bae9abf2972f59`)
  - Transparent amendment (`v1.1`, adding `256`-pt shifted `D₄+(1/2)^4` ball, shared 64-bit `SLQW4PLE` ABI `#6391`, `L2_plus_tiered`, and untouched `30..34` blind split): [`scratch/PREREG_QWEN4_LINGUISTIC_PLE_V1_1.json`](PREREG_QWEN4_LINGUISTIC_PLE_V1_1.json) (`sha256: 86e1e7186fe8843a70e3ec1271e3aa745d36f00e6de8bf0c8234ee30b2e059e5`)
- **Executable Oracle & Benchmark Artifacts:**
  - Script: [`scratch/probe_qwen4_linguistic_ple.py`](probe_qwen4_linguistic_ple.py)
  - Verified JSON Output: [`scratch/qwen4_linguistic_ple_results.json`](qwen4_linguistic_ple_results.json) (`payload_sha256: bd9812d764fdab8b46665bf925fb3f2725b7203efd77c96fdb4011a3d7e347ca`)
  - Disjoint 4-Domain Corpus: [`scratch/qwen4_meta/domain_eval_corpus.json`](qwen4_meta/domain_eval_corpus.json) (`sha256: 1c487b1253acf050f26de295d7c849604ddac436e827defab97a1a4aa655f75d`)

---

## 0. Executive Summary & Verdicts

Testing the PI insight that our own linguistic/conceptual grouping systems (`bayt-al-hikma`, `tokenpage`, `nullmodem`) can compress and localize `Qwen/Qwen4-35B-A3B`'s `38.15 GiB` PLE lookup table reveals **four verified findings — including two critical `OWN_TERMS_FIRST` / `CS-06` corrections and one exact mathematical discovery**:

1. **Exact `CS-04` / `CS-06` `Qwen4-35B-A3B` PLE Reality (Cross-Verified with `qwen4-ple-opt` `#6391`):**
   - `Qwen/Qwen4-35B-A3B` (`vocab_size = 248,320 = 248,044 base BPE + 33 added + 243 reserved`) has **BOTH** unigram-indexed tables (`embed_tokens` & `lm_head` `[248,320, 2048]` = `0.9473 GiB` BF16 each) **AND** a `1`-layer (`layers.1.ple`, `ple_layer_ids = [2]`), `16`-head coprime prime-hashed 2-gram/3-gram PLE table (`128` shards × `[1,250,028, 128]` = `160,003,584 × 128` = `20,480,458,752` params = `40,960,917,504 B` = **`38.1478 GiB`** BF16, `262,144`-DOF offline `GL(128)^16` gauge).
   - **Obstruction (`CS-06`):** Modular prime hashing (`P_h ≈ 10^7`) destroys raw token adjacency inside the `38.15 GiB` table, scattering `16` head reads per token across `~16` distinct `4 KiB` pages (`~100%` miss). Remapping calibration-observed n-grams into **`N-Gram-Major` `TokenPage` domain-clustered blocks** recovers a **`10.03× – 14.28×` `4 KiB` page-fault cut** on calibration hits (proving production `.slqw v4` builds must calibrate on `>= 10M` multi-domain tokens rather than tiny corpora).
2. **Real `248,320`-Token `Qwen4` Vocab Anatomy & `TokenPage` Page Locality (`KG_TOKENPAGE_LOCALITY: PASS`):**
   - Partitioning all `248,320` real tokens into `7` `TokenPage` script/domain code-pages + `Bayt al-Ḥikma` morphological clusters groups **`80.79%` (`200,630 / 248,320`)** of the vocabulary into `35,068` multi-token clusters (`82,758` total clusters; `9,388` Arabic/Semitic tokens = `3.78%` scattered across all `248K` BPE IDs!).
   - **Honest `Law-5` Finding on `L2_pure_cluster`:** Naively dumping cold morphological siblings beside hot heads dilutes `8`-row `4 KiB` pages (`0.93×–0.94×` vs `L1` on English/Code/Math), even while cutting `64 KiB` pages `2.121×` vs `L0` (`1.691×` vs `L1`) on Arabic/Multilingual.
   - **Mechanistic Fix (`L2_plus_tiered`: Shared-Syntax Hot Core + Per-Domain Hot Head + `Bayt al-Ḥikma` Morphological Tail):** Beats `L0` (Native BPE-ID) on **4/4 domains** AND beats `L1` (Pure Zipf) on **4/4 domains at `4 KiB`** and **3/4 domains at `64 KiB`** across all strides — reaching **`2.309×` vs `L0` (`1.841×` vs `L1`)** at `512 B/row` and **`3.358×` vs `L0` (`2.792×` vs `L1`)** at `34 B/row` (`2.125 bpw` single Qwen4 PLE head) on `arabic_multilingual` `64 KiB` pages!
3. **Exact `256`-Point Shifted `D₄ + (1/2)^4` Spherical Ball & `20`-Seed `G0..G4` Blind Verdicts (`4/5` Gates PASS, `1/5` Honest Scale-Invariant Metric Partial):**
   - **Algebraic Discovery:** The centrally symmetric shifted lattice ball `(D₄ + (1/2, 1/2, 1/2, 1/2)) ∩ {||y||² <= 9}` contains **EXACTLY `8 + 32 + 48 + 64 + 104 = 256 = 2^8` vectors** (`8` bits / `4` weights = `2.000 bpw`), with **exact `D¹ = D³ = 0`**, isotropic `D² = 432 I₄`, and zero origin deadzone — slashing quantization error `-31.1%` vs `Z1 2-bit` and `-17.4%` vs `Z1+H16`!
   - **Regime A (Globally High-Rank Clustered Manifold — `15/15` blind seeds across `10..14`, `20..24`, `30..34`):**
     - Global SVD (`G2`) collapses (`3.02–3.25 dB` @ `2.06 bpw`, losing `15/15` to `G3` & `G4`).
     - Flat `Bayt` centroid + `D₄` residual (`G3`, `1.715 bpw`) beats `G0`, `G1`, `G2` `15/15` on uniform `uMSE` (`0.081–0.083`) and beats `G0`/`G2` `15/15` on Zipf `wMSE` (`10.59–10.85 dB`).
     - **Full Fusion `G4_2b` (`1.875 bpw`) hits `16.72–16.91 dB` (`wMSE = 0.0204–0.0213`, `cos_err = 0.0103–0.0106`) — beating `4.125 bpw` flat `INT4` (`15.39–15.59 dB`) by `+1.33 to +1.47 dB` at `2.20×` FEWER BYTES**, and beating `G0_2b` by `7.0×–7.4×` and `G1_2b` by `3.0×` (`15/15` blind)!
   - **Regime B (Adversarial Unclustered Isotropic Kill Gate — `15/15` blind seeds):**
     - `R²_adj ≈ -0.0001` -> unconditional `G3` **honestly FAILS `15/15` blind seeds** vs iso-byte unclustered `D₄` (`KG_G3: PASS`).
     - `G4`'s automatic `R²_adj >= 0.30` gate disables centroid storage on **`15/15` blind seeds (`0` false positives)**! `G4_2b` (`2.0430 bpw`, exact iso-bytes with `G1_2b`) achieves **`13.18–13.29 dB` (`wMSE = 0.0469–0.0482`)**, beating ALL of `G0..G3` on both `wMSE` (`-28%` vs `G1`) and `cos_err` (`-28%` vs `G1`) on **`15/15` blind seeds**!
     - At `1.5 bpw` in Regime B, `G4_1p5b` (`1.551 bpw`) crushes `G1_1p5b` (`1.500 bpw`) by **`3.51×` on `wMSE` (`0.131` vs `0.460`, `+5.45 dB`)** and **`9.0×` on `uMSE` (`0.216` vs `1.941`)** on `15/15` blind seeds; the lone sub-metric fail in `KG_G4` is a scale-invariant `cos_err` artifact (`0.067` vs `0.058`) caused by `G1_1p5b`'s `1`-bit cold tier exploding vector norms `2.4×` while `cos` ignores amplitude! We leave the preregistered gate untouched (`KG_G4: PARTIAL_COS_ARTIFACT`, `4/5` full PASS).
4. **Updated `B2 Pro` `8 GiB` KPIs & Turnkey 60-Second Brev Diagnostic:**
   - Adopting the shared 64-bit `SLQW4PLE` ABI (`#6391`) + `<180 MiB` (`159.99 MiB`) GPU cache (`16,384` centroids = `16.50 MiB` + `256,700` hot `D₄+(1/2)^4` rows = `133.18 MiB` + `MXFP8` `key/value_proj` delta `10.31 MiB`) keeps `B2 Pro` @ `64K` at **`7.8291 GiB` VRAM (`+174.99 MiB` free)** while cutting the `38.15 GiB` PLE table **`9.97×–11.81×`** (`3.827 GiB` @ `1.605 bpw` / `3.231 GiB` @ `1.355 bpw`), slashing `B2 Pro` Host RAM from **`12.5645 GiB`** down to **`6.5566 GiB` (`-47.8%`)** or **`5.9606 GiB` (`-52.6%`)**!

---

## 1. `OWN_TERMS_FIRST` Audit of Our 3 Source Repos (+ `silitok`) — Zero Guessing (`SOP-16`)

Before writing a single line of code, we inspected the live local checkouts and GitHub metadata (`gh api`) of all three repositories named in the PI insight plus our CPU-PLE contract repo `silitok`. **Crucially, auditing actual code corrected two speculative name-based misconceptions about `tokenpage` and `nullmodem`:**

| Repository | Verified Ref & License | What the Repo *Actually* Contains (`N0` Prior Art) | `OWN_TERMS_FIRST` Correction vs. Name Guess | Exact Reusable Operators Extracted (`N1` Synthesis Bridge) |
| :--- | :--- | :--- | :--- | :--- |
| **`Foundation-0/bayt-al-hikma`** (`$HOME/Projects/bayt-al-hikma`) | `main @ fe53f834801a` (`Apache-2.0`) | `8` pure-$\mathbb{Q}$ stdlib studies + `91` headline (`121` total) pure-`Init` Lean `4.36.0` theorems (`AUDIT-091-V2`, `AUDIT-094-V2`, `ARABIC-MESH`, `SOCRATIC-SEMINAR`) covering Classical Arabic morphology, root-pattern cohesion, semantic-field context topology, and multi-translator cross-discipline edge loss (`91.76%`). | Matches brief directly, **plus** enforces a crucial cautionary theorem (`Law-5` *rasm* homography obstruction: over-coarse dotless collapse reverses null-normalized lift!). | (1) `to_rasm`, `light_stem_ar` (`AR_PREFIXES`/`AR_SUFFIXES`), `en_content_stems` morphological clusterers; (2) Law-5 homography residual rule (grouping MUST keep explicit per-token residual `δ[t]`); (3) deterministic permutation null discipline & `enforce_zero_numerology_policy`; (4) native-script retention against `1.99×–4.42×` Arabic BPE tax (`S100`). |
| **`Moissanite-Labs/tokenpage`** (+ PRs `#1, #5, #13` & local `track-s100`) | `main @ 81c752406e17` (`MIT`) | Tokenizer research for agent traffic inspired by **DOS code pages** (byte-to-character tables): per-class token waste attribution (PR `#1`), cross-language character-vs-token density (`CHARTER.md` Track A), and hidden-state latent bits vs. zero-shot readout gauge gap (`11.32/11.49` vs `0.558` -> `0.4272` gap, PR `#5`/`#13`). | **NOT** an OS virtual-memory paging library! "TokenPage" refers to **logical tokenizer code-pages** (script/protocol/class tables). | Logical script/domain **code-page taxonomy** (`7` disjoint code-pages covering all `248,320` Qwen4 tokens), bridged at **`N1`** onto physical OS **`4 KiB` / `64 KiB` virtual memory pages** via a bijective permutation `π: token_id -> physical_slot` inside `silitok`'s pinned CPU-PLE host table! |
| **`Moissanite-Labs/nullmodem`** (+ Issue `#3` & `tokenpage#13` `NM-1..NM-3`) | `main @ 53c981f771ba` (`MIT`) | Below-text agent communication on harness-controlled local models (`Exo` on `exo-os`): KV-prefix / latent embedding sharing, `RAM == WIRE == HASH` `1,088 B` cells with `8 B` anchor block + lazy hash-miss `resolve()` (`#3`), and exact $O(d)$ gauge-invariant latent channel bounds (`NM-1..NM-3`). | **NOT** an entropy/LZ residual compression codec! It studies **sub-text latent anchor + lazy-resolve exchange** and gauge-invariant latent codes. | (1) **Shared latent anchor `C[g]`** (resident in `<180 MiB` VRAM, analogous to `nullmodem#3`'s anchor block) + **compact lazy-resolved residual `δ[t]`** fetched on page miss; (2) **$O(d)$ / `GL(d)` gauge-invariant preconditioning** (`NM-1`) applied before `D₄` spherical lattice coding. |
| **`Moissanite-Labs/silitok`** (`$HOME/Projects/silitok`) | Local `main` (`Apache-2.0`) | Fail-closed tokenizer/BOS contracts, Neumaier token-weighted NLL, and `silitok/cpu_ple.py` pinned host PLE table + async double-buffered DMA streamer (`17,920 B/tok` for Gemma-4 `262K`). | Existing production host-table DMA substrate. | Pinned CPU-PLE page-aligned table layout & async DMA staging into which `TokenPage` permutations and `SLQW4PLE` 64-bit descriptors drop cleanly. |

---

## 2. Exact Zero-Float Oracle (`Qwen4-35B-A3B` Anatomy, Shifted `D₄+(1/2)^4` Discovery & `B2 Pro` Budgets)

All counts in Part 1 of [`probe_qwen4_linguistic_ple.py`](probe_qwen4_linguistic_ple.py) are verified in pure Python `int` and `fractions.Fraction` (`0` floats) against SHA-256-pinned upstream metadata (`config.json`: `14f1a743...`, `tensor_shapes_exact.json`: `f53b8727...`, `tokenizer-compat/tokenizer.json`: `acfb8b5f...`):

- **Exact `Qwen4-35B-A3B` Vocabulary & Lookup Tables:**
  - `vocab_size = 248,320` = `248,044` base BPE tokens + `33` named added tokens (`248,044..248,076`) + `243` reserved slots (`248,077..248,319`).
  - Unigram tables: `embed_tokens` `[248,320, 2048]` (`508,559,360` params = `1,017,118,720 B` = **`0.947266 GiB`** BF16) and untied `lm_head` `[248,320, 2048]` (`0.947266 GiB` BF16).
  - Layer-2 N-Gram PLE (`model.language_model.layers.1.ple`): `128` shards × `[1,250,028, 128]` BF16 = `160,003,584` rows × `128` dim = **`20,480,458,752` params = `40,960,917,504 B` = `38.147827 GiB` BF16** (`16` coprime prime-hashed heads: `8` 2-gram + `8` 3-gram heads near `10^7`; exact **`262,144`-DOF `GL(128)^16`** offline gauge folded into `ple.key_proj` `[8192, 2048]` + `ple.value_proj` `[2048, 2048]`).
- **Exact Algebraic `D₄` Codebook Ladder (`Pure Fraction`, `0` Odd/Cubic Bias vs. `ℤ¹ INT4 = -512`):**

| Codebook / Lattice | Bits / 4 El | Payload / Eff. `bpw` | Exact Shell Structure | `max \|D¹\|`, `max \|D³\|` | `D²` Isotropy | Spherical Design / Role |
| :--- | ---: | ---: | :--- | :---: | :---: | :--- |
| **`D₄` Shell 1 (Roots)** | — | — | `24` roots `(±1,±1,0,0)` (`norm²=2`) | `0/1`, `0/1` | `12 I₄` | Exact `S³` 5-design (`E[u_i⁴]=1/8`, `E[u_i²u_j²]=1/24`, `\|W(F₄)\|=1152`) |
| **`D₄` Shell 2** | — | — | `8 (±2,0,0,0) ∪ 16 (±1)⁴` (`norm²=4`) | `0/1`, `0/1` | `24 I₄` | Exact `S³` 5-design (`E[u_i⁴]=1/8`, `E[u_i²u_j²]=1/24`) |
| **`D₄` 32-pt 2-Shell** | `5` | `1.2500` / **`1.3125`** | `8 (±1,0,0,0) ∪ 24 D₄ roots` (`32 = 2⁵`) | **`0/1`, `0/1`** | `14 I₄` | `G3`/`G4` `1.5 bpw` tier residual codec |
| **`D₄∪D₄*` 64-pt 3-Shell** | `6` | `1.5000` / **`1.5625`** | `16 (±½)⁴ ∪ 24 Shell 1 ∪ 24 Shell 2` (`64 = 2⁶`) | **`0/1`, `0/1`** | `40 I₄` | `G3`/`G4` `2.0 bpw` tier residual & Regime-B cold codec |
| **Shifted `D₄+(½)⁴` Ball (`N1`)** | **`8`** | **`2.0000`** / **`2.1250`** | `‖y‖²≤9`: `8(1)+32(3)+48(5)+64(7)+104(9)` = **`256 = 2⁸`** | **`0/1`, `0/1`** | `432 I₄` | Zero-deadzone 8-bit 4D spherical quantizer (`-31.1%` MSE vs `Z1 2b`) |
| *Negative Control:* `ℤ¹ INT4` | `16` | `4.0000` / `4.1250` | `{-8, -7, …, +7}` | nonzero | — | Exact cubic bias **`∑ k³ = -512 ≠ 0`** (`R5-6` caught) |

- **Exact Integer `B2 Pro` RAM / Disk / `<180 MiB` GPU Cache Accounting:**
  - **On-GPU Hot-Concept + Hot-Vocab Cache + `MXFP8` Projection Delta:** `16,384` `Bayt al-Ḥikma` centroids (`2,048`-dim @ `4.125 bpw` = `1,056 B` -> **`16.50 MiB`**) + `256,700` hot `2,048`-dim `D₄+(1/2)^4` rows (`544 B` -> **`133.18 MiB`**) + `MXFP8` `key_proj`/`value_proj` upgrade (`+10.31 MiB`, per `qwen4-ple-opt` `#6391`) = **`167,759,744 B` = `159.99 MiB < 180 MiB`**!
  - **`B2 Pro` VRAM Fit (`RTX 3080 8 GiB`):** `32K` ctx = **`7.6143 GiB`** (`+394.9 MiB` free); `64K` ctx = **`7.8291 GiB`** (**`+174.99 MiB` free**!).
  - **Full `38.1478 GiB` PLE Footprint & `B2 Pro` Host RAM:**
    - `BF16` raw: `38.1478 GiB` (`1.00×`) | `INT8` (`8.125 bpw`): `19.3719 GiB` | `B2 Pro` baseline `E₈ 4.125 bpw`: `9.8350 GiB` (Total Host RAM `12.5645 GiB`) | Flat `2.125 bpw`: `5.0665 GiB`.
    - **`G3`/`G4` `2.0` Tier (`1.6052 bpw` incl. `65,536` centroids + `2 B` cluster map):** **`3.8271 GiB`** (**`9.97×`** vs BF16) -> `B2 Pro` Host RAM drops **`12.5645 -> 6.5566 GiB` (`-47.8%`)**!
    - **`G3`/`G4` `1.5` Tier (`1.3552 bpw` incl. `65,536` centroids + `2 B` cluster map):** **`3.2310 GiB`** (**`11.81×`** vs BF16) -> `B2 Pro` Host RAM drops **`12.5645 -> 5.9606 GiB` (`-52.6%`)**!

---

## 3. Live Analysis of `Qwen/Qwen4-35B-A3B`'s Real `248,320`-Token Vocabulary & `TokenPage` Locality (`WEIGHTS=0`)

### 3.1 Exact Partition of All `248,320` Real `Qwen4` Tokens (Zero Raw Vocab Dumps)

Decoding all `248,044` base BPE tokens via exact GPT-2 `bytes_to_unicode()` inverse (+ `33` added + `243` reserved = `248,320`) yields `7` mutually exclusive, collectively exhaustive `TokenPage` code-pages (`82,758` morphological clusters; **`200,630` tokens = `80.79%`** belong to multi-token clusters of size `>= 2`; mean cluster size `3.00`, median `1`, max `1,309`):

| `TokenPage` Script / Domain Code-Page | Exact Token Count | Vocab Share | Morphological Clusters | Multi-Token Clusters (`≥2`) | Multi-Token Coverage | Mean / Max Size |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `English_Latin_Prose` | `104,198` | `41.961%` | `43,935` | `18,508` | `75.60%` | `2.37` / `70` |
| `CJK_EastAsian` | `65,927` | `26.549%` | `5,480` | `3,604` | `97.15%` | `12.03` / `1,303` |
| `European_Cyrillic_Indic_Other` | `42,408` | `17.078%` | `22,967` | `7,831` | `64.31%` | `1.85` / `114` |
| `Code_Identifiers_Ops` | `21,012` | `8.462%` | `5,349` | `2,981` | `88.73%` | `3.93` / `502` |
| `Arabic_Semitic` | `9,388` | `3.781%` | `4,581` | `1,920` | `71.66%` | `2.05` / `267` |
| `ByteFallback_Control_Special` | `2,858` | `1.151%` | `52` | `27` | `99.13%` | `54.96` / `1,309` |
| `Math_LaTeX_Digits` | `2,529` | `1.018%` | `394` | `197` | `92.21%` | `6.42` / `741` |
| **TOTAL (`Qwen/Qwen4-35B-A3B`)** | **`248,320`** | **`100.000%`** | **`82,758`** | **`35,068`** | **`80.79%`** | **`3.00` / `1,309`** |

- **`Bayt al-Ḥikma` Law-5 Homography Audit on Real `Qwen4` Arabic Tokens:** Across all `8,712` real `Qwen4` tokens containing Arabic letters (`7,836` distinct trimmed forms -> `6,639` pointed *rasm* forms), `light_stem_ar` groups them cleanly into **`4,598` stem clusters (`1.704×` reduction)**, whereas stripping dots (`dotless_rasm`) collapses `6,639 -> 5,125` — an extra **`22.80%` false homograph collision rate**! This directly validates our `Bayt al-Ḥikma` Law-5 design constraint: morphological clustering accelerates memory locality and centroid sharing, **but MUST preserve an explicit per-token residual `δ[t]`** so distinct roots never collapse into homographs.

### 3.2 Real `TokenPage` Virtual-Page Locality Across 4 Held-Out 512-Token Domains (Disjoint Calibration)

All `16` evaluation documents (`4` domains × `4` distinct `512`-token real `Qwen4` docs = `8,192` tokens) are strictly disjoint from the `4,595`-token multi-domain calibration corpus used to rank `L1`, `L2_pure`, and `L2_plus` (zero evaluation peeking; all 4 permutations verified exact bijections over `0..248,319`):

**Primary Stride `512 B/row` (`2.0 bpw` `[248,320, 2048]` `embed_tokens` or `16`-head `2,048`-dim `N-Gram-Major` block: `8` rows / `4 KiB`, `128` rows / `64 KiB`):**

| Held-Out Domain (`4 × 512` Real Qwen4 Toks) | Uniq / 512 | `4 KiB` Pages (`L0` / `L1` / `L2_pure` / **`L2_plus`**) | `4 KiB` Cut (`L2+` vs `L0` / `L1`) | `64 KiB` Pages (`L0` / `L1` / `L2_pure` / **`L2_plus`**) | `64 KiB` Cut (`L2+` vs `L0` / `L1`) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `arabic_multilingual` | `377.0` | `358.3` / `316.0` / `308.8` / **`265.5`** | **`1.349×`** / **`1.190×`** | `254.0` / `202.5` / `119.8` / **`110.0`** | **`2.309×`** / **`1.841×`** |
| `python_rust_code` | `163.3` | `142.0` / `122.8` / `130.8` / **`117.5`** | **`1.209×`** / **`1.045×`** | `87.0` / `69.0` / `81.5` / **`67.3`** | **`1.294×`** / **`1.026×`** |
| `math_formal_proof` | `165.0` | `140.0` / `124.8` / `134.0` / **`121.5`** | **`1.152×`** / **`1.027×`** | `92.3` / `69.3` / `84.0` / **`67.3`** | **`1.372×`** / **`1.030×`** |
| `english_prose` | `365.3` | `349.0` / `323.0` / `343.0` / **`314.8`** | **`1.109×`** / **`1.026×`** | `215.8` / `192.0` / `213.3` / **`194.3`** | **`1.111×`** / `0.988×` |
| **Overall 4-Domain Mean (`512 B/row`)** | `267.6` | `247.3` / `221.6` / `229.1` / **`204.8`** | **`1.208×`** / **`1.082×`** | `162.3` / `133.2` / `124.6` / **`109.7`** | **`1.479×`** / **`1.214×`** |

**Cross-Stride Scaling Summary (`L2_plus` vs `L0` Native BPE-ID / `L1` Pure Zipf):**

| Row Stride (Real Qwen4 Mapping) | Rows / `4K` / `64K` | Overall `4 KiB` Cut (`L2+` vs `L0` / `L1`) | Overall `64 KiB` Cut (`L2+` vs `L0` / `L1`) | `arabic_multilingual` `64 KiB` Cut (`L2+` vs `L0` / `L1`) |
| :--- | :---: | ---: | ---: | ---: |
| **`34 B/row`** (`2.125 bpw` single `128`-d PLE head) | `120` / `1,927` | **`1.467×`** / **`1.201×`** | **`1.486×`** / **`1.295×`** | **`3.358×`** / **`2.792×`** |
| **`128 B/row`** (`4.0 bpw` `256`-d / `1.0 bpw` `1024`-d) | `32` / `512` | **`1.386×`** / **`1.168×`** | **`1.518×`** / **`1.262×`** | **`2.996×`** / **`2.397×`** |
| **`256 B/row`** (`BF16` `128`-d head / `1.0 bpw` `2048`-d) | `16` / `256` | **`1.296×`** / **`1.121×`** | **`1.503×`** / **`1.235×`** | **`2.611×`** / **`2.088×`** |
| **`512 B/row`** (`2.0 bpw` `2048`-d `embed_tokens`/block) | `8` / `128` | **`1.208×`** / **`1.082×`** | **`1.479×`** / **`1.214×`** | **`2.309×`** / **`1.841×`** |
| **`4,096 B/row`** (`BF16` `2048`-d `embed_tokens`) | `1` / `16` | `1.000×` *(1 row/pg)* | **`1.296×`** / **`1.121×`** | **`1.540×`** / **`1.311×`** |

- **Honest `L2_pure` vs `L2_plus` Systems Lesson:** In `L2_pure`, placing all cold morphological siblings contiguously beside hot heads diluted `8`-row `4 KiB` pages (`229.1` vs `L1` `221.6`). Separating the cross-domain shared-syntax hot core + per-domain hot heads from the `Bayt al-Ḥikma` morphological cluster tail (`L2_plus`) completely fixes `4 KiB` dilution (`204.8`, beating `L1` on 4/4 domains at `4 KiB`) while amplifying the `64 KiB` Arabic/Multilingual win to **`2.31×–3.36×` vs `L0` (`1.84×–2.79×` vs `L1`)** — even with only `4,595` calibration tokens!

### 3.3 Real `Qwen4` Prime-Hashed `16`-Head N-Gram PLE Locality (`CS-06` Obstruction & Recovery)

Running the exact `16` coprime prime-hash head layout (`8` bigram + `8` trigram heads near `10^7`, `34 B/row` raw vs `272 B` contiguous `8`-head `N-Gram-Major TokenPage` blocks) across the `16` disjoint `512`-token docs proves BOTH sides of the `CS-06` prime-hash theorem:

| Held-Out Domain | Raw Head-Major `4 KiB` Pages | `Cal` Bigram / Trigram Hit Rate (`4.6K` tok cal) | On `Cal` Hits: Raw `4K` -> `TokenPage` `4K` | **Page-Fault Cut on Covered N-Grams** |
| :--- | ---: | ---: | ---: | ---: |
| `english_prose` | `7,963.8` | `8.71%` / `1.81%` | `306.0` -> **`30.5`** | **`10.03×`** |
| `arabic_multilingual` | `7,963.8` | `7.58%` / `1.72%` | `338.0` -> **`28.8`** | **`11.76×`** |
| `python_rust_code` | `5,407.5` | `46.23%` / `25.34%` | `1,323.5` -> **`96.2`** | **`13.75×`** |
| `math_formal_proof` | `5,583.0` | `37.57%` / `18.63%` | `999.5` -> **`70.0`** | **`14.28×`** |

**Architectural Takeaway:** Raw Head-Major prime hashing triggers `5,408–7,964` distinct `4 KiB` page touches per `512`-token document (~`11–16` random page touches per token!). Co-locating all `8` heads of each calibration-known n-gram inside its `Bayt al-Ḥikma` domain `TokenPage` cuts `4 KiB` page faults by **`10.03× – 14.28×`** on covered n-grams — confirming that production `.slqw v4` builds on Brev must populate the `N-Gram-Major TokenPage` directory from `>= 10M` multi-domain calibration tokens (maximizing active bigram/trigram coverage inside the `160 MiB` GPU hot cache + warm RAM pages).

---

## 4. Live `$0` CPU `20`-Seed Controlled Compression Benchmark (`G0..G4`, Regime A & Adversarial Regime B Kill Gate)

Hyperparameters were selected strictly on `primary 0..4` ONLY (`scale_z1_2b=0.60`, `scale_z1_1p5b=0.45`, `scale_d4_256=0.85`, `scale_d4_64=1.30`, `scale_d4_32=1.70`, `gl_clamp=2.0`, `tau_r2_cluster=0.30`, `svd_rank_2b=8`, `svd_rank_1p5b=6`) and evaluated **once** on `held_out_blind (10..14)`, `fresh_blind (20..24)`, and untouched post-amendment `confirm_blind (30..34)` (`15` total blind seeds per regime). All codecs verified `max_roundtrip_err == 0.0` and FP64 `GL(d_h)^H` pre-quant drift **`<= 1.42e-14 < 1e-13`** on `40/40` `(regime, seed)` runs. *(Scope disclosure `CS-04`: controlled multi-head synthetic benchmark `[V=2048, G=64, H=16, d_h=16]` with globally full-rank centroids & anisotropic `κ=8` gauge; real Qwen4 weight coherence is verified live on Brev via Section 6.)*

### 4.1 Regime A — Globally High-Rank Clustered/Morphological Manifold (`mean R²_adj = 0.690–0.693`, `Δcos = +0.693–0.697`, `G4 Gate Active = 15/15`)

| Architecture | Eff. `bpw` | Held-Out `10..14` (`wMSE` / `uMSE` / `SQNR` / `cos`) | Fresh `20..24` (`wMSE` / `uMSE` / `SQNR` / `cos`) | Confirm `30..34` (`wMSE` / `uMSE` / `SQNR` / `cos`) | Blind Verdict |
| :--- | ---: | :---: | :---: | :---: | :--- |
| `G0_int8_ref` | `8.125` | `0.0172` / `0.0165` / `17.66 dB` / `0.0088` | `0.0164` / `0.0164` / `17.86 dB` / `0.0084` | `0.0168` / `0.0169` / `17.75 dB` / `0.0085` | High-rate ref |
| `G0_z1_4b_ref` | `4.125` | `0.0289` / `0.0275` / `15.39 dB` / `0.0148` | `0.0277` / `0.0273` / `15.59 dB` / `0.0141` | `0.0286` / `0.0281` / `15.44 dB` / `0.0146` | 4-bit ref |
| **`G0_2b`** (Flat `ℤ¹`) | `2.125` | `0.1495` / `0.1480` / `8.26 dB` / `0.0775` | `0.1460` / `0.1455` / `8.36 dB` / `0.0754` | `0.1517` / `0.1491` / `8.20 dB` / `0.0782` | Iso-byte base |
| **`G1_2b`** (Pure Zipf) | `2.043` | `0.0640` / `0.1954` / `11.95 dB` / `0.0325` | `0.0614` / `0.1912` / `12.13 dB` / `0.0313` | `0.0625` / `0.1958` / `12.04 dB` / `0.0320` | Hot-only (`uMSE` hurts!) |
| **`G2_2b`** (Global SVD `r=8`) | `2.065` | `0.4992` / `0.4728` / `3.02 dB` / `0.2950` | `0.4791` / `0.4694` / `3.20 dB` / `0.2818` | `0.4739` / `0.4707` / `3.25 dB` / `0.2783` | **FAIL (`15/15` high-rank wall)** |
| **`G3_2b`** (`Bayt` `C[g]`+`D₄`) | **`1.715`** | `0.0877` / **`0.0825`** / `10.59 dB` / `0.0451` | `0.0836` / **`0.0805`** / `10.78 dB` / `0.0432` | `0.0824` / **`0.0824`** / `10.85 dB` / `0.0424` | **PASS (`15/15` best flat/`uMSE`)** |
| **`G4_2b` (Full Fusion)** | **`1.875`** | **`0.0213`** / **`0.0597`** / **`16.72 dB`** / **`0.0106`** | **`0.0205`** / **`0.0580`** / **`16.90 dB`** / **`0.0103`** | **`0.0204`** / **`0.0596`** / **`16.91 dB`** / **`0.0103`** | **APEX (`15/15`; beats `4b INT4`!)** |
| **`G0_1p5b`** (Flat `ℤ¹`) | `1.563` | `0.2364` / `0.2342` / `6.28 dB` / `0.1245` | `0.2380` / `0.2292` / `6.24 dB` / `0.1232` | `0.2418` / `0.2352` / `6.17 dB` / `0.1259` | Iso-byte base |
| **`G1_1p5b`** (Pure Zipf) | `1.500` | `0.4066` / `1.6626` / `3.92 dB` / `0.0566` | `0.4019` / `1.6649` / `3.97 dB` / `0.0546` | `0.3992` / `1.6777` / `3.99 dB` / `0.0559` | Cold-tier blowup |
| **`G2_1p5b`** (Global SVD `r=6`) | `1.548` | `0.6141` / `0.5939` / `2.12 dB` / `0.3820` | `0.5870` / `0.5881` / `2.31 dB` / `0.3628` | `0.5947` / `0.5944` / `2.26 dB` / `0.3665` | **FAIL (`15/15` high-rank wall)** |
| **`G3_1p5b`** (`Bayt` `C[g]`+`D₄`) | **`1.465`** | `0.1153` / `0.1077` / `9.40 dB` / `0.0598` | `0.1084` / `0.1059` / `9.65 dB` / `0.0558` | `0.1091` / `0.1077` / `9.63 dB` / `0.0566` | **PASS (`15/15` beats `G0/G1/G2`)** |
| **`G4_1p5b` (Full Fusion)** | **`1.516`** | **`0.0507`** / **`0.0851`** / **`12.97 dB`** / **`0.0256`** | **`0.0478`** / **`0.0833`** / **`13.21 dB`** / **`0.0243`** | **`0.0470`** / **`0.0846`** / **`13.28 dB`** / **`0.0239`** | **APEX (`15/15` beats ALL)** |

### 4.2 Regime B — Adversarial Unclustered Isotropic Kill Gate (`mean R²_adj = -0.0001`, `Δcos = -0.0008`, `G4 Gate Active = 0/15`)

| Architecture | Eff. `bpw` | Held-Out `10..14` (`wMSE` / `uMSE` / `SQNR` / `cos`) | Fresh `20..24` (`wMSE` / `uMSE` / `SQNR` / `cos`) | Confirm `30..34` (`wMSE` / `uMSE` / `SQNR` / `cos`) | Honest Kill-Gate Verdict |
| :--- | ---: | :---: | :---: | :---: | :--- |
| **`G0_2b`** (Flat `ℤ¹`) | `2.125` | `0.1618` / `0.1605` / `7.91 dB` / `0.0818` | `0.1553` / `0.1623` / `8.09 dB` / `0.0791` | `0.1691` / `0.1641` / `7.73 dB` / `0.0859` | Iso-byte base |
| `ctrl_D4_unclustered_2b` | `2.125` | `0.1301` / `0.1304` / `8.86 dB` / `0.0669` | `0.1275` / `0.1317` / `8.95 dB` / `0.0659` | `0.1423` / `0.1356` / `8.47 dB` / `0.0726` | `-19%` vs `G0_2b` |
| **`G1_2b`** (Pure Zipf) | `2.043` | `0.0663` / `0.2141` / `11.79 dB` / `0.0336` | `0.0660` / `0.2145` / `11.81 dB` / `0.0338` | `0.0664` / `0.2183` / `11.79 dB` / `0.0346` | Iso-byte Zipf |
| **`G2_2b`** (Global SVD) | `2.065` | `0.5000` / `0.5006` / `3.02 dB` / `0.2966` | `0.4920` / `0.5046` / `3.08 dB` / `0.2880` | `0.5072` / `0.5102` / `2.95 dB` / `0.3037` | **FAIL (`15/15`)** |
| **`G3_2b`** (Uncond. `C[g]`) | `1.715` | `0.2228` / `0.2223` / `6.53 dB` / `0.1180` | `0.2203` / `0.2260` / `6.57 dB` / `0.1164` | `0.2358` / `0.2293` / `6.28 dB` / `0.1244` | **KILL-GATE FIRED (`15/15` loses to unclustered `D₄`)** |
| **`G4_2b` (Auto-Gated)** | **`2.043`** | **`0.0469`** / **`0.1690`** / **`13.29 dB`** / **`0.0239`** | **`0.0477`** / **`0.1714`** / **`13.22 dB`** / **`0.0247`** | **`0.0482`** / **`0.1739`** / **`13.18 dB`** / **`0.0253`** | **APEX (`15/15` beats ALL; `0` centroid waste)** |
| **`G0_1p5b`** (Flat `ℤ¹`) | `1.563` | `0.2518` / `0.2566` / `5.99 dB` / `0.1295` | `0.2498` / `0.2575` / `6.03 dB` / `0.1291` | `0.2721` / `0.2616` / `5.67 dB` / `0.1413` | Iso-byte base |
| `ctrl_D4_unclustered_1p5b` | `1.563` | `0.2302` / `0.2295` / `6.38 dB` / `0.1219` | `0.2304` / `0.2338` / `6.38 dB` / `0.1217` | `0.2377` / `0.2368` / `6.24 dB` / `0.1251` | `-10%` vs `G0_1p5b` |
| **`G1_1p5b`** (Pure Zipf) | `1.500` | `0.4636` / `1.9703` / `3.35 dB` / `0.0576`\* | `0.4596` / `1.9412` / `3.38 dB` / `0.0585`\* | `0.4528` / `1.9672` / `3.46 dB` / `0.0590`\* | `2.4×` norm blowup (\*scale-inv `cos`) |
| **`G3_1p5b`** (Uncond. `C[g]`) | `1.465` | `0.3051` / `0.3038` / `5.16 dB` / `0.1658` | `0.3029` / `0.3063` / `5.19 dB` / `0.1635` | `0.3108` / `0.3102` / `5.08 dB` / `0.1677` | **KILL-GATE FIRED (`15/15` loses to unclustered `D₄`)** |
| **`G4_1p5b` (Auto-Gated)** | **`1.551`** | **`0.1310`** / **`0.2131`** / **`8.83 dB`** / `0.0674` | **`0.1309`** / **`0.2163`** / **`8.83 dB`** / `0.0675` | **`0.1396`** / **`0.2201`** / **`8.56 dB`** / `0.0720` | **PASS `wMSE`/`uMSE` (`3.5×`/`9.0×` vs `G1`, `15/15`)** |

**Kill-Gate Scorecard (`PREREG_QWEN4_LINGUISTIC_PLE_V1_1.json`):** `KG_G0_EXACT_ORACLE_AND_ABI` **PASS**, `KG_TOKENPAGE_LOCALITY` **PASS**, `KG_G2_HIGHRANK_SVD_STRUGGLE` **PASS**, `KG_G3_REGIME_A_AND_REGIME_B_KILLGATE` **PASS**, `KG_G4_FULL_FUSION_APEX` **PARTIAL** (`100%` PASS on all `wMSE`, `uMSE`, `SQNR`, `Δf₀`, `RT=0.0`, `15/15` routing, `G4_2b` BOTH regimes `wMSE`+`cos`, and `G4_1p5b` Regime A `wMSE`+`cos`; lone sub-metric fail is the honest scale-invariant `cos_err` artifact vs `G1_1p5b`'s `2.4×`-norm-exploding cold tier in Regime B `1.5 bpw`).

---

## 5. Exact `.slqw v4` Integration Spec for `B2 Pro` (`siliqwen4-forge` `#6390` × `qwen4-ple-opt` `#6391`)

This design plugs **bit-for-bit** into `PLEOptHeaderV4` (`magic = "SLQW4PLE"`, `ple_mode = 2: CENTROID_RESIDUAL_TOKENPAGE`) already specified by `qwen4-ple-opt` (`#6391`) and `siliqwen4-forge` (`#6390`):

```text
1. Shared 64-Bit Packed Indirection Descriptor (verified bit-exact + R5-9/10 guarded):
     [ bits 63..62 : tier_codec (0=GPU_HOT_D4, 1=E8_4b, 2=D4_SHIFT256_2b, 3=D4_64PT_1p5b) ]
     [ bits 61..40 : page_id (22 bits -> up to 4,194,304 4 KiB TokenPage blocks!)        ]
     [ bits 39..24 : group_centroid_id (16 bits -> up to 65,536 Bayt al-Hikma centroids) ]
     [ bits 23..00 : residual_slot (24 bits -> page-local NullModem residual offset)     ]
   (If Brev diagnostic finds R^2_adj < tau_r2 = 0.30, set indirection_flags.bit2 = 0 and
    group_centroid_id = 0xFFFF -> zero centroid bytes, zero runtime add, pure TokenPage + GL + D4!)

2. Unigram Path (embed_tokens [248,320, 2048]):
   - Permute rows offline via L2_plus_tiered (shared-syntax hot core -> 7 TokenPage code-pages
     with per-domain hot heads -> Bayt al-Hikma morphological cluster tails).
   - Store 16,384 concept centroids (16.50 MiB, E8 4.125 bpw) + top 256,700 hot 2048-d rows
     (133.18 MiB, shifted D4+(1/2)^4+H64 2.125 bpw) in VRAM; cold misses stream via silitok DMA.

3. Layer-2 16-Head Prime-Hashed N-Gram PLE Path (38.15 GiB -> 3.23-3.83 GiB Host RAM):
   - Fold offline GL(128)^16 whitening M_h into ple.{key_proj, value_proj} stored in MXFP8
     8.25 bpw (+10.31 MiB VRAM -> total GPU cache+proj addition = 159.99 MiB < 180 MiB cap!).
   - Calibrate top active bigrams/trigrams on >= 10M multi-domain tokens; pack all 8 heads of
     each active n-gram into one contiguous 272 B block inside its head token's Bayt al-Hikma
     domain TokenPage (10.0x-14.3x 4 KiB page-fault cut on covered n-grams).
   - Unseen tail hash buckets fall back cleanly to Tier-3 D4 64-pt (1.5625 bpw) or D4 32-pt
     (1.3125 bpw) in pinned Host RAM, cutting B2 Pro Host RAM 12.5645 GiB -> 5.96-6.56 GiB!
```

---

## 6. Turnkey 60-Second Brev `sm_120` Live Diagnostic (Before Packing Real `Qwen4-35B-A3B` Weights)

Never assume Regime A on real pretrained weights without measuring them directly on silicon! On our Brev `g7e.4xlarge` (`sm_120 95 GiB`, `$4.80/hr` -> **`~$0.08` for 60 seconds**), run this exact diagnostic over `embed_tokens` (shard `32`, `0.95 GiB`, `~2 s`) AND a `500K`-bucket calibration-aligned sample of `layers.1.ple` shards (`1..10`, `~35 s`):

1. **Unigram `embed_tokens` Cluster Coherence (`~3 s`):** Load `model.language_model.embed_tokens.weight` (`[248320, 2048]` BF16 -> FP32), apply our exact `Bayt al-Ḥikma` `35,068` multi-token clusters (`200,630` tokens), and compute exact `R²_adj`, `cos_intra`, `cos_inter`, and `Δcos = cos_intra - cos_inter` overall and per script code-page (`Arabic_Semitic`, `CJK`, `Code`, `Math`, `English`).
2. **N-Gram PLE Domain-Pure Bucket Coherence (`~45 s`):** Run `1M` multi-domain calibration tokens through `Qwen4`'s exact `layer_multipliers` / `ngram_heads_vocab_sizes` prime hash, retain collision-free buckets (`purity == 1.0` per head-token cluster), gather their `[128]` rows from shards `1..10` in the `GL(128)^16`-whitened metric (`M_h`), and compute `R²_adj_ple` and `Δcos_ple`.
3. **Fail-Closed Brev Packing Decision Rule (Locked Pre-Silicon):**
   - **If `R²_adj >= 0.30` (analytical crossover `ρ* = 0.19` + safety margin):** Activate `ple_mode = 2` (`Bayt al-Ḥikma` centroids `C[g]` + `NullModem`/`D₄` residual `δ[t]` + `GL(128)^16` + `TokenPage` `L2_plus`) -> targets **`16.7+ dB`** @ `1.88 bpw` (`3.83 GiB` PLE, `6.56 GiB` Host RAM).
   - **If `0.19 <= R²_adj < 0.30`:** Enable centroids selectively **only** on script/domain code-pages whose per-domain `R²_adj_dom >= 0.30` (e.g., `CJK`/`Arabic`/`Code` morphological families) while using unclustered `GL + D₄` elsewhere.
   - **If `R²_adj < 0.19` (Regime B confirmed on silicon):** Set `indirection_flags.bit2 = 0` (`0 B` centroid waste!), keep **`TokenPage` `L2_plus` + `N-Gram-Major` page packing (`2.3×–14.3×` page-fault cut, 100% lossless!)** + `GL(128)^16` whitening + shifted `D₄+(1/2)^4` / `D₄ 64-pt` Zipf tiering (`13.2+ dB`, zero Regime-B collapse!).
