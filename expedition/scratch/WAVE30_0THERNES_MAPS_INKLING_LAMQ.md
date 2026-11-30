# Wave-30 Excavation: `0thernes` Unsolved-Problems Maps & `shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB`

**Scope & Provenance:** Strictly read-only CPU scout (`ZERO GPU`, `ZERO` multi-GB weight downloads, `ZERO` Claude, `ZERO` CAPTCHA/paywall bypass). Every GitHub repository and Hugging Face model cited below was verified `private == false` (`isPrivate == false`) via `gh api` / `huggingface_hub.HfApi` on `2026-11-30`.

---

## 1. Target A (Pillar B `Foundation-0`): `github.com/0thernes` Unsolved-Problems Maps

### 1.1 Public Problem-Map & Frontier Repository Inventory (`private == false`)

| Repository | Default / Extra Branches & Open PRs | License (Verified `LICENSE` / `LICENSE-CODE`) | Core Scope & Scale |
| :--- | :--- | :--- | :--- |
| `0thernes/unsolved-problems-mega-atlas` | `main` only · `0` open PRs | **Dual:** `CC-BY-4.0` (data/prose/PDF) + `Apache-2.0` (`src/`, `scripts/`, `lean/`) | `2,000` deduplicated open problems (`8` Macro-Pillars × `28` Superdomains × `8` Substrates × `7` Layers `L0..L6`, `6,108` biconnected edges), `103` Lean `4.35.0` software-model theorems, `14/14` mutation audit, `13`-tool MCP, offline SQLite+FTS5 RAG (`100%` MRR@5), `62,790`-target `Left to Solve` daily mirror (`291` crosswalk). |
| `0thernes/unsolved-mathematics` | `main` + `codex/add-collatz-whitepaper-qa-audit` (`0` ahead, `74` behind) + `codex/collatz-catalog-qa-routing` (`0` ahead, `33` behind) · `0` open PRs | **Dual:** `CC-BY-4.0` (data/prose) + `MIT` (`FormalAtlas` Lean) / `Apache-2.0` | `120` ranked unsolved math problems (`CSS` severity score), `8`-domain pure-Lean `4.35.0` `FormalAtlas` (`66` thms / `102` decls), `531` API-verified citations (`0` retracted), daily `59,396`-item `Left to Solve` mirror. |
| `0thernes/erdos-142-atlas` | `main` only · `0` open PRs | **`MIT`** | Falsifiable possibility-space map of Erdős `#142` (`r_k(N)`): `1/6 <= liminf log G_3 / log log N <= limsup <= 1/2` (Raghavan 2026), exact `4N/7` first-round Sherali–Adams LP optimum (`N >= 11`; `166/29` at `N=10`), `Opus142Vacuity.lean` vacuity proof. |
| `0thernes/0thernes-research-archive` | `main` only · `0` open PRs | **`MIT`** (tooling) + **`CC-BY-4.0`** (registry/catalog) | Canonical numbered `RESULTS.md`, frozen papers, `SHA-256` + RFC 3161 `.tsr` timestamp manifests, hourly submodule mirror. |
| `0thernes/unsolved-black-hole-problems` | `main` only · `0` open PRs | **`PROPRIETARY — ALL RIGHTS RESERVED`** (`LICENSE` forbids any copy/use) | `16` ranked black-hole problems. **BLOCKED for vendoring/copying** due to proprietary license. |
| `0thernes/alife-singularity-omega-package` | `main` only · `0` open PRs | `NOASSERTION` (custom) | `36` core + `4` Palomar Lean `4.35.0` decls + `1,900`-problem atlas crosswalk retiring none. |

*(Additional public Lean `4.35.0` `Apache-2.0` frontier repos on `0thernes`: `apollonian-sandpile-markov`, `barker-hadamard-frontier`, `catalytic-register-frontiers`, `cayley-dickson-terrace-frontier`, `erdos-142-frontier-dossier`, `kochen-specker-extremal-lab`, `nonlocal-magic-spectral-frontier`, `p-vs-np-frontier-lab`, `quantum-latin-design-frontier`, `quantum-latin-spectrum-frontier`, `schur-clifford-frontier`, `spectral-eclipse-frontier`, `weyl-magic-obstruction-frontier`, `weyl-magic-stabilizer-frontier`, `zero-error-torus-frontier`.)*

### 1.2 Structure & Design Patterns for `Foundation-0/{aletheia,cave-expedition,continuum}`

1. **Biconnectivity & Alias-Preserving Deduplication (`mega-atlas` ADR-0002):**
   - `EXPLICIT_DUPLICATE_ALIASES` + `dedup_alias_map` redirects all incoming `raw_links` into canonical IDs so `0` links are silently dropped.
   - CI hard gates: `unresolved_raw_links_count == 0`, `articulation_points == 0`, `graph_bridges == 0`, and `nx.is_biconnected(G) == True`. Every new problem node must supply `>= 2` valid cross-references.
   - **Transfer:** Adopt this exact invariant in `cave-expedition` / `continuum` graph validators (`cycle_free_verified` for DAGs + `is_biconnected` for undirected concept graphs).
2. **Pure-`Init` Lean `4.35.0` Schema & Graph Invariant Suite (`MegaAtlasProofs`):**
   - `Taxonomy.lean` proves exact partition cardinalities (`5+3+3+3+3+4+4+3 = 28` superdomains surjecting onto `8` macro-pillars) and cross-pillar separation implies cross-superdomain separation.
   - `GraphInvariants.lean` proves the finite undirected handshaking lemma (`sum deg(v) = 2|E|`), `cross_pillar_edges <= cross_superdomain_edges <= |E|`, and `|dedup(xs)| <= |xs|`.
   - **Transfer:** Re-implement cleanly in `Foundation-0` pure-`Init` Lean `4.36.0` (no copy-paste of CC-BY prose; `Apache-2.0` code patterns only).
3. **Deterministic Editorial Ranking + Falsifiability (`unsolved-mathematics` `RANKING.md` & `DATA-MODEL.md`):**
   - Composite Severity Score `CSS = 0.40*difficulty + 0.30*centrality + 0.20*clamp((2026 - year_posed)/3, 0, 100) + 0.10*(100 - tractability)` with deterministic tie-breaking by `slug` and frozen `CURRENT_YEAR`.
   - Every paper row carries a mandatory `Verify` flag (`high-confidence`, etc.) + automated Crossref/Zenodo title-parity & retraction audit (`check_citations.py`) + `14/14` mutation testing (`run_mutation_audit.py`).
4. **Formal-Statement Vacuity Auditing (`erdos-142-atlas` `FORMALIZATION.md`):**
   - `Opus142Vacuity.lean` proves that `erdos_142` with `answer := r` collapses to `IsEquivalent.refl`, exposing informal "explicit formula" gaps in automated conjecture benchmarks.

### 1.3 Mathematical & Scientific Content Intersecting `Foundation-0` Exact-Operator Toolkit

1. **Sherali–Adams Level-1 LP Exactness (`erdos-142-atlas` $\times$ `quotient-lp-bounds`):**
   - On the 3-AP interval hypergraph, full first-round Sherali–Adams upper relaxation equals `4N/7` for all `N >= 11` (with `N=10` exact optimum `166/29`). Directly matches `quotient-lp-bounds` exact-$\mathbb{Q}$ Farkas primal/dual certificate machinery.
2. **Pure-`Init` 8-Domain Structural Cores (`unsolved-mathematics/lean/FormalAtlas/`):**
   - `Collatz` (`T`, `TMinus` parity words & affine intercepts `c(w)`), `ErdosStraus`, `LonelyRunner` (exact rational circular distance), `Brocard`, `Primes`, `Goldbach`, `PerfectNumbers`, `Ramsey` (`HasMonoTriangle`, `HasColorK4`) — all `0`-Mathlib `Int`/`Nat`/`Bool` formulations ready for `Foundation-0/math0` exact-operator extensions.
3. **Coding / Spectral / Quantum-Design Frontiers (`0thernes` `Apache-2.0` repos):**
   - `zero-error-torus-frontier` (Shannon capacity of $C_{25}, C_{27}, C_{29}, C_{31}$, Haemers & Lovász bounds), `barker-hadamard-frontier` (order-16 circulant Hadamard exclusion), `schur-clifford-frontier`, and `kochen-specker-extremal-lab` intersect our `BB144`/`F_2` code, Schur-complement inertia, and Turán power-sum toolkits.

---

## 2. Target B (Pillar A `SiliStack`/`Silqing`): `shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB`

### 2.1 Repo Metadata, `LookAtMyQuant` Recent Commits & Open PRs

- **HF Repo (`private: false`, `gated: false`, `sha: 8d833b73...`, `2026-11-30T16:36:24Z`):** `inkling2-split-v2` packaging of `thinkingmachines/Inkling-2-Mini` (`26.4B` total, `5.4B` active, `24` physical layers with `L6..17` `K=3` loop core, `128` routed experts/layer top-`8`, `hidden=2304`, `24Q/8KV`, `head_dim=128`, `use_value_norm_no_gamma=true`, `unpadded_vocab=200058`).
- **`ShinMegamiBoson/lookatmyquant` (`MIT`, `2026-11-30T16:35:36Z`):**
  - **New `2026-11-30` commits:** `ce92dc5` (`runtime_mlx/inkling/split.py`, MLX flash-split + Stage-2 L18 PKM/EB-KLTree), `8624a35` (1-D `(1,)` scalar tensors in `L18FlashMemory`), `018f885` (`runtime_swift` iOS/macOS), `64b4c0f` (M5 Metal 4 Inkling kernels + single-launch inverse RHT), `8ec5c8c` (Sentinel sidecar + Q8 LoRA cartridges + `lamq audit`).
  - **2 non-`main` branches (`0` ahead):** `integration/inkling-metal-browser-chat`, `integration/november-runtime-contributions`.
  - **4 open PRs:** `#20` (`qwen35-cuda`), `#19` (`prefill-inkling-cuda`, matmul RHT + `tf32x3` + `BLOCK_T=64`), `#18` (Anthropic `system` + >32K CUDA context), `#16` (`cuda-turing-sm75`).

### 2.2 Exact LAMQ Quantization & Flash-Split Recipe (`manifest.json`, `split.json`, `head_meta.json`, `layer_00..23_meta.json`)

Base packed weights derive from `plan_v5_8p9GB.json` (`8,877,294,824 B` packed text) using `FMT_PARAMS`:
- **Trellis:** `ht1` `(1b, g=4, K=512, hash=0x9E3779B1)`, `ht2` `(2b, g=4, K=512, hash)`, `ht3` `(3b, g=2, K=1024, hash)`, `rtr1..4` `(1..4b, g=1, K=4096, hash=0)`.
- **Lloyd-Max (`out_rot: true`):** `lm6` (`6b`, 4 indices / 3 B), `lm8` (`8b`).
- **NVFP4 (`fid=7`, experts only, NO RHT):** E2M1 nibbles + E4M3 scale per 16 weights + `fp32` outer scale.

**Exact Per-Tensor / Per-Layer Bit Allocation (`24` layers × `128` experts):**
1. **Input Embedding (`embed_int8.bin`, `461,333,748 B`):** `mmap` symmetric `int8` + `fp16` row scales (`200,058 × 2,304`, `scales_offset=460,933,632`).
2. **LM Head (`head_meta.json`, `head_packed.safetensors` `196,692,652 B`):** Tiered by token frequency/row band: rows `0..8,191` (`kb=0..2`) = `lm8` (`8b`); `8,192..32,767` (`kb=3..4`) = `lm6` (`6b`); `32,768..65,535` (`kb=5`) = `rtr4` (`4b`); `65,536..131,071` (`kb=6`) = `rtr3` (`3b`); `131,072..200,057` (`kb=7`) = `rtr2` (`2b`).
3. **Attention Linears (`24` layers):**
   - `v_proj.linear`: **`17/24` `lm8`, `7/24` `lm6`** (highest precision — never `< 6b`!).
   - `o_proj.linear`: **`8/24` `lm8`, `10/24` `lm6`, `6/24` `rtr4`** (never `< 4b`).
   - `relative_position_bias.linear`: **`9/24` `lm8`, `1/24` `lm6`, `12/24` `rtr4`, `2/24` `ht3`**.
   - `o_proj.gate_proj`: **`9/24` `lm6`, `14/24` `rtr4`, `1/24` `ht3`**.
   - `k_proj.linear`: **`2/24` `lm8`, `19/24` `lm6`, `2/24` `rtr4`, `1/24` `ht3`**.
   - `q_proj.linear`: **`4/24` `lm6`, `16/24` `rtr4`, `4/24` `ht3`**.
4. **MoE Experts (`3,072` slots total):**
   - `gate_up` (`gu`): `1,824` `ht2` (`2b`), `1,088` `ht3` (`3b`), `112` `rtr4` (`4b`), `48` `nvfp4` (`4b`).
   - `down` (`dn`): `1,216` `ht2` (`2b`), `1,296` `ht3` (`3b`), `208` `rtr4` (`4b`), `352` `nvfp4` (`4b`).
   - **Depth gradient:** `L0..5` are predominantly `ht2` (`2b`); `L6..19` mix `ht2`/`ht3`/`nvfp4`; `L20..23` exit layers upgrade to `ht3`/`rtr4` (`0` `ht2` in `L20..22` `gu`/`dn`).
5. **Stage-2 Flash Split & L18 Memory (`split.json`):**
   - **`1,059` kept RAM experts** (`2,598,511,104 B`, `static_budget=2.60 GB`, `cache=256 MB` LRU; early-layer heavy: `L0..5` keep `56..72`/layer vs `L18..23` `24..34`/layer) + **`2,013` cold NVMe experts** (`5,353,422,336 B`, `16,384 B` page-aligned).
   - **Stage-2 trained `fp32` routers + L18 flash memory (`l18_memory_flash.bin` `229,234,960 B` + `l18_memory_ram.safetensors` `13,849,918 B`):** `136.3 MB` 1M-slot Product-Key Memory (`int4+fp16`) + `92.9 MB` 2,440-leaf rank-16 Empirical-Bayes oblique tree (`EB-KLTree`), cutting cold flash traffic `3.0x` (`100.7 -> 33.8 MB/tok`, `96.83%` RAM+LRU hit rate).

### 2.3 Law-4 Apples-to-Apples Comparison: `Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB` vs `ahrazzle/Silqing-2.0`

| Dimension | `shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB` | `ahrazzle/Silqing-2.0` (`silqing-formb-v1`) | Law-4 / Architectural Delta |
| :--- | :--- | :--- | :--- |
| **Target Silicon & Runtime** | Apple Silicon MLX / iPhone Air Swift (`A19 Pro`, `11.46 GB` RAM) | `NVIDIA RTX 3080 sm_86 (8 GiB)` + `Intel i9-11900H AVX-512` | Different hardware targets; **do not** compare raw `tok/s` as identical. |
| **Weight Format & ECC** | `inkling2-split-v2` (Trellis `ht2/ht3/rtr4` + `lm6/lm8` + `nvfp4`, no ECC) | `.slqi` `A_16` + `SECDED(72,64)` `[16,11,4]` + `IRIS` canary + `GF(2^61-1)` Freivalds | `Silqing-2.0` provides hardware-level SEC/DED/Freivalds fault detection (`0` ECC in LAMQ). |
| **Disk / RAM Footprint** | `9.45 GB` total disk (`3.88 GB` RAM + `5.60 GB` cold flash + `461 MB` mmap embed) | `12.068 GB` `.slqi` (`11.239 GiB`); `6.122 GiB` static VRAM @ `T=32,768` (`1,571` hot slots) | LAMQ fits `< 4 GB` RAM via `2,013` NVMe cold experts + `L18` PKM/EB-KLTree; `Silqing-2.0` keeps `1,571` hot slots in `6.122 GiB` VRAM + CPU `AVX-512` pool. |
| **Layer-Wise Bit Allocation** | `L0..5` `ht2` (`2b`), `L6..19` mixed `ht2/ht3/nvfp4`, `L20..23` `ht3/rtr4`; `v_proj`/`o_proj` `lm8/lm6`; tiered `lm_head` (`8b->2b`) | `L0..19` `3.125 bpw` `A_16`, `L20..23` `4.5 bpw`, `L6..17` `BF16` loop-core (`168` tensors), `132` attn `4.5 bpw` | **Direct `Silqing-2.1` upgrade:** `LAMQ` proves `L0..5` experts tolerate `2b` (`ht2`) and `v_proj`/`o_proj`/`lm_head` top-8K rows benefit from `6b–8b`, whereas `Silqing-2.0` spends `3.125 bpw` uniformly on `L0..19`. |
| **KV Cache & Context** | `16/16` 16K multi-needle recall (`20,243` tok); BF16/unquantized KV | `H_8 x Had.16.3` `3bK/3bV` (`3.0625 bpw`, `226.62 MiB` @ `32K`) / `3bK/2bV` (`2.5625 bpw`), `40/40` Passkey | `Silqing-2.0` has `5.22x–6.24x` KV compression with `0`-spill `sm_86` SASS. |
| **Reported Quality** | `78.78%` Macro-4 high-effort (`-2.88 pp` vs `81.66%` BF16; `96.5%` retained); `GSM8K` `effort=0` `96.50%` | `WT2` `+0.0124` nats (`8.071` vs `7.971`), `Countdown` `+0.0009` nats, `GSM8K` `+0.0258` nats vs `FP32` KV | Different eval harnesses (4K-tok high-effort CoT vs `K=3` NLL); `Silqing-2.0` preserves `effort=0` factual recall without router specialization loss. |

---

## 3. Turn-0 Interposition (`SOP-19`/`16`) & Pure-$\mathbb{Q}$ Smith `EV/cost` Ranking (`SOP-22`)

- **Turn-0 (`tools/portal_ingest_interpose.py`):** `3/7` pillars hit (`pure_math_formal` score `2`, `architecture_silicon` score `1`, `optimization_quantization` score `1`), `rag_available: true` (`8` verified archive nodes including `track-s96-beyond-lora-and-inkling2-loop`, `track-s87-universal-higher-order-atlas`, `track-s17-zone-canon-sylvester-inertia`, `track-s126-holoemit-lean436-ptx-avx512`).
- **Pure-$\mathbb{Q}$ Smith `EV/cost` (`tools/forward_unlock_explorer._score_path_smith_pure_q`, `0` floats):**

| Rank | ID | Classes | EV ($\mathbb{Q}$) | Cost ($\mathbb{Q}$) | Smith `EV/cost` | Stage-1 Falsifiable Experiment & `KILL_IF` |
| :---: | :--- | :--- | :---: | :---: | :---: | :--- |
| **1** | **`EXP-Q117a`** | `U-1+U-4` | `25/8` | `3/2` | **`25/12` (`2.0833`)** | Biconnected (`nx.is_biconnected == True`) + pure-`Init` Lean `4.36.0` problem-map invariant core (`Foundation-0/{aletheia,cave-expedition,continuum}`). **`KILL_IF`:** Any articulation point, dangling edge, or `Mathlib` import. |
| **2** | **`EXP-Q117b`** | `U-1+U-2` | `45/16` | `5/2` | **`9/8` (`1.1250`)** | LAMQ layer-sensitivity transfer to `Silqing-2.1` (`2.5 bpw` on `L0..5` experts + `6b–8b` `v_proj`/`o_proj` & top-`8K` `lm_head` vs uniform `3.125 bpw` `L0..19`). **`KILL_IF`:** `WT2` NLL regression `> +0.02` nats or `SECDED` parity failure. |
| **3** | **`EXP-Q117e`** | `U-4+U-5` | `13/8` | `3/2` | **`13/12` (`1.0833`)** | `Foundation-0/aletheia` mutation-audit (`14/14` pattern) + Crossref/Zenodo citation-parity & retraction gate. **`KILL_IF`:** `< 100%` mutant detection or `> 5s` offline audit overhead. |
| **4** | **`EXP-Q117c`** | `U-1+U-3` | `27/16` | `2/1` | **`27/32` (`0.8438`)** | Exact-$\mathbb{Q}$ Sherali–Adams level-1 (`4N/7`, `N >= 11`; `166/29` at `N=10`) Farkas certificates & `FormalAtlas` 8-domain finite-obstruction bridge (`math0` / `quotient-lp-bounds`). **`KILL_IF`:** Non-rational float in certificate or Lean `sorry`. |
| **5** | **`EXP-Q117d`** | `U-2+U-5` | `117/80` | `3/1` | **`39/80` (`0.4875`)** | Flash-aware MoE router + `L18` `int4+fp16` PKM/EB-KLTree split evaluation for `Silqing-3.0` (`< 4 GiB` VRAM edge target). **`KILL_IF`:** `effort=0` factual QA drop `> 3 pp` or NVMe cold-stall `> 0.40`. |
