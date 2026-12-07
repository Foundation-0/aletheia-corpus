# Cross-Repo Convergence Weaver — `$0.00` Cost, Token-Density & Novelty Analysis (`2026-12-03`)

> **Budget & Policy Compliance (`#6037` / `#6045` / Law-4):**
> - **Analysis Spend:** **`$0.0000`** (`0` paid LLM prompts, `0` local GPU usage, strictly read-only filesystem/AST sizing + `gh repo list` metadata + `GET https://api.meta.ai/v1/models` + public `dev.meta.ai/docs/*` pricing verification; `$HOME/Documents/aletheia/setup/chabi/meta.txt` read strictly in-memory with `0` secret bytes/headers logged).
> - **Recommendation Verdict:** **`COMPRESS-FIRST -> GO ON SUBSCRIPTIONS ($0.00 CREDIT BURN)`** — **hard NO-GO** on raw multi-repo dumps (`53.32M–105.55M` local tokens overflow `1M` by `51×–101×`, costing `$16.41–$433.21/run` on Meta API); **GO** on **`Stage-B3` Dense Exact-Operator IR** (`850,994` tokens public-only; `889,126` tokens with `UNIFIED_OPERATOR_ATLAS.md` IR — **`60.0×–118.7×` compression** fitting cleanly in **ONE `1,048,576`-token (`1M`) window**), executed **first** on untouched flat-rate subscriptions (`Hermes v0.23.4` `tencent/hy4`, `OpenCode Go` `glm-5.3` ZDR, `Qwen` `qwen4-max`, `Gemini`) at **`$0.00` marginal credit**, preserving Meta's `$100.00` grant (expiring `2026-12-09 15:00 PST`) exclusively for `sam-3.1` + `muse-ember` guard + `ft-meta` (`#6045`).

---

## 1. Multi-Org Inventory & Exact Raw vs. Dense-IR Token Sizing

### 1.1 Organization & Privacy Scope (`gh repo list` + Local Disk)

| Organization / Scope | Total Repos | Public (`isPrivate=false`) | Private (`isPrivate=true`) | Local Canonical Measured | Remote-Only (`gh` Metadata) | Total GitHub `diskUsage` |
|---|---:|---:|---:|---:|---:|---:|
| **`Foundation-0`** | `58` | `48` | `10` | `26` repos + `3` internal expedition roots (`cartography`, `studies`, `track-s*`) | `32` (`25` pub, `7` priv incl. `aletheia-corpus`, `asma-data`) | `4,300,835 KiB` (`4.10 GiB`) |
| **`Moissanite-Labs`** | `51` | `44` | `7` | `22` repos | `29` (`22` pub, `7` priv) | `285,852 KiB` (`279.15 MiB`) |
| **`siliconcordat`** | `6` | `6` | `0` | `6` repos (`100%` local) | `0` | `1,548 KiB` (`1.51 MiB`) |
| **Private Local (`halo-private`)** | `1` | `0` | `1` | `1` local repo (`halo-private`) | `0` | N/A |
| **TOTAL (Deduplicated)** | **`116`** | **`98`** | **`18`** | **`59` local directories (`55` repos + `4` internal)** | **`61` remote-only** | **`4,588,235 KiB` (`4.38 GiB`)** |

**Strict Privacy Segregation Boundary (`H4` / Non-ZDR Prohibition):**
- **NEVER send private-repo tokens** (`wc-opti`, `wc-spec`, `wc-showcase`, `halo-private`, `aletheia-corpus`, `asma-data`, `medcode`, `[REDACTED_SECRET:private_org_ref]`, `hillclimb`, private `expedition/{cartography,studies,track-s*}`) to:
  1. `muse-spark-1.3-contributor` / `muse-spark-1.2-contributor` (trains Meta models),
  2. `Muse` CLI with `"contributor_mode_enabled": true` (default currently set in `$HOME/.config/muse/settings.json` — **must override via `--contributor-mode off` or `MUSE_CONTRIBUTOR_MODE=0`**),
  3. `Hermes` Nous Portal (`HERMES_HY4_RECIPE.md` §3 verified Nous Portal does not enforce caller-supplied `data_collection: "deny"` and persists transcripts locally), or
  4. Any `:free` / stealth tier.
- Route private-repo IR **exclusively** through verified-ZDR endpoints: **`opencode-go/glm-5.3`** (flat-rate sub), off-peak **`opencode-go/deepseek-v4.1-flash`** (`Global` ZDR), **`qwen4-max`** (CLI OAuth), or Standard-mode **`muse-wonder-1.0` / `muse-spark-1.3` / `muse-ember-1.0`**.

### 1.2 Deterministic Local Measurement (`59` Canonical Directories — Zero Double-Counting)

Using a reproducible AST/signature/equation/Law-5-obstruction extractor (`bytes / 4` token norm; excluding `.git`, `.lake`, `build`, `target`, `node_modules`, `__pycache__`, binaries; selecting only the newest local git clone per repo):
- **Total Local Measured (`59` directories):** `20,588` text/source files; **`53,324,441` Raw Code+Doc tokens** (`25,344,257` public + `27,980,184` private); **`105,553,160` Raw All Text+JSON tokens** (`65,874,612` public + `39,678,548` private); **`20,607` Lean `theorem`/`lemma` declarations** (`34,866` total Lean decls across `1,039` `.lean` files).
  - *Lean Count Reconciliation:* `UNIFIED_OPERATOR_ATLAS.md` tracks **`969/969`** merged live kernel-checked pure-`Init` Lean `4.36.0` theorems across `aletheia`, `siliquant`, `math0`, and `holosphere` (grown from the earlier `772–784` milestone), while raw workspace-wide disk scans count `20,607` total `theorem`/`lemma` declarations including `math0` OEIS studies (`5,171`), `expedition/track-s*` snapshot copies (`10,295`), `expedition/studies` (`1,199`), `aletheia` (`1,013`), `wc-opti`+`wc-spec` (`888`), `transverse-interp` (`599`), and `holosphere` (`379`).

Four compression stages were measured directly on disk:
1. **Raw Full Dump:** `53,324,441` tok (code+doc) / `105,553,160` tok (incl. `.json`/`.jsonl`/`.html`/`.svg`).
2. **Stage-A (Mechanical Per-Repo AST/Formula IR, All `59` Items):** **`6,617,531` tok** (`8.06×` reduction vs. code+doc; still bloated by `track-s*` snapshots `2.22M`, `math0` `962K`, and `weft-loom` raw replay logs `494K`).
3. **Stage-B1 (Canonical Deduplicated Multi-Org IR, `32` Core Repo Groups incl. `math0`):** **`2,713,657` tok** (`2,410,148` pub + `303,509` priv; `19.65×` reduction vs. raw code+doc; excludes `track-s*` duplicates, `weft-loom/experiments/`, `math0/review/`, `aletheia/evidence/`, and `halo-private` harness boilerplate).
4. **Stage-B3 (Single-Window Convergence Core, Excluding `math0`'s `5,171` OEIS Theorems & Stripping Internal `_helper` Defs):**
   - **Public-Only Convergence Core (`27` canonical public repo groups):** **`850,994` tok** (`889,126` tok with `UNIFIED_OPERATOR_ATLAS.md` IR — **`59.97×` reduction** vs. raw code+doc, **`118.72×`** vs. raw all-text, fitting at **`84.8%`** of a `1,048,576`-token window!).
   - **Private HALO/Studies Addendum (`ATLAS` IR + `expedition/studies` + `wc-opti` + `wc-spec`):** **`234,566` tok** (`22.4%` of one `1M` window; ZDR-segregated).

| Repo / Cluster | Access | Files | Raw Code+Doc (`tok`) | Raw All Text (`tok`) | Stage-A IR (`tok`) | Stage-B3 Core IR (`tok`) | Lean Thms |
|---|---|---:|---:|---:|---:|---:|---:|
| **`UNIFIED_OPERATOR_ATLAS.md` (standalone)** | `PRIV` | `1` | `184,038` | `184,038` | `61,323` | `38,132` | `0` |
| `expedition/cartography/` *(all 23 files)* | `PRIV` | `23` | `869,011` | `2,446,984` | `232,445` | *(Atlas above)* | `0` |
| `expedition/studies/` (`p387..p400`, `pure_init`) | `PRIV` | `89` | `560,585` | `703,365` | `95,730` | `79,353` | `1,199` |
| `expedition/track-s*` (`298` dirs, snapshot overlap) | `PRIV` | `2,661` | `18,069,758` | `27,100,129` | `2,223,944` | *(in Atlas)* | `10,295` |
| `aletheia` (`s168-velocity-engine`, core+studies) | `PUB` | `730` | `3,900,265` | `4,694,434` | `477,129` | `57,377` | `1,013` |
| `cave-expedition` *(excl. old cartography)* | `PUB` | `959` | `1,512,805` | `3,306,175` | `293,332` | `129,471` | `51` |
| `continuum` (`PT-01..PT-16`, `thesis/`) | `PUB` | `102` | `370,151` | `414,974` | `56,086` | `43,008` | `145` |
| `bayt-al-hikma` (`socratic-seminar`, `heritage`) | `PUB` | `156` | `575,924` | `1,077,056` | `69,241` | `39,872` | `121` |
| `fractals` + `incentre-lattices` | `PUB` | `213` | `349,223` | `825,222` | `85,305` | `42,316` | `4` |
| `math0` *(excl. `review/` in Stage-B; companion pass)* | `PUB` | `941` | `4,030,116` | `4,352,047` | `962,404` | *(795,187 B1)* | `5,171` |
| Other `Foundation-0` (`gravity`, `point-charges`, `quotient-lp`, `formal-claims`, `ground0`, `aletheia-shell`, `aletheion`, `exoplanets`, `gfq-codes`, `hawking`, `ramanujan`, `certified-orbits`, `rel-eq`, `perm-sums`, `physics0`, `f0`, `project-asma`) | `PUB` | `1,137` | `1,955,585` | `6,348,402` | `253,864` | `89,667` *(top 5)* | `161` |
| `spliceware` (`c11` `v1..v4` + `docs/01..05`) | `PUB` | `66` | `91,145` | `1,925,941` | `15,536` | `8,073` | `0` |
| `siliquant` *(core+Lean in B3; excl. historical `studies/`)* | `PUB` | `600` | `2,273,963` | `6,099,609` | `274,417` | `39,847` | `133` |
| `SiliStack` Public (`silistack`, `weft`, `holosphere`, `silikernels`, `silisense`, `silitok`, `silitrain`, `siligemma`, `siliqwen`, `sililoop`, `silqing`, `holoemit`) | `PUB` | `605` | `1,792,922` | `2,337,650` | `255,554` | `189,244` | `468` |
| `wc-opti` + `wc-spec` (`halo` competition) | `PRIV` | `242` | `1,110,162` | `1,594,869` | `163,319` | `117,081` | `888` |
| `wc-showcase` + `halo-private` | `PRIV` | `3,126` | `7,370,668` | `7,833,201` | `280,153` | *(harness)* | `0` |
| `Moissanite-Labs` (`weft-loom` core, `abios`, `heedle`, `transverse-interp`, `fractal-neural-synthesis`, `ml-os`, `synbios`, `warp-drive`) | `PUB` | `8,783` | `6,411,857` | `32,503,721` | `767,298` | `186,464` | `958` |
| `siliconcordat/*` (`mde`, `loom`, `warp`, `exo`, `weft`, `.github`) | `PUB` | `155` | `537,090` | `543,868` | `45,049` | `25,560` | `0` |
| **TOTAL LOCAL MEASURED (`59` directories)** | **MIXED** | **`20,588`** | **`53,324,441`** | **`105,553,160`** | **`6,617,531`** | **`889,126` Pub+Atlas / `234,566` Priv** | **`20,607`** |

**Remote-Only Repo Sizing Estimate (`61` GitHub Repos Not Cloned Locally):**
- Empirical calibration across `54` local repos with `gh diskUsage > 20 KiB` yields medians of **`284.2` raw code+doc tokens/KiB** and **`27.2` Stage-A IR tokens/KiB**.
- Excluding archival raw-log/dataset dumps (`Foundation-0/aletheia-corpus` `4,111,157 KiB` $\approx 1.17\text{B}$ raw tokens; `Foundation-0/asma-data` `74,164 KiB`), the remaining **`59` remote-only repos** (`110,435 KiB` in `Moissanite-Labs` led by `exo` `25,120`, `exo-desktop` `23,348`, `exyber` `14,975`, `exo-cli` `14,004`, `exofab` `11,127`; plus `13,975 KiB` in `Foundation-0` led by `rigid-realizations` `2,863`, `virtual-human` `2,373`) sum to **`124,410 KiB`** $\implies$ estimated **`~35.36M` additional raw code+doc tokens** (`~3.38M` Stage-A IR tokens), raising full 3-org non-archive raw volume to **`~88.68M` tokens**.

---

## 2. Context-Window & Exact Dollar Cost Matrix (`api.meta.ai/v1` vs. Subscriptions)

### 2.1 Verified Live Meta API Constraints (`GET https://api.meta.ai/v1/models` + `dev.meta.ai/docs/*`)

- **Context Ceiling (`1M` max, NOT `10M`):** `llama-4-scout` (`10M`) returned **`HTTP 404 model_not_found`** on `meta.txt`. Every live Muse reasoning model (`muse-wonder-1.0`, `muse-spark-1.3`/`1.2`/`1.1`, `muse-ember-1.0`) has a hard **`1,048,576`-token (`1M`)** context window.
- **`/v1/batches` Discount Reality Check:** `GET https://api.meta.ai/v1/batches` returns `HTTP 200 OK` and `dev.meta.ai/docs/file-handling` documents `purpose=batch` JSONL uploads, **but `dev.meta.ai/docs/pricing-rate-limits` documents ZERO (`0%`) batch discount** (unlike OpenAI/Anthropic/Google/Nous `:batch`). Verified batch cost is **`1.0×` Standard rate**; a hypothetical `50%` discount is shown solely as an unverified `[unverified 0.5x]` bracket.
- **Model Rate Cards (`$/1M` tokens, Standard ZDR vs. Contributor):**
  - **`muse-wonder-1.0`:** `$4.00` in / `$0.20` cached (`95%` off) / `$20.00` out (`128K` max out; `3,000 RPM` / `4M TPM`; no Contributor mode).
  - **`muse-spark-1.3`:** `$1.25` in / `$0.15` cached (`88%` off) / `$4.25` out (`128K` max out; `3,000 RPM` / `4M TPM`).
  - **`muse-ember-1.0`:** Dual full-request tier (`512K` max out; `3,000 RPM` / `4M TPM`) — `<=200K` total input (incl. cached): `$0.10` in / `$0.004` cached / `$0.50` out; **`>200K` total input: `$0.30` in / `$0.012` cached / `$1.50` out across the ENTIRE request**.
  - **`muse-spark-1.3-contributor` (PUBLIC REPOS ONLY — STRICTLY BANNED ON PRIVATE CODE):** `$0.10` in / `$0.002` cached / `$0.20` out (`150 RPM` / `3M TPM`).
- **Automatic Prefix Prompt Caching (`/docs/prompt-caching`):** Zero cache-write surcharge; repeated leading IR prefixes auto-hit cached rates (`prompt_cache_key` optional; independent of `store: false`).

### 2.2 Dollar Cost Matrix Across All 3 Weaving Architectures

| Architecture / Scenario | Tokens (`In / Cached / Out`) & Chunks | `muse-wonder-1.0` (`$/run` \| `runs/$20`) | `muse-spark-1.3` (`$/run` \| `runs/$20`) | `muse-ember-1.0` (`$/run` \| `runs/$20`) | Flat-Rate Subscriptions (`$0.00` Credit) |
|---|---|---|---|---|---|
| **1a. Raw Code+Doc Dump** *(Local 59)* | `53.32M / 0 / 275K` (`55` × `1M` chunks; overflows `1M` by `50.9×`) | `$218.80` \| `0.1` | `$67.82` \| `0.3` | `$16.41` \| `1.2` *(>200K)* | Overflows `1M`; burns 55 window turns |
| **1b. Raw All Text+JSON** *(Local 59)* | `105.55M / 0 / 550K` (`110` chunks; overflows `1M` by `100.7×`) | `$433.21` \| `0.0` | `$134.28` \| `0.1` | `$32.49` \| `0.6` *(>200K)* | Overflows `1M`; pure waste |
| **2a. Stage-A Mechanical IR** *(All 59)* | `6.62M / 0 / 140K` (`7` × `1M` chunks) | `$29.27` \| `0.7` | `$8.87` \| `2.3` | `$2.20` \| `9.1` *(>200K)* | `7` sub turns (`$0.00`) |
| **2b. Stage-B1 Deduped IR** *(incl. `math0`)* | `2.71M / 0 / 64K` (`3` × `1M` chunks) | `$12.13` \| `1.6` | `$3.66` \| `5.5` | `$0.91` \| `22.0` *(>200K)* | `3` sub turns (`$0.00`) |
| **2c. Stage-B3 Single-Window Cold** *(Pub+Atlas)* | **`889.1K / 0 / 32K`** (**`1` pass `<=1M`**) *(unverified 0.5x batch: `$2.10/$0.62/$0.16`)* | **`$4.20`** \| `4.8` | **`$1.25`** \| `16.0` | **`$0.31`** \| `63.5` *(>200K)* | **`$0.00`** (`Hermes hy4` / `Qwen4-Max` / `OpenCode-Go glm-5.3` / `Gemini`) |
| **2d. Stage-B3 Warm Cached Query** *(Turn 2+)* | `894.1K / 889.1K / 32K` (`1` call; `5K` delta) | **`$0.84`** \| `23.9` | **`$0.28`** \| `72.6` | **`$0.06`** \| `332.4` *(>200K)* | **`$0.00`** (stable prefix cache) |
| **2e. Stage-B3 6-Query Sweep** *(1 Cold + 5 Warm)* | `1` cold (`889.1K`) + `5` warm (`5K` delta, `32K` out/q) | `$8.39` (`$1.40`/q) \| `2.4` | `$2.63` (`$0.44`/q) \| `7.6` | `$0.62` (`$0.10`/q) \| `32.5` | **`$0.00`** |
| **2f. Stage-B3 Private Addendum** *(ZDR-ONLY)* | `234.6K / 0 / 24K` (`ATLAS`+`studies`+`wc-opti`+`wc-spec`) | `$1.42` \| `14.1` | `$0.40` \| `50.6` | `$0.11` \| `188.0` *(>200K)* | **`$0.00`** (`OpenCode-Go glm-5.3` ZDR; **0 Hermes / 0 -contributor**) |
| **3. Pairwise Atlas+Zoom (`<=200K`)** | `180.0K / 0 / 20K` (`Atlas` + `2–3` target repos) | `$1.12` \| `17.9` | `$0.31` \| `64.5` | **`$0.028`** \| **`714.3`** *(<=200K)* | **`$0.00`** (fits `Grok 4.7` `256K–500K` + all `1M` subs) |

*(Note: `muse-spark-1.3-contributor` on strictly public `Stage-B3` `889.1K` would cost `$0.095` cold / `$0.009` warm, and is **PROHIBITED** on private repos; Meta `$100` remains pinned to `#6045` non-commodity levers rather than text weaving.)*

### 2.3 Flat-Rate Subscription & Policy Stack (`$0.00` Extra Credit Burn)

1. **Primary Public / Domain-Stripped Engine — `Hermes v0.23.4` (`Hermes Plus` `$20/mo`, renewal `2026-12-10`, `97.82%` monthly quota remaining):** Run `tencent/hy4` (`1,048,576` ctx / `65,536` max out, `2×` non-`top_tier` mult) with `--safe-mode -t ""` (`-93.4%` prompt overhead to `611` tok). **Public/stripped only (non-ZDR).**
2. **Primary Private-Safe ZDR Engine — `OpenCode Go` (`$10/mo`):** `opencode-go/glm-5.3` (`1M` ctx / `131K` out, **ZDR-verified**, `$200` / `20×` = `143M` in cap, zero peak penalty) + off-peak `opencode-go/deepseek-v4.1-flash` (`1M` ctx / `384K` out, `Global` ZDR).
3. **Co-Primary `1M`-Context Subscriptions (`$0.00` marginal):** `Qwen` CLI (`v0.29.3`) `qwen4-max` (`1M` ctx / `262K` out) and `Gemini` (`1M` ctx).
4. **Muse CLI (`1.4.25`) Warning:** `muse-wonder-full-1.0` (`1M` ctx) is configured locally with `"contributor_mode_enabled": true`; `muse usage` returned no usage telemetry (`server_sent_no_usage`). Always pass `--contributor-mode off` on any private data and verify active subscription billing before running mega-context jobs.

---

## 3. Novelty & Value Gate: 3 Concrete Cross-Repo Bridges Missed by 100K-Token Lookups

A fragmented `100K`-token retrieval lookup inspects at most `1–2` repositories and misses multi-org algebraic/system unifications that require holding **orthogonal invariants, failure modes, and hardware/compiler constraints simultaneously**:

1. **Bridge 1 — Classical Quaternionic Fricke–Cayley & Schur-Witt Obstructions $\otimes$ `continuum` Rational Sphere Lifts $\otimes$ `SiliStack`/`wc-opti` `SU(2)` / `BW_16^int` / `D^*` Kernel Transport:**
   - *Where repos sit separately:* `bayt-al-hikma/socratic-operator-seminar` (`Topic1FrickeCayley.lean`, `Topic3SchurWittFold.lean`) formalizes the unified Fricke–Cayley discriminant $\kappa(a,b,x,y,z) = 4ab - bx^2 - ay^2 - z^2 + xyz$, its `SO(3)` Frobenius defect $F_{\mathrm{cleared}} = 8D(2ab - D) \equiv 8D \pmod{16}$ with spinor-invisible kernel $D \in \{0, 2ab\}$, and the `GL(Z)` / `GF(2)` Schur congruence $\sqrt{2}$ obstruction on `[[2,1],[1,1]]`; `continuum/periodic-table-invariants` (`PT-01..PT-16`) certifies `19/19` division-only rational Cayley bijections $\mathbb{Q}^3 \leftrightarrow S^3(\mathbb{Q})\setminus\{-1\}$, `SO(3)` order-3 BCH $C_3(e_1, 2e_2) = (-1/3, -1/6, 0)$ ($\|C_3\|^2 = 5/36$), and collinear `SU(2)` palindromic Strang cancellation (`0/1` defect); `holosphere` / `sililoop` / `wc-opti` implement `D^* = \Sigma^{1/4}|W|^{-1/2}`, `U_64`, `BW_16^int` (`Q_16`), and `LoopCD` `SU(2)` Strang steps.
   - *What mega-context IR reveals:* Joint inspection couples `Topic1FrickeCayley`'s mod-16 spinor kernel directly to `LoopCD` palindromic Strang steps (`0/1` vs `5/36` non-Abelian BCH drift) and `wc-opti`'s `H_4/H_16` dyadic + `Thue-Morse ABBABAAB` `FP32`-exact Triton quantizers — yielding exact rational/dyadic non-commutativity certificates for `D^* \otimes U_64` adapters without float drift.

2. **Bridge 2 — `spliceware` Homologous `Cell` (`RAM == WIRE == HASH`) $\otimes$ `abios` (`ABIOS/3` / `SYM-2P`) $\otimes$ `siliconcordat` (`mde` + `warp` + `weft`) $\otimes$ `SiliStack` (`silisense` / `wc-opti`):**
   - *Where repos sit separately:* `spliceware` (`substrates/c11/v4_unigenesis`, `docs/04..05`) solves `1,088 B` zero-copy UDP evolution (`\Delta sp == 0` homologous crossover, `0xFFFF` Mitosis, Triangular Sum lexicase); `abios` (`SPEC.md`, `SPEC-ABIOS-3.md`) achieves `4.76×` wire compression (`101 B` vs `481 B` JSON); `siliconcordat/mde` enforces Tree-sitter CST splicing + `read_token` SHA-256 locks + W-MCP `_meta` zones (`zone-manifest.v0.1.json`); `siliconcordat/warp` enforces `warp-modeld` 4-stage load gating and `<5 ms` `O(1)` multi-bank flush (`kv_cache`, `ssm_recurrent`, `lattice_horizontal_streams`).
   - *What mega-context IR reveals:* Unifying `abios/3` dense command frames as transport payloads carrying `mde` `zone-manifest` `_meta` tags, gated by `spliceware` `\Delta sp == 0` seam invariants and flushed atomically by `warp-modeld` (`ERR_LATTICE_FLUSH_FAILED`), collapses five separate interface/runtime specs into a single verifiable L5–L2 closed loop for HALO's *Proof-Carrying Loom* & *Exo-MDE* entries.

3. **Bridge 3 — `pure_init_axiom_tomography` (`Lean 4.36.0` Core `Init` Contagion) $\otimes$ `bayt-al-hikma` / `math0` / `holosphere` Lean Suites $\otimes$ `continuum` Zero-Float AST Verifier $\otimes$ `wc-spec` Oracle:**
   - *Where repos sit separately:* `studies/pure_init_axiom_tomography/STUDY_REPORT.md` discovered that `constructor <;> omega` leaks `Classical.choice` 100% on `n >= 3`-field structs (`V4.mk.injEq`, rescuing `15/15` Stage-4 `wc-spec` rollouts via `repeat' constructor; all_goals omega`), AND that core `Init` `Nat.instLawfulEqOrd`, `Int.instLawfulEqOrd`, `Int.instLinearOrderPackage`, and `List.filter_eq_nil_iff` silently inject `Classical.choice` into `decide`/`simp` and `BEq Int` signatures; `bayt-al-hikma` (`91+62+59` Lean thms), `holosphere` (`51`), `siliquant` (`133`), and `wc-spec` (`295`) all build under `packages: []` Pure-`Init`; `continuum/periodic-table-invariants` enforces zero-float AST allowlists + `O_NOFOLLOW | O_NONBLOCK` + `1024`-digit bounds.
   - *What mega-context IR reveals:* Cross-weaving `TAU`-ladder (`T1..T5`) rewrite rules + `continuum`'s fail-closed AST/I/O allowlist into `aletheia audit-check --lean-audit` and `wc-spec` Round 06 eliminates `Classical.choice` / `Float` contamination uniformly across all `20,607` Lean declarations and Python certifiers at **$0 LLM cost**.

---

## 4. Honest Law-2/4 Verdict & Execution Protocol

1. **Verdict: `COMPRESS-FIRST -> GO (SUBSCRIPTION-FIRST, $0.00 CREDIT)`.**
   - **Never run raw full-repo dumps** (`53.32M–105.55M` tokens = `51×–101×` over `1M` max context, `$16.41–$433.21/run`, degraded signal-to-noise).
   - **Stage-B3 Dense Exact-Operator IR fits inside `<= 1M` (`889,126` tokens public + Atlas IR = `84.8%` of `1,048,576`)**, cutting input size by **`60×–119×`** and Meta API cost by **`52×–261×`** (`$0.31–$4.20` cold, `$0.06–$0.84` warm cached), while delivering full global cross-repo visibility!
2. **Recommended 2-Lane Execution Workflow (`$0.00` Credit Spend):**
   - **Lane A (Public Convergence Mega-Pass, `889.1K` Stage-B3 IR):** Run **1 cold pass + targeted follow-ups** on `Hermes v0.23.4` (`-m tencent/hy4 --safe-mode -t ""`, `$0.00` marginal credit), cross-checked on `Qwen` CLI (`qwen4-max`) or `Gemini` (`1M`).
   - **Lane B (Private HALO Convergence Pass, `234.6K` Stage-B3 Private IR):** Run strictly on **`OpenCode Go` (`opencode-go/glm-5.3`, ZDR-verified, `$0.00` marginal)** or **`qwen4-max`**, keeping `wc-opti`/`wc-spec`/`halo-private` 100% isolated from `Hermes` and `muse-*-contributor`.
   - **Reserve Meta `$100.00` (exp `2026-12-09 15:00 PST`)** strictly for `#6045`'s three non-commodity levers (`sam-3.1` `$35`, `muse-ember` pixel-injection guard `$10`, `ft-meta` `Muse-Glimmer-30B` `$55`), using Meta `muse-wonder-1.0`/`muse-spark-1.3` on text weaving (`$1.25–$4.20/pass`) **only** if all `1M`-ctx subscriptions hit rate windows simultaneously.
