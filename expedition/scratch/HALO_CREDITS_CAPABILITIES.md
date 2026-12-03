# HALO Credits Capabilities & Strategic ROI Guide: Firecrawl, OpenRouter & Nebius

> **Audit Scope & Hygiene:** Verified via strictly read-only, `$0.00`-spend `GET` metadata probes on `2026-12-03 UTC` (CPU-only). Zero API key characters, prefixes, suffixes, lengths, hashes, or account identifiers are stored or logged anywhere in this document. Zero Anthropic/Claude models are recommended (`H4`).

---

## 1. Executive Probe Ledger (`$0.00` Spend, All Live HTTP `200 OK`)

| Provider | Auth / Metadata Probe Result | Verified Balance / Quota & Expiration | Key Plan / Rate Constraints | Primary Strategic Role in HALO |
|---|---|---|---|---|
| **Firecrawl (`v2`)** | `200 OK` across all `9` read-only endpoints (`/v2/team/credit-usage`, `/queue-status`, `/token-usage`, `/historical`, `/activity`, `/crawl/active`, `/monitor`, `/parse/formats`) | **`11,400` credits remaining** (`1,000` monthly plan credits + `10,400` partner/bonus credits; `0` credits used Sep–Dec 2026; legacy `/extract` token pool `171,000` / `15,000` plan; cycle `2026-12-03` → `2027-01-03 UTC`; partner credits expire `3` months post-apply) | **Free-plan limits remain active:** `2` concurrent browsers (`maxConcurrency: 2`), `10 req/min` (`/scrape`, `/map`, `/search`), `2 req/min` (`/crawl`, `/agent`, `/interact`). **Deprecation:** `/v2/extract` is removed **Dec 10, 2026 15:00 UTC** (use `/v2/scrape` JSON mode or `/v2/agent`). | **Zero-cost Research/Gov Indexes**, **Alexandria** source-of-record tool discovery, layout-grounded **`/v2/parse`** PDF (`blocks` + `markdownSpan`), and fresh post-cutoff Lean/formal-math harvesting (`firecrawl` track). |
| **OpenRouter** | `200 OK` across `/api/v1/auth/key`, `/credits`, `/models` (`368` text-default / `466` `/models/count` / `468` catalog; **`437` non-Anthropic**), `/providers` (`126`), `/rerank/models` (`12`), `/tools` (`11`), `/benchmarks` (`1,857`), `/models?output_modalities=decisions` (`46`) | **`auth/key`:** `limit = $15.00`, `limit_remaining = $15.00`, `usage = $0.00`, `effective_budget.scope = "key_limit"`, `is_free_tier = false`, `free_model_daily_requests = 50/50`, **`expires_at = 2027-01-02T05:40:00Z`**. **`/credits`:** purchased balance `total_credits = $5.00`, `total_usage = $2.7255` (`$2.2745` personal remainder).* | **Strict Scarce-Data Rule:** Do **not** spend OpenRouter on generic chat/synthesis or local-runnable embeddings. Reserve `$15` strictly for scarce cross-provider telemetry, 100B–2.8T+ `top_logprobs` tomography, OCR PDF fallback, `Decisions` / `Rerank`, `Sonar`, and `Broadcast` (`openrouter` track). | Scarce-data hub: live quantization/throughput telemetry, black-box `top_logprobs`, scanned PDF OCR (`mistral-ocr`), calibrated `Decisions`, `Rerank`, `Broadcast` (`openrouter` track). |
| **Nebius (`Token Factory` + `AI Cloud`)** | `200 OK` on `api.tokenfactory.nebius.com/v1/models` & legacy `api.studio.nebius.com/v1/models` (`25` models), `/v1/fine_tuning/models/spec-draft` (`36` models), `/v0/dedicated_endpoints/templates` (`66` templates), `/v1/fine_tuning/jobs` (`0`), `/v0/dedicated_endpoints` (`0`), `/v1/datasets` (`2` demo), `/v1/files` (`0`), `/v1/operations` (`0`) | **`$150` HALO Builders Allocation:** **`$100` + `+$25` Token Factory** (managed API/FT/spec-draft) + **`$25` Nebius AI Cloud** (raw GPU VMs/K8s). *Note:* Token Factory API exposes no read-only USD balance endpoint; verify exact USD split in the web console (`Organisation -> Usage`). | **Sandboxes (`ConTree`) check:** `/sandboxes/v1/whoami` returned `200 OK` with `Project` header, confirming **all sandbox permissions (`import`, `spawn`, `spawn_disposable`, `list`) are currently `False`** (Beta opt-in required). Token Factory does **not** grant SSH/Docker GPU access (only AI Cloud does). | **`wc-spec`** mass Pure-`Init` Lean trace synthesis (`$75–$90` TF) + `eagle3_original` spec-draft / managed SFT (`$25–$45` TF) + **`wc-opti`** B200/H200 Docker kernel burst (`$25` AI Cloud, `nebius` track). |

*\*OpenRouter Balance Verification Note:* `GET /api/v1/credits` strictly reports user-purchased lifetime credits (`$5.00 - $2.7255 = $2.2745`), whereas `GET /api/v1/auth/key` shows the HALO key's `limit_remaining = $15.00` (`expires_at = 2027-01-02T05:40:00Z`). On the first small live request (`~$0.001`), inspect `GET /api/v1/credits` (`total_usage`) vs `GET /api/v1/auth/key` (`usage`) to confirm whether promo spend draws from a separate `$15` promo pool or caps at the `$2.27` purchased balance if unredeemed on the credit pool.

### Operational Gotcha: UTF-8 BOM in Credential Files
All three local `.txt` credential files (`chabi/firecrawl.txt`, `chabi/openrouter.txt`, `chabi/nebius.txt`) begin with a UTF-8 Byte Order Mark (`\xef\xbb\xbf`). Python's `http.client` raises `UnicodeEncodeError` if a raw BOM enters an HTTP `Authorization` header. All scripts reading `chabi/*.txt` **must** read read-only with `encoding="utf-8-sig"` and `.strip()` in memory (never modifying `chabi/`).

---

## 2. Demystifying Nebius (`$150`): Token Factory vs. AI Cloud vs. Sandboxes

Nebius splits its ecosystem across **three distinct products** with completely different billing, interfaces, and HALO applicability:

| Nebius Product | Base URL / Access | What Our `$150` Unlocks | What It Actually Does | Can It Run `wc-opti` / `whitehalo` Docker? |
|---|---|---|---|---|
| **1. Nebius Token Factory** *(formerly Nebius AI Studio; `api.studio.nebius.com` aliases `api.tokenfactory.nebius.com`)* | `https://api.tokenfactory.nebius.com/v1/` (OpenAI-compatible REST) | **`$125`** (`$100` base + `+$25` TF grant) | **Managed serverless & dedicated LLM inference (`25` live models)**, **Batch / Data Lab SQL pipelines** (`/v1/datasets`, `/v1/operations`), **Managed SFT/LoRA fine-tuning** (`/v1/fine_tuning/jobs`), **Custom Speculator training** (`/v1/fine_tuning/models/spec-draft`), **Dedicated GPU deployments** (`66` templates across `H100`/`H200`/`B200`/`B300`), Embeddings, & Rerank. | **No.** Managed API only; no SSH, no custom Triton kernels, no `whitehalo` `compare.py` runner. |
| **2. Nebius AI Cloud** | Nebius Cloud Console / CLI (`console.nebius.com`, VMs & K8s) | **`$25`** (via Builders Program) | **Raw GPU VMs & Managed Kubernetes** (`x86_64` Linux, Docker `--gpus all`, free egress, per-second billing): **H100** (`~$4.50/hr` on-demand, `~$0.79–$1.25/hr` spot), **H200** (`~$5.40/hr` on-demand, `~$0.79–$1.80/hr` spot), **B200** (`~$8.50/hr` on-demand, `~$0.99–$1.70/hr` spot), **B300** (`~$9.50/hr` on-demand, `~$0.99–$4.00/hr` spot). | **Yes!** Directly runs `wc-opti`'s `infra/nebius_run.sh` (`public.ecr.aws/whitecircle/halo:hopper-1.3.0` / `blackwell-1.3.0`). |
| **3. Nebius Sandboxes (`ConTree`)** | `https://api.tokenfactory.nebius.com/sandboxes/v1/` (requires `Project` header) | **$0 / Disabled** *(Beta opt-in required)* | Container-image VM sandboxes for isolated agent execution & filesystem branching (`50` max concurrency, `3600s` max timeout, `12 GiB` layer cap). | **No (currently disabled):** Live `/whoami` verified all action permissions (`import`, `spawn`, `spawn_disposable`, `list`, `cancel`) are `False`. |

### 2.1 Live Verified Nebius Token Factory Inventory (`25` Serverless Models + `66` Dedicated + `36` Spec-Draft)

1. **Exact HALO Competition Models Live on Serverless `/v1/models` (`25` total):**
   - `thinkingmachines/Inkling-2-Small` *(also Dedicated `gpu-b300-sxm[2]@eu-west2`, `594.1B`, `1048k` ctx)*
   - `meta-models/muse-spark-open` *(also Dedicated `gpu-b300-sxm[4]@us-north1`, `816B`, `1048k` ctx)*
   - `nvidia/Nemotron-3.5-Super-VL` (`121B`, `1024k` ctx, Dedicated `b300-sxm[2]`), `nvidia/Nemotron-3_5-Lightning` (`30B`, `1024k` ctx, Dedicated `h200-sxm[1]`), `nvidia/nemotron-3-super-120b-a12b` (`120B`, `256k` ctx, Dedicated `b200-sxm[2]`), `nvidia/Nemotron-3-Ultra-550b-a55b` (`550B`, `1024k` ctx, Dedicated `b200-sxm[4,8]`), `nvidia/NVIDIA-Nemotron-3-Nano-30B-A3B` (`30B`, `262k` ctx)
   - `openai/gpt-oss-120b` *(base + `-fast` Dedicated `h100`/`h200`)*
   - **Frontier Non-Claude Teachers & Coders:** `deepseek-ai/DeepSeek-V4-Pro-0813` (`1.7T`), `deepseek-ai/DeepSeek-V4.1-Flash-1017` + `-fast` (`763B`), `zai-org/GLM-5.4`, `zai-org/GLM-5.3`, `zai-org/GLM-5.3-Flash` (`320B`), `zai-org/GLM-5.2` (`750B`), `moonshotai/Kimi-K3.1-Pro` (`2.8T`), `moonshotai/Kimi-K3` (`2.8T`), `MiniMaxAI/MiniMax-M3` (`428B`), `MiniMaxAI/MiniMax-M3.1-Flash`, `Qwen/Qwen3.8-27B`, `Qwen/Qwen3-30B-A3B-Instruct-2507`, `NousResearch/Hermes-4-405B`, `google/gemma-3-27b-it`, `reflection/beam` (`501.3B`), `Qwen/Qwen3-Embedding-8B`.
2. **Managed Post-Training (`/v1/fine_tuning/jobs`, Context up to `131,072`, W&B + Direct HF Auto-Push):**
   - Supports **Full Fine-Tuning** on `google/gemma-4-E2B-it`, `google/gemma-4-E4B-it`, `google/gemma-4-31B-it`, `Qwen/Qwen3.5-27B`, `Qwen/Qwen3.6-27B`.
   - Supports **LoRA + Full Fine-Tuning** on `unsloth/gpt-oss-20b-BF16`, `unsloth/gpt-oss-120b-BF16`, `Qwen/Qwen3-235B-A22B*`, `Qwen/Qwen3-Coder-30B-A3B-Instruct`, `Qwen/Qwen3-Coder-480B-A35B-Instruct`, `Qwen/Qwen3-30B-A3B*`, `Qwen/Qwen3-*` dense/base (`0.6B`–`32B`), `Qwen2.5-*` (`0.5B`–`72B`), and `Llama-3.1/3.2/3.3`.
3. **Custom Speculator Training (`/v1/fine_tuning/models/spec-draft`, `36` Models Live):**
   - Trains `eagle3` or `eagle3_original` (vLLM-portable `model.safetensors`, `1..7` speculative decoding heads, KL/LK loss) from pretokenized JSONL (`input_ids`, `attention_mask`, `labels`).
   - Fixed per-job drafter pricing verified live: **`$5.00` small** (`openai/gpt-oss-20b`, `zai-org/GLM-4.7-Flash` BF16/FP8/NVFP4, `Qwen3.5-35B-A3B`, `Qwen3.6-35B-A3B`, `Qwen3-Coder-30B-A3B-Instruct`), **`$6.00` medium** (`openai/gpt-oss-120b`, `nvidia/GLM-4.7-NVFP4`, `Qwen3.5-122B-A10B`, `MiniMax-M2.5/2.7`), **`$9.00` large** (`Qwen3.5-397B-A17B` BF16/FP8/NVFP4).

### 2.2 Highest-ROI Nebius Deployment Plan (`$125` Token Factory + `$25` AI Cloud → `nebius` Partner Track)

1. **`wc-spec` High-Throughput Pure-`Init` Lean 4.36.0 Trajectory & Adversarial Spec Synthesis (`$75–$90` Token Factory):**
   - Pair Nebius serverless teachers (`deepseek-ai/DeepSeek-V4.1-Flash-1017`, `zai-org/GLM-5.3-Flash`, `Qwen/Qwen3.8-27B`, `thinkingmachines/Inkling-2-Small`) + **Data Lab SQL curation** to synthesize:
     - Multi-tactic Pure-`Init` proof trajectories and failed-tactic repair pairs seeded from `Foundation-0/ground0` (`4,266` verified pairs) and collaborator harnesses.
     - Adversarial `R1–R5` specification-auditing negatives (vacuous hypotheses, `sorry` / `Classical.choice` / `native_decide` traps, statement rewrites).
   - **Mandatory Verification Gate:** Every generated Lean candidate must pass our **local CPU Lean 4.36.0 kernel + `collectAxioms` + `R1–R5` oracle (`0.0%` false-pass)** and strict AST/13-gram disjointness checks before entering training. At `~$0.14–$0.50/M` tokens, `$80` yields **150M–500M+ tokens** of verified formal traces.
2. **`wc-spec` Custom Speculator (`eagle3_original`) or Managed SFT Baseline (`$25–$45` Token Factory):**
   - Option A (**High Novelty / Speedup**): Spend `$5–$10` training an `eagle3_original` speculator on `openai/gpt-oss-20b` or `zai-org/GLM-4.7-Flash` over our verified Lean tactic distribution, yielding portable vLLM speculative decoding speedup for RLVR rollouts / inference.
   - Option B (**Clean SFT Baseline**): Run a managed LoRA/Full SFT run (`google/gemma-4-E4B-it` / `31B-it` or `unsloth/gpt-oss-20b-BF16`) with direct HF push (`integrations: [{type: "hf"}]`) as an independent non-Modal baseline check.
3. **`wc-opti` Hopper/Blackwell Verification Burst (`$25` Nebius AI Cloud):**
   - Spin up a short `H200` (`~$5.40/hr` on-demand, `~$1.25/hr` spot → `4.6h`–`20h`) or `B200`/`B300` VM via `infra/nebius_run.sh` (only **after** Modal parity passes) to lock cross-cloud `wc-opti` results (`FrozenBankCache`, `GluCombine.softcapped_silu`, `gpt-oss` 1-GEMM, `silitok` CPU packing) and establish clean multi-cloud `nebius` + `modal` Partner Track usage.

---

## 3. Firecrawl Capabilities (`11,400` Credits + Free Indexes + Alexandria) & Pipelines

### 3.1 Verified v2 Surface (`docs.firecrawl.dev/llms.txt` & `v2-openapi.json`)

| Endpoint / Surface | Credit Cost | Rate / Concurrency Cap (Our Free-Tier Key) | Key Verified Technical Capabilities |
|---|---|---|---|
| **Research Index** (`GET /v2/search/research/papers`, `/papers/{id}`, `/similar`, `/proteins`) | **`$0` (FREE)** | `100 calls/min`, `1,000 calls/day` | ~43M abstracts (PubMed, bioRxiv, medRxiv, **arXiv physics/math/CS**); passage-level full-text reads (`?query=...`); structural expansion (`similar`, `citers`, `references`); UniProtKB/Swiss-Prot evidence graph. |
| **Government Index** (`GET\|POST /v2/search/gov`) | **`$0` (FREE)** | `300 calls/min`, `1,000 calls/day` | US federal/state statutes, regulations, court opinions, `cites` / `citedAs` citation traversal, `jurisdiction` & `courtType` filters. |
| **Alexandria Discovery** (`sources: ["alexandria"]`, `find_tools`) | **`$0` discovery** *(tool run billed per tool)* | Endpoint rate limit; `x-request-id` replay free (unless ZDR) | Source-of-record data tools returning typed records with source back-links. Feedback within 20 min refunds `1 cr` (`<=10/site/day`, `<=100/team/day`). |
| **`/v2/agent`** (`model: "spark-2"`) | **5 free runs/day**, then dynamic | `2 req/min`, `maxCredits` guard supported | Autonomous multi-page discovery + schema extraction. Replaces **`/v2/extract` (sunsets Dec 10, 2026 15:00 UTC)**. |
| **`/v2/parse` & `/v2/scrape` PDF Parser** | `1 cr/PDF page` (`pages`, `blocks`, `pageMarkers` **`$0` extra**) | `10 req/min` (`/scrape`), `2` concurrent browsers | Supports `28` doc/image types (`.pdf`, `.docx`, `.odt`, `.epub`, `.html`, `.tif`, `.png`, etc. verified via `/parse/formats`). Emits `blocks: true` with `type: "formula" | "table" | "title" | "text"`, normalized `bbox`, and exact `markdownSpan` character offsets! |
| **`/v2/scrape` / `/v2/batch/scrape` / `/v2/crawl` / `/v2/map`** | `1 cr/pg` (`+4 cr` JSON schema, `+4 cr` `checkPromptInjection`, `+1 cr` ZDR, `+0` enhanced proxy) | `10 req/min` (`scrape`/`map`), `2 req/min` (`crawl`/`batch`), `2` concurrent browsers | Full JS rendering, `maxAge` cache speedup, `lockdown` cache-only mode, `redactPII`. |
| **`/v2/search/developer`** | `2 cr / 10 results` | `10 req/min` | Searches GitHub issues, merged PRs, READMEs, and docs (`doc:`, `issue:`, `pull_request:`, `readme:` IDs; repo star/license/topic filters). *(Note: `/search/research/github` is `410 Gone`.)* |
| **`/v2/interact` & `/v2/monitor`** | Interact `2–7 cr/browser min`; Monitor `1 cr/check` | `2 req/min` (`/interact`), `2` browsers | Hosted Playwright/prompted browser sandbox + scheduled page/site change webhooks. |
| **MCP Endpoints** | Same team credits | Same plan limits | OAuth (`https://mcp.firecrawl.dev/v2/mcp-oauth`, browser login, MCP-only) or API-key (`https://mcp.firecrawl.dev/v2/mcp` with `Authorization: Bearer`). |

### 3.2 Concrete Pipelines (Zero Generic Web Search; `firecrawl` Partner Track)

1. **Pipeline A — Alexandria + `Foundation-0/bayt-al-hikma` Provenance & Primary-Edition Grounding:**
   - *Strict Scope Integrity (`Law 5`):* `bayt-al-hikma`'s pure-$\mathbb{Q}$ Arabic corpus and 23-polymath certifiers have **no** forced mechanistic bridge to HALO CUDA kernels (`NO_FORCED_BRIDGE`). Firecrawl adds value strictly to **scholarly edition verification, license/provenance auditing, and digitized PDF grounding**:
   - **Step 1 (`$0`):** Query Alexandria `find_tools` (`$0` discovery) and Firecrawl Research Index (`GET /v2/search/research/papers`) to locate modern critical-edition DOIs/arXiv notes, translation provenance, and copyright/SPDX metadata for our 9 pinned primary corpora and 23 polymath lineages.
   - **Step 2 (`1 cr/PDF pg`, `$0` layout extra):** Upload or point `/v2/parse` (using `parsers: [{"type": "pdf", "mode": "auto", "pages": true, "blocks": true, "pageMarkers": true}]`) at open-access critical-edition PDFs / polymath mathematical commentaries (`maxPages` bounded to `<= 25` pp per treatise section). Use `markdownSpan` + `bbox` to build deterministic `(pageNumber, bbox)` provenance pointers (`ground(doc, quote)`) linking historical theorem statements to exact physical treatise pages without relying on LLM hallucinated citations.
   - **Step 3 (`~50 cr`):** Use `/v2/scrape` with `checkPromptInjection: true` only on untrusted third-party bibliography URLs.
2. **Pipeline B — `wc-spec` Fresh Post-Cutoff Lean 4.36.0 & Formal-Math Extraction (`~1,500–2,500 cr` budget, leaving `>8,900 cr`):**
   - **Step 1 (`$0`):** Query Research Index (`/v2/search/research/papers?sort=date_desc`) for post-cutoff formal math / Lean 4 / type-theory arXiv preprints (`cs.LO`, `math.LO`), inspect key theorem sections with `?query=...` passage reads, and expand via `/similar` (`references`/`citers`).
   - **Step 2 (`~20–50 cr`):** Run `/v2/search/developer` (`repos: ["leanprover/lean4"]`, `types: ["issue", "pull_request", "doc"]`) + `/v2/map` (`1 cr/call`) on Lean 4.36.0 docs/RFCs/release notes to capture exact kernel/tactic changes (`collectAxioms`, `leanchecker`, `grind`, `bv_decide`, `Pure-Init` signatures).
   - **Step 3 (`~1,000–2,000 cr`, `<= 2` concurrency, `<= 10 req/min` paced):**
     - Scrape discovered doc pages as plain `markdown` (`1 cr/pg`, saving `+4 cr/pg` by parsing ```` ```lean ```` blocks locally in Python!).
     - Parse open-access formal-math PDFs with `/v2/parse` (`blocks: true`, extracting `type == "formula"` and `type == "text"` theorem blocks at `1 cr/pg`).
     - **Cache 100% locally** before RLVR/SFT (never call Firecrawl inside the RL reward loop!). Filter every extracted Lean statement through `wc-spec`'s live Lean 4.36.0 kernel + AST/13-gram deduplicator (`0` overlap with 3-seed eval).

---

## 4. OpenRouter (`$15.00` Key Cap): Scarce-Data & Non-Generic-Inference Capabilities

**PI Constraint Honored:** Because we already have sufficient generic LLM inference and local embedding capacity, OpenRouter's `$15` allocation (plus `50/day` `:free` requests) is reserved **strictly for capabilities and data we cannot generate or host locally**:

### 4.1 Verified Non-Generic-Inference API Surface (`HTTP 200 OK`)

1. **`$0` Cross-Provider Quantization, Throughput, Latency & Benchmark Telemetry (`/api/v1/models`, `/models/{author}/{slug}/endpoints`, `/providers`, `/benchmarks`):**
   - Live metadata across `126` providers, `468` catalog models (`437` non-Anthropic), and `1,857` benchmark entries (`Artificial Analysis`, `Design Arena`, OpenRouter `tau-bench`/`GPQA`/`web-search`).
   - **Verified Live Hardware/Quantization Telemetry Examples (Observed `2026-12-03`):**
     - `thinkingmachines/inkling-2-small` (`9` endpoints): `Modal` (`nvfp4`, `247` tok/s p50, `325 ms` p50 lat, `top_logprobs=True`) vs `Together` (`196` tok/s, `logprobs=True`) vs `Nebius` (`fp4`, `90` tok/s, `logprobs=True`) vs `DeepInfra` (`fp4`, `67` tok/s, `logprobs=False`).
     - `thinkingmachines/inkling-2-mini` (`6` endpoints): `PrimeIntellect` (`fp4`, `102.5–208` tok/s, `top_logprobs=True`, `$0.0375–$0.15/M` in) vs `Darkbloom` (`nvfp4`, `36` tok/s, `logprobs=False`, `$0.02625/M` in) vs `DeepInfra` (`fp4`, `152` tok/s, `logprobs=False`) vs `Io Net` (`nvfp4`, `67` tok/s, `logprobs=True`).
     - `nvidia/nemotron-3.5-super-vl` (`11` endpoints): `BaseTen` (`fp4`, `407.5` tok/s, `logprobs=False`) vs `Crusoe` (`bf16`, `240` tok/s, `logprobs=False`) vs `CoreWeave` (`nvfp4`, `217` tok/s, `logprobs=True`) vs `Nebius` (`fp4`, `94` tok/s, `logprobs=True`) vs `Darkbloom` (`nvfp4`, `$0.06/M` in, `logprobs=True`).
     - `meta/muse-spark-open` (`5` endpoints): `Fireworks` (`252.5` tok/s, `logprobs=True`), `BaseTen` (`fp4`, `240` tok/s, `logprobs=False`), `Modal` (`198` tok/s, `logprobs=True`), `Together` (`168` tok/s, `logprobs=True`), `Nebius` (`fp4`, `158` tok/s, `logprobs=True`).
     - `z-ai/glm-5.4` (`7` endpoints): `Modal` (`190` tok/s, `logprobs=True`) vs `Inferact vLLM` (`mxfp8`, `93` tok/s, `logprobs=True`) vs `Crusoe` (`fp8`, `56` tok/s, `logprobs=False`) vs `BaseTen` (`fp8`, `54` tok/s, `logprobs=True`).
     - `google/gemma-4-26b-a4b-it` (`13` endpoints): `PrimeIntellect` (`bf16`, `161` tok/s, `244 ms` lat, `top_logprobs=True`, `$0.048/M` in) vs `NextBit` (`fp4`, `136` tok/s, `logprobs=True`) vs `Io Net` (`fp8`, `84` tok/s, `logprobs=True`) — enabling zero-GPU `bf16` vs `fp8` vs `fp4` logit-divergence probes!
2. **Black-Box Frontier (100B–2.8T+) & Rare Checkpoint `top_logprobs` Tomography (`156` Non-Claude Models):**
   - Impossible to host locally (`27B`–`2.8T`), yet OpenRouter exposes exact `logprobs` / `top_logprobs` + `reasoning` traces on:
     - **Massive MoEs / Reasoning Frontier:** `qwen/qwen3.8-2.4t-a95b`, `qwen/qwen4-max`, `moonshotai/kimi-k3.1-pro` (`2.8T`), `deepseek/deepseek-v4-pro-0813` (`1.7T`), `nvidia/nemotron-3-ultra-550b-a55b` (`550B`), `reflection/beam-1.0-501b-a23b` (`501B`), `qwen/qwen3.5-397b-a17b`, `z-ai/glm-5.4`.
     - **HALO Target Cloud Baselines (with `top_logprobs=True`):** `thinkingmachines/inkling-2-mini`, `thinkingmachines/inkling-2-small`, `meta/muse-spark-open`, `nvidia/nemotron-3.5-super-vl`, `nvidia/nemotron-3.5-lightning`, `google/gemma-4-26b-a4b-it`, `google/gemma-4-31b-it`, `openai/gpt-oss-120b`.
     - **Rare Experimental Architectures Not on Standard CLIs:** `prism-ml/ternary-bonsai-2-27b` & `2-9b` (`top_logprobs=True`, ternary 1.58-bit models directly relevant to `SiliQuant`!), `ricursiveai/ripple-65b-preview` (`top_logprobs=True`), `recursive/flint-v1.1:free` (`top_logprobs=True`), `liquid/lfm-3-1.7b` (`top_logprobs=True`).
3. **Native Scanned-PDF OCR (`file-parser` Plugin) & Ultra-Low-Cost Document Compression:**
   - `plugins: [{"id": "file-parser", "pdf": {"engine": "mistral-ocr"}}]` (`$2.00 / 1,000 pages`; `cloudflare-ai` is `$0`; `101` non-Claude models also accept `file` inputs). Chat Completions returns reusable `annotations` (`file.hash` + text + up to `8` images) so repeat passes pay `$0` OCR, and failed completions return parsed text in `error.metadata.file_annotations`.
   - `scaledown/extract` & `scaledown/summarize` (`$0.04/M` input, `$0/M` output, `1M` ctx, accepts `file, image, text`) compress huge raw documents before downstream grading.
4. **Typed Calibrated Decisions API (`POST /api/alpha/decisions`, `46` Models) & Cross-Encoder Rerank (`POST /api/v1/rerank`, `12` Models):**
   - **Decisions API (`typesafe/jev-1.14`, `cloudflare/clef-flash`, `liquid/d1.3-ultra`, `inception/mercury-decide`, `scaledown/classify-1`, `perplexity/pplx-decider-v1.3:free`):** Emits deterministic `noul`, `choice`, `score`, and `box` (image bounding-box!) answers with **calibrated probabilities** instead of verbose prose — ideal for `wc-spec` blind contamination/spec-faithfulness auditing and `Agent-Peer-Trust` / `KillBench` policy checks.
   - **Rerank (`nvidia/nemotron-3.5-rerank-8b:free`, `cohere/rerank-5-pro`, `qwen/qwen3-reranker-8b`):** `$0` cross-encoder reranking (`nemotron-3.5-rerank-8b:free`) for epistemic RAG & Lean library retrieval.
5. **Grounded Deep Research (`perplexity/sonar-deep-research`, `sonar-reasoning-pro`):**
   - Live web-citation synthesis (`$2–$3/M` + `$0.005/req` search) where we lack a standalone Perplexity subscription.
6. **Observability `Broadcast` + Plugins (`response-healing`, `armor` beta, `alignment` beta) + `Batch API` (`~50%` off):**
   - `Broadcast` exports OpenTelemetry / JSON traces to **Hugging Face Storage Buckets**, S3, ClickHouse, or Webhooks with `provider_time_to_first_token_ms`, `inter_token_latency_ms`, `routerTiming`, and `openrouter_cost_allocation` — giving `openrouter` Partner Track writeups publication-grade telemetry.

### 4.2 Disciplined `$15` Allocation Budget (Max Signal, Zero Generic Chat Waste)

| Allocation Bucket | Target Spend | Exact Capability Used | Concrete HALO / Research Output |
|---|---|---|---|
| **1. `top_logprobs` Tomography & Quantization Parity** | `$4.00` | `gemma-4-26b-a4b-it` (`bf16` vs `fp8` vs `fp4` providers), `inkling-2-mini/small`, `prism-ml/ternary-bonsai-2-27b`, `deepseek-v4-pro-0813`, `qwen3.8-2.4t-a95b` (`$0.02–$2/M`) | Measure `fp4`/`fp8`/`bf16` token-entropy & logit divergence on formal Lean branch points + ternary-vs-BF16 calibration (`wc-spec` / `SiliQuant` ablation evidence). |
| **2. HALO `source: judge` + `Decisions` Blind Eval** | `$4.50` | `POST /api/alpha/decisions` (`typesafe/jev-1.14`, `perplexity/pplx-decider-v1.3:free`) + non-Claude structured judge (`response-healing` plugin) | Unbiased spec-faithfulness & general-capability retention scoring across `wc-spec` 3-seed checkpoints + `KillBench` / `Agent-Peer-Trust` regression audit. |
| **3. Scanned Manuscript OCR & Compression** | `$3.00` | `file-parser` (`mistral-ocr` `$2/1k pp` + `file.hash` annotation caching) + `scaledown/extract` (`$0.04/M`) | Digitize/cross-verify `<= 1,500` scanned pages of classical treatises (`bayt-al-hikma`) or non-text math PDFs unsuited to plain text extraction. |
| **4. Deep Grounded Retrieval & Rerank** | `$1.50` | `perplexity/sonar-deep-research` (targeted queries only) + `nvidia/nemotron-3.5-rerank-8b:free` (`$0`) | Cross-verify post-cutoff Lean/HALO documentation gaps & rerank retrieved candidate passages. |
| **5. Telemetry Reserve & Buffer** | `$2.00` | `Broadcast` → HF Storage Buckets + `Batch API` (`:batch`) | Clean end-of-competition `openrouter` Partner Track trace export & contingency buffer. |

---

## 5. Combined Cross-Provider Execution Checklist (Zero Overlap, Maximum Partner Track Coverage)

1. **Zero Redundant Spend Rule:**
   - Need cheap, massive synthetic Lean proof/repair tokens? → **Nebius Token Factory (`$125`)**, verified locally by Lean `4.36.0` + `R1–R5`.
   - Need raw Hopper/Blackwell Docker GPU hours for `wc-opti`? → **Modal (`$200` workspace-poolable)** first, then **Nebius AI Cloud (`$25`)** for B200/H200 cross-cloud proof.
   - Need fresh papers, gov/legal records, JS docs, or layout-grounded PDF blocks (`bbox` + `markdownSpan`)? → **Firecrawl (`$0` Research/Gov Indexes + `11,400` credits)**, cached locally.
   - Need scarce cross-provider quantization telemetry, `top_logprobs` on `500B–2.8T` / ternary models, `mistral-ocr`, `Decisions`, `Rerank`, `Sonar`, or `Broadcast`? → **OpenRouter (`$0` `/endpoints` + `$15` targeted budget)**.
2. **Pre-Execution Safety Checklist:**
   - Decode `chabi/*.txt` strictly in memory via `encoding="utf-8-sig"` (BOM-safe, read-only).
   - Rate-limit Firecrawl to `<= 2` concurrent browsers & `<= 10 req/min`; never call Firecrawl or OpenRouter OCR inside an inner RL training loop.
   - Migrate any legacy `/v2/extract` calls to `/v2/scrape` (JSON mode) or `/v2/agent` before **Dec 10, 2026 15:00 UTC**.
   - Keep `Broadcast` / `OpenRouter` / `Nebius` / `Firecrawl` logs scrubbed (`trufflehog` / `audit-check --safety-scan --include-host-hygiene`) before any public HALO submission.
