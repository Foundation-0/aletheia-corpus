# Hermes / Nous Portal — CLI Pricing Scout

**Scope:** Hermes Agent v0.23.4 (`2026.9.24`, stable, git install) · Nous Portal + configured providers.
**Data date:** 2026-12-01 (CST). Sources: local non-secret metadata (`~/.hermes/cache/endpoint_model_metadata.json` snapshot `at`≈2026-12-01T10:32Z, `~/.hermes/models_dev_cache.json`), `hermes status/portal info/moa list`, and public Nous Portal / Hermes pricing pages (portal.nousresearch.com, hermes-agent.nousresearch.com/ai-models, portal API docs). No secrets, keys, tokens, `auth.json`, or credential contents were read. Home paths are shown as `~`.

---

## 0. Environment snapshot (non-secret)

| Item | Value |
|---|---|
| Hermes version | v0.23.4 (2026.9.24), stable, git install |
| Inference provider | **Nous Portal** (logged in via OAuth) |
| Portal API base | `https://inference-api.nousresearch.com/v1` (OpenAI-compatible, OpenRouter-style IDs) |
| Configured providers | Nous Portal; Anthropic (listed, no API key set) |
| OAuth providers available | Nous Portal ✓ logged in · OpenAI Codex (not logged in) · Qwen (not logged in) · MiniMax (not logged in) · xAI (not logged in) |
| API-key providers | All unset (OpenRouter, OpenAI, Gemini, DeepSeek, xAI, NVIDIA, GLM, Kimi, MiniMax, DeepInfra, Firecrawl, Tavily, Perplexity, FAL, ElevenLabs, GitHub, Anthropic) |
| Default model (`hermes status`) | `tencent/hy4-flash:free` |
| This session's model | `deepseek/deepseek-v4.1-flash` (session override) |
| Nous Tool Gateway | Web tools, image gen, speech-to-text, browser automation = **active via subscription**; video gen not configured; OpenAI TTS falls back to Edge TTS; Modal = local |

---

## 1. Configured Providers & Full Model Catalog

### 1.1 Catalog size
The Nous Portal `/v1/models` metadata snapshot holds **822 slug entries** at `https://inference-api.nousresearch.com/v1`. After removing `vendor/` aliases and `~`-prefixed alias duplicates: **~411 vendor-prefixed slugs, of which ~367 are unique chat models**. Marketing surfaces say "200+ models" / "hundreds". Catalog is OpenAI-compatible and **accepts OpenRouter-style model IDs**; a paid or credit-bearing account can call it from code with a Portal API key.

Provider/family distribution (vendor-prefixed slugs, incl. non-chat):

```
openai 93 · google 46 · qwen 42 · anthropic 26 · mistralai 24 · z-ai 23
deepseek 22 · moonshotai 10 · x-ai 9 · amazon 8 · meta 7 · cohere 7
inclusionai 6 · upstage 5 · thinkingmachines 5 · nvidia 5 · minimax 5
xiaomi 4 · tencent 4 · stepfun 4 · perplexity 4 · sakana 3 · bytedance-seed 3
+ embeddings/rerankers (bge, e5, gte, minilm, voyage, titan) and misc frontier labs
```

### 1.2 Model-ID modifiers (the important mechanics)

| Suffix | Meaning | Price effect | Examples in this snapshot |
|---|---|---|---|
| `:free` | Zero-priced model, free-plan eligible | **$0 in / $0 out** | `upstage/solar-mini4:free`, `stepfun/step-3.7-flash:free` (+ `tencent/hy4-flash:free` seen live) |
| `:batch` | Async/batch endpoint | **~50% off** standard rate (premium tier); some models steeper | 64 unique `:batch` ids (Claude, GPT, Gemini 4, DeepSeek, GLM, Kimi, Mistral, MiniMax…) |
| `:US` | US-hosted / data-residency variant | **Pricier** than base | `deepseek/deepseek-v4.1-flash:US` $0.36/$1.09 vs base $0.11/$0.51 |
| dated `-NNNN` | Pinned snapshot version | Can be **far cheaper** than `latest` | `deepseek-v4.1-flash-1017` $0.03/$0.12 vs `deepseek-v4.1-flash` $0.11/$0.51 |
| `vendor/…` vs bare | Alias pair, same model+price | none | `tencent/hy4-flash` ≡ `hy4-flash` |

**Notable:** the snapshot has **no** `~`-distinct pricing and **no** Nous-native `Hermes-N` LLM entries in the endpoint list. Nous's open-weight models (Hermes 4 405B etc.) appear only in the wider `models_dev_cache.json` provider catalog (cortecs / nebius / huggingface / openrouter), **not** as first-class Portal inference ids. Nous's own guidance is that Hermes-4 open weights are chat/reasoning-tuned and **not recommended for the agent tool-calling loop**.

### 1.3 Representative per-1M prices (input / output, USD)

**Free tier (zero-priced):**
| Model | in / out per 1M | context |
|---|---|---|
| StepFun: Step 3.7 Flash (free) | $0 / $0 | 256,000 |
| Upstage: Solar Mini 4 (free) | $0 / $0 | 524,288 |
| Tencent: Hy4 flash (free) *(seen live)* | $0 / $0 | 1,048,576 |

**Cheapest paid chat models (ranked by input $/1M):**
| Model | in / out per 1M | context |
|---|---|---|
| Upstage: Solar Mini 4.5 (Preview) | $0.01 / $0.04 | 524,288 |
| DeepSeek: DeepSeek Flash Latest | $0.02 / $0.20 | 1,048,576 |
| inclusionAI: Ling 3.0 Flash | $0.02 / $0.06 | 262,144 |
| Z.ai: GLM 5.3 Flash **(batch)** | $0.023 / $0.068 | 1,048,576 |
| OpenAI: gpt-oss-20b **(batch)** | $0.02 / $0.11 | 131,072 |
| OpenAI: GPT-5 Nano **(batch)** | $0.025 / $0.20 | 400,000 |
| Mistral: Mistral Nemo | $0.029 / $0.030 | 131,072 |
| DeepSeek: DeepSeek V4.1 Flash 1017 | $0.03 / $0.12 | 1,048,576 |
| Qwen: Qwen3.7 Flash | $0.03 / $0.13 | 1,000,000 |
| Amazon: Nova Micro 1.0 | $0.035 / $0.14 | 128,000 |
| Z.ai: GLM Flash Latest | $0.036 / $0.082 | 1,048,576 |
| Tencent: Hy4 flash | $0.07 / $0.28 | 1,048,576 |
| Z.ai: GLM 5.3 Flash | $0.12 / $0.40 | 1,048,576 |
| Qwen: Qwen3.8 Flash | $0.15 / $0.47 | 1,000,000 |
| DeepSeek: DeepSeek V4.1 Flash | $0.11 / $0.51 | 1,048,576 |

**Frontier / deep-reasoning flagships:**
| Model | in / out per 1M | context |
|---|---|---|
| Google: Gemini 4 Neon | $3.00 / $15.00 | 1,048,576 |
| Google: Gemini 4 Hydrogen | $1.50 / $7.50 | 1,048,576 |
| Google: Gemini 3.1 Pro Preview | $2.00 / $12.00 | — |
| OpenAI: GPT-6.2 Sol / Sol Pro | $2.00 / $10.00 | 1,050,000 |
| OpenAI: GPT-6.2 Astra | $8.00 / $40.00 | — |
| OpenAI: GPT-5.5 Pro | $30.00 / $180.00 | — |
| Anthropic: Claude Opus 5.5 | $4.00 / $20.00 | 1,000,000 |
| Anthropic: Claude Sonnet 5.5 | $2.00 / $10.00 | 1,000,000 |
| Anthropic: Claude Haiku 5.5 | $0.10 / $0.50 | 1,000,000 |
| Anthropic: Claude Fable 5.2 | $8.00 / $40.00 | 1,000,000 |
| DeepSeek: DeepSeek V4 Pro | $1.32 / $3.96 | 1,048,576 |
| MoonshotAI: Kimi K3 | $0.99 / $8.99 | 1,048,576 |
| MoonshotAI: Kimi K3.1 Pro | $1.60 / $8.00 | 1,048,576 |
| Z.ai: GLM 5.3 | $0.91 / $2.86 | 1,048,576 |
| Qwen: Qwen3.8 Max (0902) | $2.00 / $6.00 | 1,000,000 |
| xAI: Grok 4.7 | $2.00 / $6.00 | 500,000 |
| NVIDIA: Nemotron 3 Ultra | $0.50 / $2.15 | — |
| Sakana: Fugu Ultra | $5.00 / $30.00 | — |

**Image gen:** Google Nano Banana Pro (Gemini 3 Pro Image) $2.00/$12.00; Nano Banana 2.1 $1.50/$7.50. Portal Tool Gateway also exposes **Krea** and **FAL** as image-gen backends (per-use, priced from credits).

---

## 2. Pricing, Credits, Batch Discounts & Rate Limits

### 2.1 Two payment rails (critical)
1. **Plan included usage** — applies **only when signed in via OAuth**. Hermes Agent model + tool calls draw on it; limits reset **daily, weekly and monthly**. Pricier models consume it faster.
2. **Pay-as-you-go credits** — top-ups and **all API-key usage**. The Portal states **API keys always bill your credits, never a plan's included usage**. Credits cover models **and** Tool Gateway **and** Hermes Cloud.

### 2.2 Subscription tiers
| Tier | Price/mo | Monthly credits | Rollover cap | Rate limit (RPM / TPM) | Included Cloud agent |
|---|---|---|---|---|---|
| **Free** | $0 | $0 (free models only) | — | **50 / 500,000** | none |
| **Plus** | $20 | $22 (10% bonus) | $10 | **400 / 4,000,000** | 4 GB RAM, 25 GB disk |
| **Super** | $100 | $110 | $50 | **800 / 8,000,000** | 4 GB RAM, 100 GB disk |
| **Ultra** | $200 | $220 | $100 | **1,600 / 16,000,000** | 8 GB RAM, 100 GB disk |
| Default paid (no plan) | PAYG | — | — | 180 / 720,000 | — |

- **Usage multipliers (plan cards):** Free = free models; Plus = "Shared" (baseline); **Super = 5× Plus; Ultra = 10× Plus**.
- **Rollover:** unused credits carry forward only up to the tier cap; excess forfeits at cycle reset.
- **Top-ups:** +$10 / +$20 / +$50 / +$100 / +$200, or an arbitrary amount (Stripe). Portal API docs also describe **x402 "pay-per-request"** — no pre-purchase, pay per request with an `X-PAYMENT` signature (crypto path).
- **A subscription is a credit bonus, NOT a token discount.** Catalog rates match vendor list rates (e.g. Claude Opus 5.5 = $4/$20 exactly Anthropic's list). The 10% bonus, bundled tools, higher limits and included Cloud agent are the value.
- **Held-out limits:** a couple of premium models ("Kimi Latest", "GLM Latest") show unusually high **output** rates ($12.29, $1.32/1M) — model-specific, not a discount.

### 2.3 `:batch` discount (measured)
Premium tier is a clean **50% haircut** on both input and output; some models differ slightly.

| Model | standard in/out | `:batch` in/out | multiplier |
|---|---|---|---|
| Gemini 4 Neon | $3.00 / $15.00 | $1.50 / $7.50 | 0.50× |
| Claude Sonnet 5.5 | $2.00 / $10.00 | $1.00 / $5.00 | 0.50× |
| GPT-6.2 Sol | $2.00 / $10.00 | $1.00 / $5.00 | 0.50× |
| Claude Haiku 5.5 | $0.10 / $0.50 | $0.05 / $0.25 | 0.50× |
| GLM 5.3 | $0.91 / $2.86 | $0.28 / $1.25 | ~0.31× / ~0.44× |
| Kimi K3.1 Pro | $1.60 / $8.00 | $0.37 / $5.58 | ~0.23× / ~0.70× |
| DeepSeek V4.1 Flash | $0.11 / $0.51 | $0.05 / $0.15 | ~0.45× / ~0.29× |

### 2.4 Tool Gateway (per-use, billed from credits)
Covered tools: **web search, web scrape, image generation, browser use, speech**. Portal lists the backends: **Browser Use** (browser), **FAL** & **Krea** (image_gen), **Perplexity** (web_search), **Firecrawl** (web_scrape), **OpenAI Studio** (voice). **No per-use rate is published**; the docs describe it as "priced per use … bills to the same credit balance as your models," and Tool Gateway is a **paid-subscription feature** (some accounts get a small free tool pool). Free **web search** is included on every plan per the compare page.

### 2.5 Hermes Cloud hosting (billed from credits)
- Medium: **$0.56/day running**, $0.03/day stopped.
- Large: **$1.09/day running**, $0.03/day stopped. ($2 min credits or active plan to deploy; larger/extra agents billed by day.)

---

## 3. Top Cost-Efficiency Sweet Spots

### 3.1 Best FREE models (zero marginal cost)
1. **Tencent Hy4 flash (free)** — 1M context, current default. Best free option for long-context agent loops.
2. **Upstage Solar Mini 4 (free)** — 524k context, $0.
3. **StepFun Step 3.7 Flash (free)** — 256k context, $0.
> Free list is dynamic (~2 in this snapshot's `:free` ids; ~3 seen live; historically up to 7–8). Re-check the live catalog; free ids carry the `:free` suffix.

### 3.2 Best ULTRA-CHEAP flash models (paid, but near-free)
| Rank | Model | in/out per 1M | Why |
|---|---|---|---|
| 1 | **Solar Mini 4.5 (Preview)** | $0.01 / $0.04 | Absurdly cheap, 524k ctx |
| 2 | **DeepSeek Flash Latest** | $0.02 / $0.20 | 1M ctx, strong tool use |
| 3 | **Ling 3.0 Flash** | $0.02 / $0.06 | cheapest balanced |
| 4 | **GLM 5.3 Flash (batch)** | $0.023 / $0.068 | 1M ctx + batch |
| 5 | **DeepSeek V4.1 Flash 1017** | $0.03 / $0.12 | pinned, cheap, 1M ctx |
| 6 | **Qwen3.7 Flash** | $0.03 / $0.13 | 1M ctx |
| 7 | **GLM Flash Latest** | $0.036 / $0.082 | 1M ctx |
> These are the models to pin for **auxiliary slots** (titles, compression, approval scoring, web extract) and **delegation workers**.

### 3.3 Best DEEP-REASONING models (price/performance)
| Rank | Model | in/out per 1M | Note |
|---|---|---|---|
| 1 | **DeepSeek V4 Pro** | $1.32 / $3.96 | best reasoning-per-dollar |
| 2 | **GLM 5.3 (batch)** | $0.28 / $1.25 | standout value via batch |
| 3 | **Kimi K3.1 Pro (batch)** | $0.37 / $5.58 | cheap deep thinking |
| 4 | **GLM 5.3** | $0.91 / $2.86 | 1M ctx, non-batch |
| 5 | **Qwen3.8 Max (0902)** | $2.00 / $6.00 | frontier Qwen |
| 6 | **GPT-6.2 Sol** | $2.00 / $10.00 | balanced frontier |
| 7 | **Claude Opus 5.5** | $4.00 / $20.00 | top coding/agentic |
| 8 | **Gemini 4 Neon** | $3.00 / $15.00 | 1M ctx top gemini |
> Opus 5.5 / Fable 5.2 / GPT-5.5 Pro / Gemini Astra are the most capable but steepest; reserve for hard, low-volume work.

**Prompt caching matters:** cache_read can be ~75–90% off input (e.g. Hy4 flash cache_read $0.003/1M vs $0.07 prompt). Mid-conversation model switches invalidate the cache and re-read the whole context at full input price — a bigger cost driver than the per-token delta.

---

## 4. Actionable Routing Recommendation Table

### 4.1 Where Hermes-on-Portal is uniquely optimal vs other CLIs
| Task | Route to | Why Hermes/Portal wins |
|---|---|---|
| Multi-model workflows in one chat | `/model` per task (free → flash → flagship) | One OAuth login, one bill; no per-vendor keys |
| Always-on / scheduled automation | Hermes Cloud (from credits) + `cron` with **pinned** model | Included Cloud agent on paid plans; pin jobs so a chat `/model` switch can't move the fleet |
| Parallel decomposition | `delegate_task` with explicit `delegation.model` = a cheap flash id | Volume lands on workers; don't inherit the flagship |
| Auxiliary/busywork | Pin titles/compression/approval/web-extract to Solar Mini 4.5 / DeepSeek Flash | Docs call reasoning models here waste (~50×) |
| Bulk async jobs | Any `:batch` id (50% off) | Batch pricing is Portal-only convenience |
| Long-context ingestion | Hy4 flash / DeepSeek V4.1 Flash / GLM 5.2–5.3 / Gemini 4 (1M ctx) | 1M context at low cost, single provider |
| Tool-heavy loops | Portal Tool Gateway (web search free on all plans) | Bundled tools bill to same credits |
| Coding/agentic heavy lifts | Claude Opus 5.5, GPT-6.2 Sol, GLM 5.3 | Frontier ids available without extra keys |

### 4.2 What to avoid / watch
| Avoid | Reason |
|---|---|
| Nous Hermes-4 open weights as the agent brain | Nous advises against: chat/reasoning-tuned, poor rapid tool-calling loop |
| Relying on a specific `:free` id long-term | Free list rebuilt from live catalog; ~2–8 models, can change |
| `:US` and `latest` alias ids by default | `:US` is pricier (residency); `latest` often costs more than dated pins |
| Assuming a subscription discounts tokens | Rates = vendor list; the bonus is credits + tools + limits |
| Using explicit API keys on a plan | API keys bill **credits only**, never included plan usage |
| MoA with a paid aggregator on every step | Aggregator runs every step = almost all cost (current preset aggregator bills to OpenRouter, not Nous) |
| Mid-conversation `/model` switches | Invalidates prompt cache → full-context re-read (guard: `switch_context_confirm_tokens: 100000`) |
| Bulk/offline work on real-time flagship ids | Move it to `:batch` (50% off) or a flash id |

### 4.3 MoA / fallback state
- **MoA preset `default`** (Active: off): references `openai-codex:gpt-5.5`, `openrouter:deepseek/deepseek-v4-pro`; **aggregator `openrouter:anthropic/claude-opus-4.8`** — note the aggregator carries almost all cost and bills to **OpenRouter, not Nous**.
- **Fallback providers:** none configured.

---

*Prices are USD per 1M tokens from the 2026-12-01 endpoint snapshot; catalog and `:free` list are dynamic — date-stamp before budgeting. Third-party credit-figure corroboration (rollover caps, $22/$110/$220) is from independent guides; treat official portal text as authoritative.*
