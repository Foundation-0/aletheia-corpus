│ scratch/CLI_PRICING_SCOUT_HERMES.md
│ @@ -0,0 +1,217 @@
│ +# Hermes / Nous Portal — CLI Pricing Scout
│ +
│ +**Scope:** Hermes Agent v0.23.4 (`2026.9.24`, stable, git install) · Nous Portal + configured providers.
│ +**Data date:** 2026-12-01 (CST). Sources: local non-secret metadata (`~/.hermes/cache/endpoint_model_metadata.json` snapshot `at`≈2026-12-01T10:32Z, `~/.hermes/models_dev_cache.json`), `hermes status/portal info/moa list`, and public Nous Portal / Hermes pricing pages (portal.nousresearch.com, hermes-agent.nousresearch.com/ai-models, portal API docs). No secrets, keys, tokens, `auth.json`, or credential contents were read. Home paths are shown as `~`.
│ +
│ +---
│ +
│ +## 0. Environment snapshot (non-secret)
│ +
│ +| Item | Value |
│ +|---|---|
│ +| Hermes version | v0.23.4 (2026.9.24), stable, git install |
│ +| Inference provider | **Nous Portal** (logged in via OAuth) |
│ +| Portal API base | `https://inference-api.nousresearch.com/v1` (OpenAI-compatible, OpenRouter-style IDs) |
│ +| Configured providers | Nous Portal; Anthropic (listed, no API key set) |
│ +| OAuth providers available | Nous Portal ✓ logged in · OpenAI Codex (not logged in) · Qwen (not logged in) · MiniMax (not logged in) · xAI (not logged in) |
│ +| API-key providers | All unset (OpenRouter, OpenAI, Gemini, DeepSeek, xAI, NVIDIA, GLM, Kimi, MiniMax, DeepInfra, Firecrawl, Tavily, Perplexity, FAL, ElevenLabs, GitHub, Anthropic) |
│ +| Default model (`hermes status`) | `tencent/hy4-flash:free` |
│ +| This session's model | `deepseek/deepseek-v4.1-flash` (session override) |
│ +| Nous Tool Gateway | Web tools, image gen, speech-to-text, browser automation = **active via subscription**; video gen not configured; OpenAI TTS falls back to Edge TTS; Modal = local |
│ +
│ +---
│ +
│ +## 1. Configured Providers & Full Model Catalog
│ +
│ +### 1.1 Catalog size
│ +The Nous Portal `/v1/models` metadata snapshot holds **822 slug entries** at `https://inference-api.nousresearch.com/v1`. After removing `vendor/` aliases and `~`-prefixed alias duplicates: **~411 vendor-prefixed slugs, of which ~367 are unique chat models**. Marketing surfaces say "200+ models" / "hundreds". Catalog is OpenAI-compatible and **accepts OpenRouter-style model IDs**; a paid or credit-bearing account can call it from code with a Portal API key.
│ +
│ +Provider/family distribution (vendor-prefixed slugs, incl. non-chat):
│ +
│ +```
│ +openai 93 · google 46 · qwen 42 · anthropic 26 · mistralai 24 · z-ai 23
│ +deepseek 22 · moonshotai 10 · x-ai 9 · amazon 8 · meta 7 · cohere 7
│ +inclusionai 6 · upstage 5 · thinkingmachines 5 · nvidia 5 · minimax 5
│ +xiaomi 4 · tencent 4 · stepfun 4 · perplexity 4 · sakana 3 · bytedance-seed 3
│ ++ embeddings/rerankers (bge, e5, gte, minilm, voyage, titan) and misc frontier labs
│ +```
│ +
│ +### 1.2 Model-ID modifiers (the important mechanics)
│ +
│ +| Suffix | Meaning | Price effect | Examples in this snapshot |
│ +|---|---|---|---|
│ +| `:free` | Zero-priced model, free-plan eligible | **$0 in / $0 out** | `upstage/solar-mini4:free`, `stepfun/step-3.7-flash:free` (+ `tencent/hy4-flash:free` seen live) |
│ +| `:batch` | Async/batch endpoint | **~50% off** standard rate (premium tier); some models steeper | 64 unique `:batch` ids (Claude, GPT, Gemini 4, DeepSeek, GLM, Kimi, Mistral, MiniMax…) |
│ +| `:US` | US-hosted / data-residency variant | **Pricier** than base | `deepseek/deepseek-v4.1-flash:US` $0.36/$1.09 vs base $0.11/$0.51 |
│ +| dated `-NNNN` | Pinned snapshot version | Can be **far cheaper** than `latest` | `deepseek-v4.1-flash-1017` $0.03/$0.12 vs `deepseek-v4.1-flash` $0.11/$0.51 |
│ +| `vendor/…` vs bare | Alias pair, same model+price | none | `tencent/hy4-flash` ≡ `hy4-flash` |
│ +
│ +**Notable:** the snapshot has **no** `~`-distinct pricing and **no** Nous-native `Hermes-N` LLM entries in the endpoint list. Nous's open-weight models (Hermes 4 405B etc.) appear only in the wider `models_dev_cache.json` provider catalog (cortecs / nebius / huggingface / openrouter), **not** as first-class Portal inference ids. Nous's own guidance is that Hermes-4 open weights are chat/reasoning-tuned and **not recommended for the agent tool-calling loop**.
│ +
│ +### 1.3 Representative per-1M prices (input / output, USD)
│ +
│ +**Free tier (zero-priced):**
│ +| Model | in / out per 1M | context |
│ +|---|---|---|
│ +| StepFun: Step 3.7 Flash (free) | $0 / $0 | 256,000 |
│ +| Upstage: Solar Mini 4 (free) | $0 / $0 | 524,288 |
│ +| Tencent: Hy4 flash (free) *(seen live)* | $0 / $0 | 1,048,576 |
│ +
│ +**Cheapest paid chat models (ranked by input $/1M):**
│ +| Model | in / out per 1M | context |
│ +|---|---|---|
│ +| Upstage: Solar Mini 4.5 (Preview) | $0.01 / $0.04 | 524,288 |
│ +| DeepSeek: DeepSeek Flash Latest | $0.02 / $0.20 | 1,048,576 |
│ +| inclusionAI: Ling 3.0 Flash | $0.02 / $0.06 | 262,144 |
│ +| Z.ai: GLM 5.3 Flash **(batch)** | $0.023 / $0.068 | 1,048,576 |
│ +| OpenAI: gpt-oss-20b **(batch)** | $0.02 / $0.11 | 131,072 |
│ +| OpenAI: GPT-5 Nano **(batch)** | $0.025 / $0.20 | 400,000 |
│ +| Mistral: Mistral Nemo | $0.029 / $0.030 | 131,072 |
│ +| DeepSeek: DeepSeek V4.1 Flash 1017 | $0.03 / $0.12 | 1,048,576 |
│ +| Qwen: Qwen3.7 Flash | $0.03 / $0.13 | 1,000,000 |
│ +| Amazon: Nova Micro 1.0 | $0.035 / $0.14 | 128,000 |
│ +| Z.ai: GLM Flash Latest | $0.036 / $0.082 | 1,048,576 |
│ +| Tencent: Hy4 flash | $0.07 / $0.28 | 1,048,576 |
│ +| Z.ai: GLM 5.3 Flash | $0.12 / $0.40 | 1,048,576 |
│ +| Qwen: Qwen3.8 Flash | $0.15 / $0.47 | 1,000,000 |
│ +| DeepSeek: DeepSeek V4.1 Flash | $0.11 / $0.51 | 1,048,576 |
│ +
│ … omitted 139 diff line(s) across 1 additional file(s)/section(s)
Done. Report at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CLI_PRICING_SCOUT_HERMES.md` (15.2 KB, printed 10-line summary above).

What was verified vs. sourced:
- **Local ground truth** (allowed, non-secret): `endpoint_model_metadata.json` (`at`≈2026-12-01T10:32Z, 822 slugs) and `models_dev_cache.json` gave exact per-token prices, context lengths, and the `:free`/`:batch`/`:US`/dated-pin structure with measured multipliers (batch = clean 50% on premium tier). `hermes status/portal info/moa list` gave providers, active model, Tool Gateway state, and MoA slots.
- **Public docs** (portal.nousresearch.com + api-docs, hermes-agent.nousresearch.com/ai-models) gave subscription tiers, the two payment rails, and official rate limits (Free 50/500k → Ultra 1600/16M RPM/TPM).

Key findings:
- Provider is **Nous Portal only** (Anthropic listed but keyless); catalog is OpenRouter-compatible with OpenRouter-style IDs.
- A subscription is a **~10% credit bonus + tools + limits, not a token discount** — catalog rates equal vendor list rates.
- The big cost levers are **model-id modifiers** (`:batch` −50%, `:US` pricier, dated pins cheaper) and **routing aux/delegation work to ultra-cheap flash ids** rather than the flagship.
- No Nous-native `Hermes-N` LLM ids in the Portal endpoint — Hermes-4 open weights exist only in the wider models.dev catalog and Nous advises against using them as the agent brain.

Caveats stated in the file: the `:free` list is dynamic (2 in this snapshot, ≥3 seen live, historically 7–8) and third-party credit figures (rollover caps, $22/$110/$220) are corroborated independently of the official plan text.

Safety: no keys, tokens, `auth.json`, credentials, or raw home paths were read or included; all paths are shown as `~`.

Note: `execute_code` and `python3 -c` are blocked under single-query mode here, so all extraction ran through `jq`/`grep`/`read_file` and the public web tools — worth remembering if you re-run unattended scouting.

session_id: local-cd406796ce0b2adc003ae1fa2379c6f57a2c3c6edd5a99c798c3745a26a28ab3
