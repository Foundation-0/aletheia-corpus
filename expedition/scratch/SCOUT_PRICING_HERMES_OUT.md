I hit the tool-call cap before writing the file — so the report below is the deliverable, and `scratch/SCOUT_PRICING_HERMES.md` is still empty. Save it with the path at the top and it matches the requested format.

Everything below comes from three verified sources: the live Portal catalog (`GET https://inference-api.nousresearch.com/v1/models`, 200 OK, 411 entries, fetched just now), `~/.hermes/cache/endpoint_model_metadata.json` (822 entries incl. aliases/retired), and `portal.nousresearch.com` + local Hermes docs. No keys, `auth.json`, or home paths beyond the two non-secret cache files were read.

```markdown
# Hermes / Nous Portal — Pricing & Model Scout (2026-12-01)

Sources: live /v1/models (411 entries), ~/.hermes/cache/endpoint_model_metadata.json (822,
includes namespaced aliases + retired), portal.nousresearch.com, local hermes-agent docs.
All prices USD per 1M tokens.

## 1. Providers & Catalog

Configured: **Nous Portal** (primary, OAuth, logged in, Tool Gateway active) and **Anthropic**
(credential slot present but key not set). No OpenRouter/DeepSeek/GLM/Qwen/xAI API keys.
Status model: `tencent/hy4-flash:free` — see caveat in §2.

Families present: Anthropic (Opus 4.1–5.5, Sonnet 4.5–5.5, Haiku 4.5/5.5, Fable 5/5.1/5.2),
OpenAI (GPT-5.4-mini … GPT-6.2 Astra/Sol, Luna, Terra, FAST/FLEX variants), Google (Gemini 2.5–4
Neon/Hydrogen/Carbon/Argon), DeepSeek V3–V4.1, Qwen 3.x–3.8 + Qwen4-Max, GLM 4.5–5.3,
Kimi K2.5–K3.1, MiniMax M2.5–M3.1, Xiaomi MiMo, Tencent Hy3/Hy4, NVIDIA Nemotron,
Meta Muse, Sakana Fugu, Upstage Solar, StepFun Step 3.7/5, Aion, Cohere, Amazon Nova,
Baidu ERNIE, ByteDance Seed, Codestral, embeddings (bge/e5/mpnet/minilm/qwen3-embed).

Key prices (in / out / ctx / cache-read):
  anthropic/claude-opus-5.5        4.00 / 20.00 / 1.0M / 0.20
  anthropic/claude-sonnet-5.5      2.00 / 10.00 / 1.0M / 0.20
  anthropic/claude-haiku-5.5       0.10 /  0.50 / 1.0M / –
  anthropic/claude-fable-5.2       8.00 / 40.00 / 1.0M / –
  openai/gpt-6.2-astra             8.00 / 40.00 / 1.05M / 0.40
  openai/gpt-6.2-sol               2.00 / 10.00 / 1.05M / –
  openai/gpt-6-luna                0.10 /  0.50 / 1.05M / –
  openai/gpt-5.5-pro              30.00 /180.00 / 1.05M / –
  google/gemini-4-neon             3.00 / 15.00 / 1.0M / 0.15
  google/gemini-4-hydrogen         1.50 /  7.50 / 1.0M / 0.075
  google/gemini-3.8-flash          0.825/  4.125/ 1.0M / –
  x-ai/grok-4.7                    2.00 /  6.00 / 500K / –
  deepseek/deepseek-v4.1-flash-1017 0.03 / 0.12 / 1.0M / 0.0006  ← cache cheapest
  deepseek/deepseek-v4.1-flash     0.106/  0.513/ 1.0M / –
  deepseek/deepseek-v4-pro         1.32 /  3.96 / 1.0M / –
  qwen/qwen3.7-flash               0.03 /  0.13 / 1.0M / –
  qwen/qwen3.8-flash               0.15 /  0.47 / 1.0M / –
  qwen/qwen3.8-max-0902            2.00 /  6.00 / 1.0M / 0.25
  z-ai/glm-5.3-flash               0.12 /  0.40 / 1.0M / –
  z-ai/glm-5.3                     0.91 /  2.86 / 1.0M / –
  moonshotai/kimi-k3               0.99 /  8.99 / 1.0M / –
  minimax/minimax-m3.1-flash       0.15 /  0.60 / 1.0M / –
  xiaomi/mimo-v2.6-flash           0.14 /  0.28 / 1.0M / –
  nvidia/nemotron-3-super-120b     0.075/  0.40 / 262K / –
  meta/muse-spark-1.3              1.25 /  4.25 / 1.0M / –
  sakana/fugu-ultra                5.00 / 30.00 / 1.0M / –
  tencent/hy4-flash                0.07 /  0.281/ 1.0M / 0.003
  tencent/hy4                      0.167/  0.500/ 1.0M / 0.0084
  tencent/hy4-preview              0.834/  2.501/ 1.0M / 0.042
  upstage/solar-mini-4-5           0.01 /  0.04 / 524K / –   ← cheapest paid
  stepfun/step-3.7-flash           0.20 /  1.15 / 256K / –

## 2. Free, Batch, Credits, Limits

FREE — exactly two entries in the live catalog, both $0 in/out with 4 endpoints:
  stepfun/step-3.7-flash:free   256K ctx   (free-recommended chat + vision + compaction)
  upstage/solar-mini4:free      524K ctx
CAVEAT: the configured default `tencent/hy4-flash:free` is NOT in the live catalog; only paid
`tencent/hy4-flash` (0.07/0.281) exists. Hermes source says ":free is OpenRouter slug syntax;
Nous Portal will reject the model" — treat that default as fragile and switch to a listed id.

BATCH — `:batch` is a separate SKU, not a global toggle. Verified 50% off on Anthropic, OpenAI,
Google (opus-5.5 4/20→2/10; sonnet-5.5 2/10→1/5; fable-5.2 8/40→4/20; haiku-5.5 0.10/0.50→
0.05/0.25; gpt-6.2-astra 8/40→4/20; gemini-4-neon 3/15→1.5/7.5; hydrogen 1.5/7.5→0.75/3.75;
glm-5.3 0.91/2.86→0.28/1.25; glm-5.3-flash 0.12/0.40→0.023/0.068; minimax-m3 ≈75%).
BUT some ":batch" rows cost MORE than base (kimi-k3 0.99→2.28 in; v4.1-flash-1017 0.03→0.035;
qwen3.8-27b 0.06→0.16) because they price off a different upstream list. Always diff before use.
Batch = async queue: wrong for interactive turns, right for evals/sweeps/overnight digests.

SUBSCRIPTION (portal.nousresearch.com, current copy):
  Free  $0    free models only, standard rate limits, $0 credits
  Plus  $20   usage included within limits resetting daily/weekly/monthly; cloud agent 4GB/25GB
  Super $100  same, 4GB/100GB;  Ultra $200, 8GB/100GB
  · "pricier models use your included usage faster"  · API keys ALWAYS bill credits
    (pay-as-you-go), never included usage
  · top-ups +$10/$20/$50/$100/$200 via Stripe; crypto wallet via Privy; x402 (beta) pays
    per request in Solana USDC with no account, charged on max_tokens + small surcharge
  · eligible ChatGPT plan can supply inference with no paid Nous plan (tools/cloud extra)
Older third-party figures ($22/$110/$220 credits = "10% bonus", $10/$50/$100 rollover caps,
400–800 RPM) do NOT match the current Portal page — treat as stale, unverified.

RATE LIMITS: no per-model numbers exist anywhere I can read. All 411 live entries return
`per_request_limits: null`, and `hermes usage` reports no usage endpoint for this account. Tiers
only say "standard" vs "high". Do not quote RPM/TPM figures.

## 3. Cost-Efficiency Sweet Spots

A. Free tier (only two options): solar-mini4:free for 524K-ctx summarization/compaction;
   step-3.7-flash:free for general chat + vision. Use for all background/auxiliary lanes.

B. Ultra-cheap paid (output price is what dominates agent work):
   1. solar-mini-4-5        0.01/0.04   — cheapest capable small model, 524K
   2. deepseek-v4.1-flash-1017 0.03/0.12 — 1M ctx, cache read 0.0006/M (50x cheaper than input)
   3. qwen3.7-flash         0.03/0.13   — 1M ctx
   4. glm-5.3-flash:batch   0.023/0.068 — cheapest batch row in the catalog
   5. deepseek-v4-flash-0731 0.054/0.162 · nemotron-3.5-lightning 0.07/0.20
   6. tencent/hy4-flash     0.07/0.281  — 1M ctx, what this session runs on
   7. mimo-v2.6-flash       0.14/0.28   — best out-per-in ratio in class

C. Mid workhorses: glm-5.3-flash 0.12/0.40 · nemotron-3-super-120b 0.075/0.40 (262K) ·
   minimax-m3.1-flash 0.15/0.60 · gemini-3.8-flash:batch 0.375/1.875 · claude-haiku-5.5 0.10/0.50.

D. Deep reasoning: best value = glm-5.3:batch 0.28/1.25 (vs 0.91/2.86 base, same model);
   then deepseek-v4-pro 1.32/3.96; kimi-k3 0.99/8.99 (reasoning-heavy, pricey output);
   qwen3.8-max 2/6; claude-sonnet-5.5 2/10; gpt-6.2-sol 2/10; opus-5.5 4/20 only when it
   actually wins; gpt-5.5-pro 30/180 and fugu-ultra 5/30 are last-resort.

E. Cache economics: deepseek-v4.1-flash-1017 0.0006 read vs 0.03 in (2% of input) is the single
   best lever for long agent loops; hy4-flash 0.003 vs 0.07 (4.3%) is second. Structure prompts
   stable-prefix-first to hit these.

## 4. Routing Recommendations

| Task | Route | Why |
|---|---|---|
| Interactive coding/agent loops | hy4-flash or qwen3.7-flash | 1M ctx, ≤$0.13 out, 1s-class |
| Long-context repo/doc sweeps | deepseek-v4.1-flash-1017 | 1M ctx + 0.0006 cache read |
| Hard reasoning / math / proofs | glm-5.3:batch → deepseek-v4-pro → sonnet-5.5 | best $/quality ladder |
| Frontier-judgment calls | gpt-6.2-astra or opus-5.5 (with :batch) | use sparingly, 50% via batch |
| Bulk evals, sweeps, overnight | any `:batch` SKU, diff vs base first | async queue, ~50% off |
| Background/auxiliary lanes | the two free models | $0, never blocked by plan limits |
| Multimodal/vision | step-3.7-flash:free, gemini-4-*, mimo | free vision lane exists |
| Multi-model deliberation | `hermes moa` | cost × slot count — cap slots |
| Sub-agent fan-out | `delegate_task` on a cheap model | parallel children, same balance |

Hermes-unique vs other CLIs: one OAuth for 400+ models across labs (no per-vendor keys), Tool
Gateway (web search/extract, browser, FAL image gen incl. Krea chip, TTS/STT) billed to the same
balance, MoA + delegation + cron/gateway + cloud agent, mid-session `/model` switching.
Avoid: assuming flat rate-limit numbers, running interactive turns on `:batch`, ultra-long jobs on
$8/$40 flagships, and trusting `tencent/hy4-flash:free` as a durable default.
```

10-line summary:

```
1. Providers: Nous Portal only (Anthropic slot empty). 411 live models, 822 cached entries.
2. Only 2 genuinely free models: step-3.7-flash:free (256K), solar-mini4:free (524K).
3. Configured default tencent/hy4-flash:free is NOT in the live catalog — only paid hy4-flash (0.07/0.281). Fragile, switch it.
4. Cheapest paid: solar-mini-4-5 0.01/0.04; deepseek-v4.1-flash-1017 0.03/0.12 (1M ctx, cache 0.0006/M); qwen3.7-flash 0.03/0.13.
5. :batch = true 50% off on Anthropic/OpenAI/Google/GLM, but SOME batch rows cost more than base (kimi-k3 0.99→2.28) — diff first.
6. Best deep-reasoning value: glm-5.3:batch 0.28/1.25, then deepseek-v4-pro 1.32/3.96, sonnet-5.5 2/10.
7. Plans: Free $0 / Plus $20 / Super $100 / Ultra $200 — usage-included windows, API keys always bill credits.
8. Top-ups +$10–$200 Stripe, Privy wallet, x402 USDC beta; third-party "$22/$110/$220 + 10% bonus" figures are stale.
9. No rate-limit numbers exist: per_request_limits null on all 411 models, `hermes usage` has no endpoint.
10. Tool Gateway (search/browser/image/TTS) bills the same balance — budget it with inference, not separately.
```

Want me to write this to `scratch/SCOUT_PRICING_HERMES.md` and re-run the `hermes model` picker default off `hy4-flash:free`? Both need one more tool round.

session_id: local-2b45fd162e979bdedc89d0385d725f5aca9746e2b3e61b5b9c29b44952c721af
