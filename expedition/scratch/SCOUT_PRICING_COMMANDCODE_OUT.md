Updated 1.93.4 → 1.93.6
All write paths (`shell_command`, `write_file`, `edit_file`) are permission-blocked in this print-mode session — I can't create the file without `--yolo`. Here is the deliverable inline; save it to `$HOME/Projects/expedition/scratch/CLI_PRICING_SCOUT_COMMANDCODE.md`, or re-run with `--yolo` and I'll write it.

**10-line summary**
1. Aggregator (default provider = CommandCode), 109 models; strongest on *subsidized open-weight* frontier models.
2. Tiers: Go $1→$10 (10×), GOAT $10→$100 (10×), Pro $20→$110 (5.5×), Max 10× $100→$150, Max 20× $200→$300 (1.5×), MOAT $10/mo→70% off pay-as-you-go.
3. Credits are dollars, zero markup, roll over forever; extras $5–$500.
4. Rolling limits (included credits only): Go $2/$5, GOAT $20/$50, Pro $22/$55 (5h/weekly).
5. Free models: `flint-v1.0:free` + `glyph-cluster:free` — $0, 1000 req/day each.
6. Cheapest capable: Qwen 3.7 Flash $0.03/$0.13; Inkling 2 Mini $0.075/$0.30; Hy4 Flash $0.07/$0.281.
7. Unique scarce-elsewhere: ThinkingMachines Inkling-2-Mini, Xiaomi MiMo V2.6 Flash, Tencent Hy4, Meta Muse Contributor (~95% off).
8. Cache reads 10–50× cheaper — long stable sessions are the real cost lever.
9. Avoid `-ultrafast/-ultraspeed/-Fast/Max-Prime/HighSpeed/FlashX` (2–16× latency markup) and peak-hour DeepSeek.
10. Sweet spot = $1 Go / $10 GOAT on boosted flash models + free tier for non-sensitive work; Max only for Claude Opus/GPT-6 Astra access.

---

```markdown
# CommandCode (commandcode.ai) — Pricing & Model Scout

Scouted: 2026-12-01 · CLI v1.93.5–1.93.6 · Sources: official commandcode.ai/pricing, /docs/resources/pricing-limits, bundled product knowledge, live 109-model catalog.
Note: shell/write tools were permission-blocked this session; catalog comes from the authoritative generated catalog that drives /model and --list-models. No keys, tokens, or home paths accessed.

## 1. Model Catalog (109 models, $/1M in · out · cache-read)

Single-provider aggregator (default = CommandCode; all models route through your plan). Optional BYOK via /connect (150+ providers).

Open-weight families (differentiator):
- DeepSeek: v4-pro $0.66/$1.98·$0.022; v4-flash & v4.1-flash $0.15/$0.60·$0.003; -fast, -ultrafast, vision-exp. 1M ctx, hourly peak/off-peak.
- GLM: glm-5.3 $1.40/$4.40; glm-5.3-flash $0.15/$0.50·$0.03; -flashx $0.37/$1.25; 5.2/-fast, 5.1, 5.
- Qwen: Qwen3.7-Flash $0.03/$0.13·$0.006 (cheapest); Qwen4-Max $1.50/$4.50; 3.8-Max/-Prime/-0902, 3.8-Flash/-Omni/-27B, 3.7-Max/Plus.
- MiniMax: M3.1-flash $0.15/$0.60; M3 $0.30/$1.20 (50% deal, 2x usage); M2.7, M2.5.
- Xiaomi MiMo: pro $0.435/$0.87·$0.0036; pro-ultraspeed $4.35/$8.70; flash $0.14/$0.28·$0.0028. 1.05M ctx.
- ThinkingMachines: inkling $1/$4.05; inkling-small $0.50/$1.20; inkling-2-mini $0.075/$0.30·$0.015 (1.05M, 5 efforts) — unique.
- Tencent: hy4-flash $0.07/$0.281·$0.003; hy4/preview $0.834/$2.501; hy3-paid $0.14/$0.58.
- StepFun: Step-5 $1/$2.70; Step-3.7-Flash $0.20/$1.15; Step-3.5-Flash $0.09/$0.30.
- Kimi: K3.1-Pro $2/$10; K3 $3/$15; K2.7-Code $0.95/$4; K2.6, K2.5 $0.60/$3.
- Meta Muse: contributor tiers $0.10/$0.20·$0.002 (~95% off); spark-1.1/1.2/1.3 $1.25/$4.25; ember $0.10/$0.50; wonder $4/$20.
- Other: nemotron-3-ultra, nemotron-3.5-super-vl, LongCat-2.0 $0.30/$1.20, ling-3.1-flash $0.30/$0.90, mistral-large-4 $1.36/$4.18, ornith-1.5-122b.

Closed/frontier:
- Anthropic: Haiku 5.5 $0.10/$0.50 · Sonnet 5.5 $2/$10 · Opus 5.5 $4/$20 · Opus 5/4.8/4.7 $5/$25 · Fable 5.2 $8/$40 · Fable 5.1/5 $10/$50.
- OpenAI: GPT-6 Luna $0.10/$0.50 · 6.1 Terra $1/$5 · 6.2/6.1 Sol $2/$10 · 5.6 Sol $5/$30 · 5.3-Codex $2/$8 · 6 Astra $10/$50 · 6.2 Astra $8/$40.
- Google: 3.1 Flash Lite $0.25/$1.50 → 3.5–3.8 Flash $1.50/$7.50 → Gemini 4 Carbon/Argon $2/$10, Neon $3/$15.
- xAI: Grok 4.5/4.6/4.7 all $2/$6·$0.50.
- Sakana: Fugu Ultra $5/$30 (Max-only).

Free / subsidized / unique-cheap:
- flint-v1.0:free — $0, 1000 req/day (40B MoE, 2.5B active, 256K).
- glyph-cluster:free — $0, 1000 req/day (stealth reasoning, 256K).
- Qwen3.7-Flash $0.03/$0.13; inkling-2-mini $0.075/$0.30; hy4-flash $0.07/$0.281; muse-spark-1.3-contributor $0.10/$0.20; mimo-v2.6-flash $0.14/$0.28.

## 2. Pricing & Quota Structure

Tiers (+processing fee):
- Go $1 → $10 credits (10x), ~9K req. open + select premium (GPT-5.6 Luna, Grok 4.5, Qwen Max/Plus).
- GOAT $10 → up to $100 (10x), ~75K req. open + some closed.
- Pro $20 → up to $110 (5.5x), ~100K req. + Claude Sonnet/Haiku, GPT-5.x, Gemini 4.
- Max 10x $100 → $150 (1.5x), ~219K req. + Claude Opus 4.8, all premium.
- Max 20x $200 → $300 (1.5x), ~437K req. everything.
- MOAT $10/mo or $60/yr → pay-as-you-go, up to 70% off list, no usage windows.
- Team Pro $40 (pooled ~35K); Enterprise $5K+.

Credits: dollar-denominated, zero markup. Monthly reset; top-up /extra roll over and never expire; buy $5–$500.

Rolling rate limits (included credits only; on-demand exempt):
- Go: 5h $2, weekly $5 (docs FAQ cites $3/$6). GOAT $20/$50. Pro $22/$55. Max 10x $45/$90. Max 20x $90/$180. Team Pro $12/$24.
- Windows roll from first use; over a window, on-demand credits spend first. Rate-limit tier: Standard (Go/GOAT/Pro), Higher (Max 10x), Highest (Max 20x).

Cached-input discounts (10–50x): DeepSeek V4.1 Flash $0.15 vs $0.003 cache (50x); Qwen 3.7 Flash $0.03 vs $0.006; DeepSeek V4 Pro $0.66 vs $0.022. Anthropic/OpenAI bill cache-write separately. Typical request re-reads ~42–56K cached tokens.

Fast/ultrafast surcharge (avoid for cost):
- DeepSeek V4.1 Flash $0.15/$0.60 → Fast $0.16/$0.58 → Ultrafast $2.40/$9.60 (16x).
- MiMo Pro $0.435/$0.87 → UltraSpeed $4.35/$8.70 (10x).
- Qwen 3.8 Max $2/$6 → Max Prime $4/$12 (2x). GLM-5.3 Flash → FlashX ~2.5x. Kimi K2.7 → HighSpeed 2x.

Deals (auto-applied, stack with plan credits):
- MiniMax M3 50% off (2x usage; $47 GOAT / $57 Pro effective).
- Boosted allowances: DeepSeek V4.1 Flash ($10 Go/$100 GOAT/$110 Pro), GLM-5.3 Flash, Ling 3.1 Flash/1019 ($100 GOAT/$110 Pro), GLM-5.3 ($70 GOAT/$80 Pro).
- DeepSeek hourly: off-peak 17h/day = half price; peak 01–04 & 06–10 UTC Mon–Fri; weekends all off-peak.

## 3. Top Cost-Efficiency Sweet Spots (ranked)
1. Free tier: flint + glyph-cluster, 1000 req/day each, $0 (not ZDR-safe).
2. GOAT ($10) on boosted open models (DeepSeek V4.1 Flash / GLM-5.3 Flash / Ling 3.1 Flash) — full $100 allowance.
3. Qwen 3.7 Flash $0.03/$0.13 — cheapest capable model.
4. Inkling 2 Mini $0.075/$0.30, 1M ctx — unique ThinkingMachines.
5. Tencent Hy4 Flash $0.07/$0.281·$0.003 — unique Tencent long-context.
6. MiMo V2.6 Flash $0.14/$0.28 & Muse Spark 1.3 Contributor $0.10/$0.20 (~95% off).
7. MiniMax M3 $0.30/$1.20 (2x deal) — ~$600 effective on Max 20x.
8. Step 3.5 Flash $0.09/$0.30.

## 4. Routing Recommendations

| Task | Route to | Rationale |
|---|---|---|
| Bulk subagents / classify / summarize | Gemini 3.1 Flash Lite, Qwen 3.7 Flash, GPT-6 Luna, Claude Haiku 5.5 | $0.03–$0.30 in, cheap cache |
| Long-context refactors (1M) | DeepSeek V4.1 Flash, GLM-5.3 Flash, Inkling 2 Mini, Hy4 Flash | 1M ctx at flash price |
| Agentic coding, best value | DeepSeek V4 Pro, GLM-5.3, Qwen 3.8 Max, Kimi K2.7 Code | near-frontier, open prices |
| Unique non-US research variety | Inkling 2 Mini, MiMo V2.6, Hy4, Ling | scarce elsewhere |
| Free prototyping | flint-v1.0:free, glyph-cluster:free | $0, 1000 req/day |
| Frontier reasoning (Pro/Max) | Claude Sonnet/Opus 5.x, GPT-6.x Astra, Gemini 4 | premium-gated |
| AVOID | -ultrafast, -ultraspeed, -Fast, Max-Prime, HighSpeed, FlashX | 2x–16x latency markup |
| AVOID | Peak-hour DeepSeek (01–04, 06–10 UTC Mon–Fri) | 2x cost |
| AVOID | Max tiers for credit volume | 1.5x vs 10x; Max = access, not value |
| AVOID | Free/stealth models on sensitive code | may train; not CMD_ZDR=1 |

Bottom line: CommandCode's edge is subsidized open-weight frontier models (DeepSeek/GLM/Ling at 10x leverage + unique Tencent/ThinkingMachines/Xiaomi). Cheapest leverage: $1 Go / $10 GOAT, cache-heavy long sessions, boosted-flash models, off-peak DeepSeek, and the two free models for non-sensitive work. Pay for Pro/Max only for Claude Opus/GPT-6 Astra/Gemini 4 access.
```

The file couldn't be saved because this session blocks filesystem writes and shell. If you re-run with `--yolo`, I'll write it straight to `scratch/CLI_PRICING_SCOUT_COMMANDCODE.md`.
