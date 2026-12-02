# CLI Pricing Master Matrix — 2026-12-01 (synthesized from 3 scouts; no secrets)

## 1. OpenCode Go ($10/mo) — GLM first, DeepSeek second
| Rank | Model | Go cap (×$10) | Req/5h | $/1M in·out | Key facts |
|---|---|---|---|---|---|
| 1st | `opencode-go/glm-5.3` | **$200 = 20×** | 2,640 | 1.40·4.40 | Flagship long-horizon coding; ZDR; no region gate; NO peak multiplier; text-only |
| 2nd | `opencode-go/deepseek-v4.1-flash` | $100 = 10× | **43,300** | 0.15·0.60 | 667M/167M tokens; **384K output**; vision; ZDR; needs Global region; **2× peak Mon–Fri 01–04 & 06–10 UTC** |
| 3rd | `opencode-go/hy4-flash` | $100 = 10× | **60,700** | 0.07·0.281 | Raw-token king (1.43B in); but only 66K output, "everyday" tier |
| Cheap | `opencode-go/glm-5.3-flash` | $60 = 6× | 6,320 | 0.15·0.50 | Multimodal daily driver |
- **Why GLM first:** 20× is the highest finite allowance (next best is half); flagship quality, ZDR, flat pricing, predictable. **Why DeepSeek V4.1 Flash second (NOT V4 Pro):** 16× GLM's request rate, cheap tokens, huge output; V4 Pro is a **trap** (1.5× cap, 1,040 req/5h, 2× peak). Route peak windows to GLM/Hy4.
- **AVOID on Go:** `deepseek-v4-pro` · `kimi-k3`/`kimi-k3.1-pro` (98/147 req/5h) · `qwen3.8-max`/`qwen4-max`/`grok-4.7`/`gemini-4-argon`/`step-5` (≤3×) · `hy4-preview` · `gpt-5.6-luna` · `minimax-m3.1-flash` · Muse contributors (train on data) · `glm-5.2` (deprecated) · `iceman-contributor-free`. Overflow: pay-as-you-go `opencode/*` sale (60% off) beats Extra Usage.
## 2. Hermes / Nous Portal — free, :batch, paid sweet spots
| Rail | Sweet spots (per-1M $ in·out) |
|---|---|
| `:free` + ultra-cheap | Tencent Hy4 flash (1M ctx) > Solar Mini 4 > Step 3.7 Flash = $0 (50 RPM, dynamic list); Solar Mini 4.5 $0.01/$0.04 · DeepSeek Flash Latest $0.02/$0.20 · Ling 3.0 Flash $0.02/$0.06 · Qwen3.7 Flash $0.03/$0.13 — pin for aux slots/delegation |
| `:batch` | **GLM 5.3 batch $0.28/$1.25** · DeepSeek V4.1 Flash batch $0.05/$0.15 · Kimi K3.1 Pro batch $0.37/$5.58 — ~50% off, async only |
| Tiers | Free $0 · Plus $20→$22 credits · Super $100→$110 (5×) · Ultra $200→$220 (10×); credits = **vendor list rates, NOT discounts**; API keys always bill credits, never plan usage; cache_read 75–90% off — mid-chat `/model` switches invalidate it |
| Paid deep-reasoning | **DeepSeek V4 Pro $1.32/$3.96** · GLM 5.3 $0.91/$2.86 · Claude Opus 5.5 $4/$20 · GPT-6.2 Sol $2/$10 — reserve flagships for hard work |
## 3. CommandCode — pricing/credits & unique models
| Tier | Pay→Get | Multiple | Limits (5h/wk) | Unlocks |
|---|---|---|---|---|
| Go | $1→$10 | 10× | $2/$5 | open + select premium |
| **GOAT** | $10→$100 | **10×** | $20/$50 | boosted DeepSeek/GLM-Flash/Ling — **best value** |
| Pro | $20→$110 | 5.5× | $22/$55 | + Claude Son/Haiku, GPT-5.x, Gemini 4 |
| Max 10x/20x · MOAT | $100→$150 / $200→$300 | 1.5× | $45–90/$90–180 | Claude Opus, GPT-6 Astra, Fugu Ultra · MOAT: $10/mo → 70% off PAYG, no windows |
- **Unique models:** ThinkingMachines **Inkling-2-Mini $0.075/$0.30** (1M ctx, 5 efforts) · Tencent Hy4 · Xiaomi MiMo V2.6 · Meta Muse Contributor ~95% off · Ling 3.1. Free: `flint-v1.0:free` + `glyph-cluster:free` (1,000 req/day, not ZDR). Cache reads 10–50× cheaper. **AVOID** `-ultrafast/-ultraspeed/Fast/FlashX/Max-Prime` (2–16× markup), peak DeepSeek, Max tiers for volume.

## 4. Recommended model-per-CLI assignment
| CLI | Plan | Anchor | Volume/second | Budget/fallback | Niche |
|---|---|---|---|---|---|
| **OpenCode Go** | $10 | `go/glm-5.3` (20×) | `go/deepseek-v4.1-flash` off-peak | `go/hy4-flash` · free `ds-v4.1-flash-free` | `opencode/kimi-k3.1-pro` PAYG (1M out) |
| **Hermes** | Plus $20 | Claude Opus 5.5 / GLM 5.3 | `:batch` GLM 5.3, DeepSeek Flash | `hy4-flash:free` · Solar Mini 4.5 | Hermes Cloud cron + Tool Gateway |
| **CommandCode** | GOAT $10 | DeepSeek V4 Pro / GLM-5.3 | boosted DeepSeek V4.1 Flash | Qwen3.7 Flash · Inkling-2-Mini | Inkling/MiMo/Hy4/Ling (scarce elsewhere) |

**Rule of thumb:** GLM-5.3 anchor everywhere cheap; DeepSeek V4.1 Flash for volume off-peak; Claude Opus/GPT-6 Astra only on tiers that include them; free/stealth models never for private code.
