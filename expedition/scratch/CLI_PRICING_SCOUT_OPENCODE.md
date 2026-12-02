# OpenCode & OpenCode Go — Pricing, Quota, Model Catalog & Routing Scout

**Date:** 2026-12-01  
**CLI:** `opencode v2.4.3`  
**Scope:** `opencode models`, `opencode auth list` (provider names only), public model metadata APIs, and public docs/pricing pages. **No API keys, tokens, credentials, or auth files were read.**  
**Primary sources:** `https://opencode.ai/inference/go/v1/models`, `https://opencode.ai/inference/v1/models`, `https://opencode.ai/docs/console/go/`, `https://opencode.ai/docs/console/models/`, `https://opencode.ai/pricing`, `https://models.dev/api.json`.

---

## 1. Available Providers & Models

### 1.1 Configured providers

`opencode auth list` shows only:

| Provider | Auth state |
|---|---|
| **OpenCode** | stored |

No third-party/BYOK provider IDs appear in `opencode models`. The CLI catalog is entirely `opencode/*` + `opencode-go/*`.

### 1.2 Catalog size

`opencode models` → **58 chat entries**:

| Namespace | Count | Notes |
|---|---:|---|
| `opencode-go/*` | 29 | Paid Go subscription models + 2 free models |
| `opencode/*` | 29 | Pay-as-you-go + 11 free chat models |
| Other providers | 0 | None configured |

The public full catalog (`/inference/v1/models`) has ~109 entries including decision, embedding, image, voice, and transcription models. The CLI exposes only chat models.

### 1.3 `opencode-go/*` model list (29)

| Family | Model IDs |
|---|---|
| **GLM** | `glm-5.3`, `glm-5.3-flash` |
| **DeepSeek** | `deepseek-v4.1-flash`, `deepseek-v4-pro` |
| **OpenAI** | `gpt-6-luna`, `gpt-5.6-luna` |
| **Anthropic** | `claude-haiku-5-5` |
| **Google** | `gemini-4-argon` |
| **xAI** | `grok-4.7` |
| **Qwen** | `qwen4-max`, `qwen3.8-max`, `qwen3.8-flash`, `qwen3.7-plus` |
| **Kimi** | `kimi-k3`, `kimi-k3.1-pro` |
| **MiniMax** | `minimax-m3`, `minimax-m3.1-flash` |
| **MiMo** | `mimo-v2.6-flash`, `mimo-v2.6-pro` |
| **Hy / Tencent** | `hy4`, `hy4-flash`, `hy4-preview`, `hy3` |
| **LongCat** | `longcat-2.5` |
| **StepFun** | `step-5` |
| **Muse / Meta** | `muse-spark-1.2-contributor`, `muse-spark-1.3-contributor` |
| **Free on Go** | `beam-free`, `iceman-contributor-free` |

> `glm-5.2` still appears on the public marketing pricing page, but is **absent from the CLI and the billing metadata API** — it was deprecated on 2026-11-19. Do not route new work to it.

### 1.4 `opencode/*` model list (29)

**Free chat models (11):**

`beam-free`, `big-pickle`, `deepseek-v4.1-flash-free`, `flint-40b-free`, `hy4-flash-free`, `iceman-free`, `mimo-v2.6-flash-free`, `nemotron-3.5-lightning-free`, `nemotron-3.5-super-vl-free`, `seaglass-alpha-free`, `tidepool-alpha-free`

**Paid chat models (18):**

`claude-fable-5-2`, `deepseek-v4.1-flash`, `gemini-4-argon`, `gemini-4-carbon`, `gemini-4-hydrogen`, `gemini-4-neon`, `gpt-6-luna`, `gpt-6.1-sol`, `gpt-6.2-astra`, `gpt-6.2-sol`, `kimi-k3`, `kimi-k3.1-pro`, `minimax-m3`, `mistral-large-4`, `muse-ember-1.0`, `muse-spark-1.3`, `muse-wonder-1.0`, `qwen3.8-flash`

---

## 2. OpenCode Go — Exact Pricing & Quota Structure

### 2.1 Plans

| Plan | Price | Included usage | Key mechanics |
|---|---:|---|---|
| **Go** | **$10/month** | Lower-cost access to all Go models | One personal allowance; best unit economics |
| **Go Plus** | **$40/month** | Higher limits on the same models | Same token rates; roughly 2×–4× the Go cap depending on model |
| **Go Teams** | **$20/member/month** (2-member minimum → **$40/month**) | Each member gets their own limits | Teams cap = **Go cap + $5** on every model; service accounts not covered |

Additional plan rules:

- Go/Plus cover the subscriber **and the workspace’s API keys**. Other invited members use free models or workspace balance unless the workspace upgrades to Teams.
- Teams upgrades are prorated; the second seat is free; later mid-period joins pay $20 and get a full monthly allowance.
- Go can be paid by card or workspace credit. Credit renewals retry after 1, 3, and 7 days; after the last failure, Go ends.
- Refund possible within 14 days if almost none of the allowance was used.
- Cancel anytime; access remains until the end of the paid period.

### 2.2 Metering rules (the important part)

1. **One shared allowance across all paid Go models.** Switching models draws from the same pool.
2. **5-hour rolling limit = 20% of the monthly allowance.** The window starts on first use and lasts five hours.
3. **Weekly limit = 50% of the monthly allowance.** Resets **Monday 00:00 UTC**.
4. **Monthly allowance = 100%.** Resets when the new paid period starts.
5. **Each model’s “monthly limit” is its exclusive-use capacity.** Example from the docs: $1.50 of usage on a model with a $15 monthly limit uses 10% of the pool; $6 on a $60-limit model also uses 10%.
6. **No per-request fee on Go.** Usage is metered by tokens against the model’s dollar-denominated cap. The “requests / 5 hr” figures are estimates, not hard request quotas.
7. **Token prices are identical across Go, Plus, and Teams.** The difference is only the cap.
8. **Extra Usage:** opt-in fallback to Console credit after a limit is hit. Teams starts with Extra Usage on. Without it, requests stop until the window resets.
9. **Free-model fallback:** when a Go limit is reached, free models remain usable and do **not** consume the Go allowance.
10. **Decision/embedding models:** billed at list price with **no Go discount**; their monthly cap equals the plan price ($10 Go / $40 Plus / $15 Teams).
11. **DeepSeek peak multiplier:** `deepseek-v4.1-flash` and `deepseek-v4-pro` carry a **2× usage multiplier** on **Monday–Friday, 01:00–04:00 UTC and 06:00–10:00 UTC**. GLM, Hy4, MiMo, Qwen, etc. have no such multiplier.
12. **Client requirements:** Go is for coding-agent traffic. Clients must send a real user agent and a stable `x-opencode-session` header. Apps that cannot send a session ID cannot use Go models (they can use pay-as-you-go Console models).
13. **Privacy/regions:** default allowed regions are **Europe & United States**, and paid endpoints that train on requests are blocked. To use **DeepSeek V4.1 Flash / V4 Pro** or **LongCat 2.5**, an owner/admin must select **Global** under Settings › Privacy. Muse Spark Contributors require explicitly allowing training endpoints. DeepSeek’s ZDR agreement is monthly and currently valid through **2026-12-31**.

### 2.3 Full Go value table (29 chat models)

**Columns:** Go / Plus / Teams monthly cap · value multiple vs $10 Go · est. requests per 5 hr (Go) · Go metering $/1M input / output · context / max output · included input / output tokens if that model were used exclusively · privacy/notes.

| Model ID | Go / Plus / Teams | ×Go | Req/5h | In / Out $ | Ctx / Out | Included In / Out tokens | Notes |
|---|---:|---:|---:|---:|---:|---:|---|
| `glm-5.3` | $200 / $400 / $205 | **20.0×** | 2,640 | $1.40 / $4.40 | 1M / 131K | 143M / 45M | ZDR; text-only; flagship long-horizon coding |
| `hy4-flash` | $100 / $200 / $105 | **10.0×** | 60,700 | $0.07 / $0.281 | 1M / 66K | 1.43B / 356M | ZDR; everyday/low-cost tier; image input |
| `deepseek-v4.1-flash` | $100 / $200 / $105 | **10.0×** | 43,300 | $0.15 / $0.60 | 1M / 384K | 667M / 167M | ZDR; 2× peak; image input; 384K output |
| `muse-spark-1.2-contributor` | $60 / $120 / $65 | 6.0× | 45,300 | $0.10 / $0.20 | 1M / 131K | 600M / 300M | **Trains on data; limited regions** |
| `muse-spark-1.3-contributor` | $60 / $120 / $65 | 6.0× | 45,300 | $0.10 / $0.20 | 1M / 131K | 600M / 300M | **Trains on data; limited regions** |
| `mimo-v2.6-flash` | $60 / $120 / $65 | 6.0× | 30,100 | $0.14 / $0.28 | 1M / 131K | 429M / 214M | ZDR; text/image/audio/video input |
| `longcat-2.5` | $60 / $240 / $65 | 6.0× | 11,400 | $0.30 / $1.20 | 1M / 262K | 200M / 50M | ZDR; requires Global region |
| `glm-5.3-flash` | $60 / $180 / $65 | 6.0× | 6,320 | $0.15 / $0.50 | 1M / 131K | 400M / 120M | ZDR; multimodal; efficient coding/agent tier |
| `qwen3.7-plus` | $60 / $180 / $65 | 6.0× | 4,310 | $0.40 / $1.60 | 1M / 66K | 150M / 38M | ZDR |
| `hy3` | $60 / $240 / $65 | 6.0× | 4,300 | $0.14 / $0.58 | 256K / 128K | 429M / 103M | ZDR |
| `minimax-m3` | $60 / $180 / $65 | 6.0× | 3,210 | $0.30 / $1.20 | 1M / 131K | 200M / 50M | ZDR |
| `hy4` | $60 / $240 / $65 | 6.0× | 2,710 | $0.834 / $2.501 | 1M / 66K | 72M / 24M | ZDR; image input |
| `kimi-k3.1-pro` | $60 / $120 / $65 | 6.0× | 147 | $2.00 / $10.00 | 1M / 1M | 30M / 6M | ZDR; 1M output; marketing page still says $15/$60 — verify in Console |
| `qwen3.8-flash` | $30 / $90 / $35 | 3.0× | 5,400 | $0.15 / $0.47 | 1M / 131K | 200M / 64M | ZDR; vision-language |
| `hy4-preview` | $30 / $120 / $35 | 3.0× | 1,350 | $0.834 / $2.501 | 1M / 66K | 36M / 12M | ZDR; dominated by `hy4` |
| `gemini-4-argon` | $30 / $120 / $35 | 3.0× | 566 | $4.00 / $20.00 | 1M / 66K | 8M / 2M | Retained; no ZDR |
| `minimax-m3.1-flash` | $20 / $80 / $25 | 2.0× | 3,880 | $0.15 / $0.60 | 1M / 512K | 133M / 33M | ZDR; 512K output |
| `gpt-6-luna` | $15 / $60 / $20 | 1.5× | 4,230 | $0.10 / $0.50 | 1.05M / 128K | 150M / 30M | Retained; no ZDR |
| `claude-haiku-5-5` | $15 / $60 / $20 | 1.5× | 3,850 | $0.10 / $0.50 | 1M / 128K | 150M / 30M | Retained; no ZDR |
| `mimo-v2.6-pro` | $15 / $60 / $20 | 1.5× | 3,260 | $0.435 / $0.87 | 1M / 131K | 34M / 17M | ZDR |
| `gpt-5.6-luna` | $15 / $60 / $20 | 1.5× | 2,050 | $0.20 / $1.20 | 1.05M / 128K | 75M / 13M | Retained; dominated by GPT-6 Luna |
| `deepseek-v4-pro` | $15 / $60 / $20 | 1.5× | 1,040 | $0.66 / $1.98 | 1M / 384K | 23M / 8M | ZDR; **2× peak**; flagship but poor Go value |
| `qwen4-max` | $15 / $60 / $20 | 1.5× | 463 | $1.50 / $4.50 | 1M / 262K | 10M / 3M | ZDR |
| `step-5` | $15 / $60 / $20 | 1.5× | 426 | $1.00 / $2.70 | 1M / 66K | 15M / 6M | ZDR |
| `grok-4.7` | $15 / $60 / $20 | 1.5× | 169 | $2.00 / $6.00 | 500K / 500K | 8M / 3M | Retained; no ZDR |
| `qwen3.8-max` | $15 / $60 / $20 | 1.5× | 162 | $2.00 / $6.00 | 1M / 131K | 8M / 3M | ZDR |
| `kimi-k3` | $15 / $60 / $20 | 1.5× | 98 | $3.00 / $15.00 | 1M / 1M | 5M / 1M | ZDR; lowest request allowance |
| `beam-free` | Free | ∞ | ∞ | $0 / $0 | 1M / 131K | ∞ / ∞ | 30-day retention, no training; limited regions |
| `iceman-contributor-free` | Free | ∞ | ∞ | $0 / $0 | 262K / 131K | ∞ / ∞ | **Trains on data; not ZDR** |

**Reading the “×Go” column:** it is `monthly cap ÷ $10`. It is the cleanest proxy for included value per subscription dollar. Go is the unit-economics sweet spot; Plus is for absolute capacity, not a better rate (e.g., GLM is 20× on Go but 10× on Plus). Teams is per-member and slightly worse per dollar, but each member gets an independent pool.

### 2.4 GLM family vs DeepSeek family vs everyone else

| Metric | `glm-5.3` | `glm-5.3-flash` | `deepseek-v4.1-flash` | `deepseek-v4-pro` |
|---|---:|---:|---:|---:|
| Go monthly cap | **$200** | $60 | $100 | $15 |
| Value multiple | **20×** | 6× | 10× | 1.5× |
| Req / 5 hr | 2,640 | 6,320 | **43,300** | 1,040 |
| Input / output $ | $1.40 / $4.40 | $0.15 / $0.50 | $0.15 / $0.60 | $0.66 / $1.98 |
| Included input / output tokens | 143M / 45M | 400M / 120M | **667M / 167M** | 23M / 8M |
| Context / max output | 1M / 131K | 1M / 131K | 1M / **384K** | 1M / **384K** |
| Modalities | text | text + image + video | text + image | text |
| ZDR / training | ZDR, no training | ZDR, no training | ZDR, no training | ZDR, no training |
| Peak 2× multiplier | No | No | **Yes** (weekday 01–04, 06–10 UTC) | **Yes** (same) |
| Region gate | None | None | Needs Global region opt-in | Needs Global region opt-in |
| Positioned as | Flagship long-horizon coding/agents | Efficient coding/agent tier | Improved reasoning/coding/agentic + vision | Flagship DeepSeek coding/reasoning |

#### Why GLM-first is optimal on Go

1. **Highest finite allowance on the plan: $200 = 20× the $10 subscription.** No other paid Go model gives more included value. Even Hy4 flash and DeepSeek V4.1 Flash, the next-best at $100, are half that.
2. **Flagship capability, not a budget tier.** The vendor description is explicitly “flagship GLM model for long-horizon coding, agents, and complex project delivery.” That is exactly the workload where retries and long context are expensive; using a weaker model first often costs more in retries than it saves in token price.
3. **Flat pricing.** GLM has no peak multiplier. DeepSeek’s 2× weekday windows can silently double consumption. GLM is the predictable default.
4. **ZDR, no training, no region gate.** It is the safest high-capacity default for private code. DeepSeek is also ZDR but requires a Global-region opt-in; Muse contributors train on data; GPT/Gemini/Claude Haiku retain data.
5. **2,640 requests / 5 hr is enough for interactive agent work** (~528/hour). The lower request count versus DeepSeek reflects heavier per-request token usage, not a hard blocker.

#### Why DeepSeek-second is optimal — but specifically V4.1 Flash, not V4 Pro

1. **V4.1 Flash is the volume/agentic workhorse:** 10× cap, **43,300 req/5 hr** (16.4× GLM’s request allowance), **667M input / 167M output tokens** included, 384K max output, image input, ZDR.
2. **It is the best “quality-weighted” second pick.** Its 384K output is 2.9× GLM’s 131K, and its token price is ~9.3× cheaper on input and ~7.3× cheaper on output. For high-volume subagents, test generation, migrations, and screenshot/UI tasks, it consumes a much smaller fraction of the shared pool per equivalent task.
3. **V4 Pro is not the second pick on Go.** Despite being the DeepSeek flagship, its Go cap is only **$15 (1.5×)** and only **1,040 req/5 hr**. It also has the 2× peak multiplier. It is a specialist model to call sparingly, or to use via `opencode/deepseek-v4-pro` pay-as-you-go — not a Go daily driver.
4. **Peak scheduling matters:** during **Mon–Fri 01:00–04:00 and 06:00–10:00 UTC**, DeepSeek burns allowance at 2×. Route those windows to GLM/GLM-Flash/Hy4 and use DeepSeek outside them.

#### Honest caveat: Hy4 flash is the raw-throughput king

If the only metric is included tokens, `hy4-flash` beats DeepSeek V4.1 Flash:

- **10× cap**, **60,700 req/5 hr**, **$0.07/$0.281**, **1.43B input / 356M output tokens**.
- But it is explicitly a **“lower-cost Hy4 tier for everyday agent and productivity tasks”**, and its max output is only **65,536** vs DeepSeek’s **384,000**.
- So: **DeepSeek-second for coding-agent quality + long output + vision; Hy4 flash as the third/overflow model when 65K output is enough and raw volume matters.**

#### Why not the rest as the second pick

| Model family | Go cap / req | Why it loses to GLM/DeepSeek |
|---|---|---|
| `mimo-v2.6-flash` | 6× / 30,100 | Strong multimodal budget model, but half DeepSeek’s cap and 131K output. Good third choice. |
| `mimo-v2.6-pro` | 1.5× / 3,260 | Pro tier but only 1.5× cap; dominated by Flash on Go economics. |
| `qwen3.8-flash` | 3× / 5,400 | Cheap and vision-capable, but only 3× and 131K output; use as a budget alternative. |
| `qwen3.7-plus`, `qwen3.8-max`, `qwen4-max` | 6× / 1.5× / 1.5× | Low request counts (162–4,310) and high token prices; Qwen Max burns the pool fast. |
| `kimi-k3` / `kimi-k3.1-pro` | 1.5× / 6× | 98 / 147 req per 5 hr and $3/$15 or $2/$10. Excellent for 1M output, terrible as a Go daily driver. |
| `gemini-4-argon` | 3× / 566 | $4/$20 and retained data; expensive and low request allowance. |
| `grok-4.7` | 1.5× / 169 | $2/$6 and retained data; niche value only. |
| `step-5` | 1.5× / 426 | $1/$2.70, 66K output; low cap. |
| `minimax-m3` / `m3.1-flash` | 6× / 2× | M3 is okay but GLM-5.3-Flash has the same 6× cap, 2× the requests, cheaper output. M3.1 Flash is strictly dominated. |
| `hy4-preview` | 3× / 1,350 | Same token price as `hy4` but half the cap and half the requests. Use `hy4`. |
| `gpt-5.6-luna` | 1.5× / 2,050 | Same cap as GPT-6 Luna, but half the requests and 2.4× the output price. Use GPT-6 Luna. |
| `claude-haiku-5-5` | 1.5× / 3,850 | Cheap, but only 1.5× cap and retained data. Lightweight tasks only. |
| `longcat-2.5` | 6× / 11,400 | Good volume, but requires Global region and costs $0.30/$1.20. Niche. |
| Muse contributors | 6× / 45,300 | Great raw value, but **trains on your data** and is region-limited. Avoid for private code. |

### 2.5 Sweet spots & overflow economics

- **Best included-value model on Go:** `glm-5.3` (20×). Use it for the hardest work first.
- **Best volume model on Go:** `deepseek-v4.1-flash` (10×, 43,300 req/5h, 384K output) — outside DeepSeek peak windows.
- **Best cheap workhorse on Go:** `glm-5.3-flash` (6×, 6,320 req/5h, $0.15/$0.50, multimodal) or `hy4-flash` (10×, 60,700 req/5h, $0.07/$0.281, 66K output).
- **Best raw token hoard:** `hy4-flash` — but quality/output cap makes it third, not second.
- **Best free fallback:** `opencode/deepseek-v4.1-flash-free` (200K/32K, image input, ZDR) and `opencode/hy4-flash-free` (1M/66K, ZDR).
- **Overflow beyond Go limits:** use the included allowance first (it is prepaid), then compare Console pay-as-you-go. Public Console pricing currently shows:
  - `opencode/glm-5.3`: **$0.56 / $1.76** (60% off list) vs Go metering **$1.40 / $4.40**.
  - `opencode/deepseek-v4.1-flash`: **$0.12 / $0.48** (60% off list) vs Go metering **$0.15 / $0.60**.
  - If Extra Usage bills at the Go metering rate, switching to the `opencode/*` sale model for overflow is cheaper per token. Verify the actual Extra Usage rate in Console before relying on this.

---

## 3. Free-Tier Models on `opencode/*`

### 3.1 Free chat catalog (11 models)

| Model ID | Ctx / Max out | Inputs | Data policy | Best use / caveat |
|---|---:|---|---|---|
| `deepseek-v4.1-flash-free` | 200K / 32K | text + image | **ZDR, no training** | Best free coding/agent model; reduced 200K/32K vs paid 1M/384K |
| `hy4-flash-free` | 1M / 66K | text + image | **ZDR, no training** | Best free long-context light agent; 66K output cap |
| `beam-free` | 1M / 131K | text | No training; 30-day retention | Long output + 1M context; **limited regions** |
| `nemotron-3.5-super-vl-free` | 1M / 131K | text + image | NVIDIA trial logging | Best free vision model; **do not send confidential data** |
| `nemotron-3.5-lightning-free` | 262K / 262K | text | NVIDIA trial logging | Huge output cap, fast agentic; trial logging |
| `mimo-v2.6-flash-free` | 200K / 32K | text/image/audio/video | Feedback collection | Multimodal free option; 32K output |
| `big-pickle` | 200K / 32K | text | Data may be used to improve | Stealth reasoning model; non-private work only |
| `iceman-free` | 262K / 131K | text | Data retained/used to improve | Stealth model; non-private work only |
| `seaglass-alpha-free` | 1M / 131K | text | Data retained/used to improve | Stealth reasoning; non-private work only |
| `tidepool-alpha-free` | 1M / 131K | text | Data retained/used to improve | Stealth model; non-private work only |
| `flint-40b-free` | 262K / 65K | text | May be used to improve; 30-day retention | Open-weight MoE, ~2.5B active; local coding agents |

### 3.2 Free-tier limits & reliability

- **Daily request cap:** the public FAQ says free models have a **daily request limit**, but the exact number is **not published** in the docs or the models metadata API. There is no per-model request field exposed. Treat it as a soft daily cap that can change.
- **No account required** to start with free models.
- **Free-tier chat models are only available from inside OpenCode.** Other clients get HTTP `403`; paid/Go models are required for external harnesses.
- **Limited-time / best-effort:** most free models are explicitly “for a limited time” or “stealth”; they can disappear or change without notice.
- **Reliability:** expect throttling/queueing at peak; free models are not suitable for production SLAs. Keep a Go or paid fallback.
- **Privacy:** DeepSeek Free, Hy4 flash Free, and Beam Free are ZDR/no-training (Beam retains 30 days for safety). Nemotron free endpoints are trial/logged. Big Pickle, Tidepool, Seaglass, Iceman, Flint may retain/use data. Do not put secrets or proprietary code through the non-ZDR free models.
- **Free models do not consume Go allowance** — they are the documented fallback when a Go limit is hit.

---

## 4. Actionable Routing Recommendation Table

| Workload | Primary | Secondary / fallback | Avoid on Go | Why |
|---|---|---|---|---|
| Hard multi-file coding, architecture, long-horizon agent, complex refactor | **`opencode-go/glm-5.3`** | `opencode-go/glm-5.3-flash` → `opencode-go/deepseek-v4.1-flash` | `kimi-k3`, `kimi-k3.1-pro`, `qwen3.8-max`, `grok-4.7`, `gemini-4-argon` | GLM-5.3 has the highest cap (20×), flagship coding quality, ZDR, flat pricing |
| High-volume codegen, tests, migrations, subagent fan-out | **`opencode-go/deepseek-v4.1-flash`** (off-peak) | `opencode-go/hy4-flash` → `opencode-go/glm-5.3-flash` | `deepseek-v4-pro` | 43,300 req/5h, 10× cap, 384K output, cheap tokens; V4 Pro cap is only $15 |
| Work during Mon–Fri 01–04 / 06–10 UTC | **`opencode-go/glm-5.3`** or **`glm-5.3-flash`** | `opencode-go/hy4-flash` | `deepseek-v4.1-flash`, `deepseek-v4-pro` | DeepSeek has a 2× usage multiplier in those windows; GLM does not |
| Screenshot/UI/visual reasoning, image input | **`opencode-go/deepseek-v4.1-flash`** | `opencode-go/glm-5.3-flash` → free `nemotron-3.5-super-vl-free` | `glm-5.3` (text-only), `deepseek-v4-pro` (text-only) | DeepSeek and GLM-Flash accept images; GLM-5.3 does not |
| Output > 131K tokens in one response | **`opencode-go/deepseek-v4.1-flash`** (384K) | `opencode-go/kimi-k3.1-pro` (1M, low cap) | GLM models (131K cap) | DeepSeek gives 384K output at a 10× cap; Kimi’s 1M output costs too much allowance |
| Cheap bulk/boilerplate, simple edits, docs | **`opencode-go/glm-5.3-flash`** | `opencode-go/hy4-flash` → `opencode-go/mimo-v2.6-flash` | Expensive flagships (`kimi-k3`, `qwen3.8-max`, `gemini-4-argon`, `grok-4.7`) | GLM-Flash is 6× at $0.15/$0.50; Hy4 flash is 10× at $0.07/$0.281 |
| Zero-cost / no subscription | **`opencode/deepseek-v4.1-flash-free`** | `opencode/hy4-flash-free` → `opencode/beam-free` | Paid models for throwaway work | Best free coding model with ZDR; Hy4 free for 1M context; Beam free for 131K output |
| Privacy-sensitive code / confidential data | **`opencode-go/glm-5.3`** or **`glm-5.3-flash`** | `opencode-go/deepseek-v4.1-flash` (ZDR, Global region) | Muse contributors, `iceman-*`, Big Pickle/Tidepool/Seaglass, Nemotron free, GPT/Gemini/Claude Haiku (retained) | GLM/DeepSeek are ZDR/no-training; contributors and stealth free models train or retain |
| Beyond Go limits / overflow | **`opencode/glm-5.3`** or **`opencode/deepseek-v4.1-flash`** (60% off PAYG) | `opencode/deepseek-v4.1-flash-free` | Extra Usage at full Go rates if Console sale is cheaper | Included Go allowance is prepaid; after it, Console sale pricing is lower per token |
| 1M-output / 3D / financial research niche | **`opencode/kimi-k3.1-pro`** (PAYG) | `opencode/gemini-4-argon` (PAYG) | Don’t burn Go cap on them | 1M output and specialist strengths, but 147 req/5h and $2/$10 on Go |
| Frontend design / office productivity | **`opencode/qwen4-max`** (PAYG) | `opencode/gpt-6.2-sol` (PAYG) | Don’t use Qwen4 Max on Go | Strong design model, but only 1.5× and 463 req/5h on Go |

### 4.1 Quick “avoid on `opencode-go`” list

Do not make these your Go daily driver; use them only for a specific capability, or pay-as-you-go on `opencode/*`:

- `deepseek-v4-pro` — 1.5× cap, 1,040 req/5h, 2× peak; flagship but terrible Go value.
- `kimi-k3` — 1.5×, 98 req/5h, $3/$15; lowest request allowance.
- `kimi-k3.1-pro` — 6× per API but only 147 req/5h; marketing page still says $15/$60.
- `qwen3.8-max`, `qwen4-max`, `grok-4.7`, `gemini-4-argon`, `step-5` — 1.5×–3× caps and <600 req/5h.
- `hy4-preview` — same price as `hy4`, half the cap and half the requests.
- `gpt-5.6-luna` — same cap as GPT-6 Luna, half the requests, higher output price.
- `minimax-m3.1-flash` — 2× cap, dominated by GLM-5.3-Flash (6×, cheaper output).
- `minimax-m3`, `qwen3.7-plus` — 6× but fewer requests and higher token prices than GLM-5.3-Flash.
- `muse-spark-1.2/1.3-contributor` — trains on your data and is region-limited.
- `glm-5.2` — deprecated 2026-11-19; absent from the CLI.
- `iceman-contributor-free` — free but trains on data; not for private code.
- `beam-free` — free but limited regions and 30-day retention; fine for non-sensitive work.

---

## 5. Bottom Line

- **Go is a prepaid allowance, not a per-request plan.** The best way to think about it: each model’s monthly cap is how many dollars of that model’s tokens are included; the shared pool is consumed as a percentage of that cap.
- **GLM-5.3 is the anchor** because it gives the largest included value (20×), flagship coding quality, ZDR, no region gate, and no peak multiplier.
- **DeepSeek V4.1 Flash is the volume second** because it gives 10×, 43,300 req/5h, 384K output, vision, and ZDR — provided you avoid its 2× weekday peak windows and enable Global region.
- **DeepSeek V4 Pro is a trap on Go**: flagship name, but only 1.5× and 1,040 req/5h. Use V4.1 Flash instead, or V4 Pro via pay-as-you-go.
- **Hy4 flash is the raw-token king** (10×, 60,700 req/5h, 1.43B input tokens) but is an “everyday” tier with a 66K output cap; keep it as the third/overflow model.
- **Free models are a genuine zero-cost fallback**, led by `deepseek-v4.1-flash-free` and `hy4-flash-free`; the exact daily request cap is unpublished, and stealth/contributor models may train on or retain your data.

---

## 6. Sources & Caveats

- Model caps, token prices, peak multipliers, and privacy flags: public `GET https://opencode.ai/inference/go/v1/models` (`go.monthly_usage`, `go.zdr`, `go.training`, `go.limited_regions`, `cost.multipliers`).
- Free and paid `opencode/*` metadata: public `GET https://opencode.ai/inference/v1/models`.
- Plan rules and metering: `https://opencode.ai/docs/console/go/` and its Markdown source.
- Console pricing and free-model list: `https://opencode.ai/docs/console/models/` and `https://opencode.ai/pricing`.
- Cross-check: `https://models.dev/api.json` (`opencode`, `opencode-go`).
- **Known discrepancy:** the public pricing page lists `kimi-k3.1-pro` at $15/$60 monthly, while the billing metadata API lists $60/$120/$65. The API is used in this report; verify in Console before depending on it.
- **Known stale entry:** `glm-5.2` appears on the marketing pricing page but is deprecated and absent from the CLI/API.
- Model “quality” statements are vendor descriptions, not independent benchmark results. The routing table is an economic/capability recommendation, not a benchmark claim.
- All prices are USD per 1M tokens unless stated. Free-tier daily request numbers are not publicly documented.
