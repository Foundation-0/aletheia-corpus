You are running on OpenCode (`opencode`). Your task is to scout and report the exact pricing structure, plan/quota mechanics, model catalog, and cost-efficiency sweet spots of **OpenCode** and specifically **OpenCode Go (`opencode-go/*`)** vs `opencode/*` free/paid tiers.

SAFETY RULE: NEVER read, print, or include any API keys, auth tokens, credentials, or raw user home directory paths. Only inspect public CLI metadata (`opencode models`, `opencode providers`, public docs/pricing pages via web fetch/search if available).

Scout & report in concise structured Markdown saved to `$HOME/Projects/expedition/scratch/CLI_PRICING_SCOUT_OPENCODE.md` (and also print a 10-line summary to stdout):
1. **Available Providers & Models** (`opencode models`): list all `opencode-go/*` and `opencode/*` (especially free models!) and other configured providers.
2. **Exact OpenCode Go Pricing & Quota Structure** (check official public OpenCode Go docs / pricing pages and local model metadata): monthly subscription vs pay-as-you-go, per-request / token / credit / rate-limit / 5h-window or monthly cap rules, AND specifically compare the **GLM family (`glm-5.3`, `glm-5.3-flash`)** and **DeepSeek family (`deepseek-v4-pro`, `deepseek-v4.1-flash`)** against every other model on `opencode-go` (e.g., `gpt-6-luna`, `qwen4-max`, `kimi-k3.1-pro`, `hy4`, `minimax`, etc.) to explain WHY GLM-first and DeepSeek-second is optimal on `opencode-go`!
3. **Free-Tier Models** on `opencode/*` (e.g. `deepseek-v4.1-flash-free` or others): limits, context windows, reliability.
4. **Actionable Routing Recommendation Table**: which tasks belong on `opencode-go/glm-*`, `opencode-go/deepseek-*`, `opencode/*-free`, and which models to avoid on `opencode-go`.
