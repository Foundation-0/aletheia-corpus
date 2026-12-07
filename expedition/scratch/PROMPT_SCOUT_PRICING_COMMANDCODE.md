You are running on CommandCode (`commandcode`). Your task is to scout and report the exact pricing structure, plan/credit mechanics, model catalog, and cost-efficiency sweet spots of **CommandCode**.

SAFETY RULE: NEVER read, print, or include any API keys, auth tokens, credentials, or raw user home directory paths. Only inspect non-secret CLI outputs (`commandcode --list-models`, `commandcode providers`, non-secret model metadata) and public CommandCode pricing documentation via web search/fetch if available.

Scout & report in concise structured Markdown saved to `$HOME/Projects/expedition/scratch/CLI_PRICING_SCOUT_COMMANDCODE.md` (and also print a 10-line summary to stdout):
1. **Configured Providers & Model Catalog** (`commandcode --list-models`, `commandcode providers`): summarize all major model families (DeepSeek, GLM, ThinkingMachines `inkling-2-mini`, MiniMax, Xiaomi MiMo, Qwen, StepFun, etc.) and any free / subsidized / default models.
2. **Exact CommandCode Pricing & Quota Structure** (check official public CommandCode docs / pricing pages and CLI metadata): subscription tiers, token/credit burn rates, cached-input discounts, fast/ultrafast surcharge vs standard models, and rate limits.
3. **Top Cost-Efficiency Sweet Spots**: rank the best high-leverage models available on CommandCode (especially unique models not cheaply available elsewhere).
4. **Actionable Routing Recommendation Table**: what tasks CommandCode is uniquely optimal for, and what to avoid.
