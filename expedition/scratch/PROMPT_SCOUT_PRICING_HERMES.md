You are running on Hermes (`hermes`, Nous Portal). Your task is to scout and report the exact pricing structure, credit/subscription mechanics, model catalog, and cost-efficiency sweet spots of **Hermes / Nous Portal** (and any configured providers).

SAFETY RULE: NEVER read, print, or include any API keys, auth tokens, `auth.json`, credentials, or raw user home directory paths. Only inspect non-secret local metadata (`~/.hermes/cache/endpoint_model_metadata.json`, `~/.hermes/models_dev_cache.json`, `hermes status`, non-secret CLI commands) and public Nous Portal / Hermes pricing documentation via web search/fetch if available.

Scout & report in concise structured Markdown saved to `$HOME/Projects/expedition/scratch/CLI_PRICING_SCOUT_HERMES.md` (and also print a 10-line summary to stdout):
1. **Configured Providers & Full Model Catalog** (especially `:free` models, `:batch` models, Nous/Hermes native models, DeepSeek, GLM, Qwen, Krea, Hy4, MoA, etc. — extract exact per-1M input/output token prices & context lengths from `endpoint_model_metadata.json` and/or live docs!).
2. **Pricing, Credits, Batch Discounts, & Rate Limits**: exact per-token pricing, `:free` vs paid vs `:batch` pricing multipliers, subscription vs pay-as-you-go credit structure on Nous Portal.
3. **Top Cost-Efficiency Sweet Spots**: rank the best free models, best ultra-cheap flash models, and best deep reasoning models on Hermes.
4. **Actionable Routing Recommendation Table**: what tasks Hermes is uniquely optimal for compared to other CLIs, and what to avoid.
