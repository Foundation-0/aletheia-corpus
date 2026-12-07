# Brief: `probe-halo-apis` (Zero-Cost, Zero-Leak Read-Only Probe of Firecrawl, OpenRouter & Nebius Capabilities + Strategic ROI Plan)

## Mission
Safely probe (strictly read-only metadata endpoints, `$0` token spend, ZERO secret printing!) the three API keys located in `$HOME/Documents/aletheia/setup/chabi/` (`firecrawl.txt`, `openrouter.txt`, `nebius.txt`), read `https://docs.firecrawl.dev/llms.txt`, identify **exactly what Nebius product/endpoints/models the user's `$150` credit unlocks**, verify OpenRouter & Firecrawl live quotas, and write a clean, 100% secret-free capabilities & ROI deployment plan to `$HOME/Projects/expedition/scratch/HALO_CREDITS_CAPABILITIES.md`.

## ABSOLUTE SECRET-HYGIENE RULES (ZERO TOLERANCE)
1. **NEVER print, echo, log, write to disk, or include in chat/board/JSON ANY character, prefix, suffix, length-revealing hash, or substring of any API key or token!**
2. Read `$HOME/Documents/aletheia/setup/chabi/{firecrawl,openrouter,nebius}.txt` strictly inside an in-memory Python script (`Path(...).read_text().strip()`), pass them ONLY in `Authorization` headers to official provider metadata endpoints, and output ONLY sanitized boolean/HTTP-status/model-list/quota numbers!
3. **DO NOT modify or chmod any file in `$HOME/Documents/aletheia/setup/chabi/`** — strictly read-only!
4. **NO CLAUDE (`H4`)** and **CPU-ONLY (`K-06`)** (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).

## Exact Read-Only Checks to Run (`$0` Spend!)
1. **OpenRouter (`openrouter.txt`):**
   - `GET https://openrouter.ai/api/v1/auth/key` -> report HTTP status, remaining/total credit limit, usage, rate limit, and key label (if non-secret).
   - Identify top high-ROI non-Claude models on OpenRouter for **synthetic Pure-`Init` Lean 4.36.0 proof-trajectory data sourcing & hard-problem distillation** (e.g. `deepseek`, `qwen`, `glm`, `gemini`, `mistral` — verified by our live Lean 4.36.0 kernel oracle so zero hallucination enters training data!), qualifying for the **OpenRouter Partner Track**.
2. **Firecrawl (`firecrawl.txt` + `https://docs.firecrawl.dev/llms.txt`):**
   - Fetch `https://docs.firecrawl.dev/llms.txt` to confirm exact v2 API endpoints (`/scrape`, `/crawl`, `/map`, `/extract`, credit-usage endpoint, and MCP OAuth `https://mcp.firecrawl.dev/v2/mcp-oauth`).
   - Query Firecrawl's read-only credit-usage / account status endpoint (`$0` credits spent!) to verify active credit balance (`~10k` credits).
   - Design concrete **Alexandria (`Foundation-0/bayt-al-hikma`)** + **`wc-spec` fresh post-cutoff formal-math / Lean docs** structured extraction pipelines (strictly avoiding generic web search, using Firecrawl only where structured JS/PDF/full-site crawling & schema `/extract` shines — AND qualifying for the **Firecrawl Partner Track**!).
3. **Nebius (`nebius.txt` — User Unfamiliar With Nebius!):**
   - Inspect structure strictly in memory (multi-line vs single token; check standard Nebius read-only metadata endpoints: `https://api.studio.nebius.com/v1/models`, `https://api.tokenfactory.nebius.com/v1/models`, or Nebius Token Factory / AI Studio base URL documented in `PORTAL_374_WHITECIRCLE_HALO.md` / public Nebius docs!).
   - Verify live HTTP 200 model list (`$0` spend!), distinguish clearly between **Nebius Token Factory / AI Studio (serverless/dedicated LLM inference & fine-tuning API)** vs **Nebius AI Cloud (H100/H200/B200 GPU VMs)**, list the best available models/pricing on our `$150` grant, and propose the highest-ROI use for **`wc-spec`** (e.g., high-volume synthetic Lean proof / negative-sample generation or LoRA/distillation on Nebius Token Factory — qualifying for the **Nebius Partner Track**!) and/or **`wc-opti`**.

## Outputs & Verification (`SOP-17`)
1. Write clean report to `$HOME/Projects/expedition/scratch/HALO_CREDITS_CAPABILITIES.md` (strictly ZERO secrets, ZERO home paths!).
2. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/HALO_CREDITS_CAPABILITIES.md" --safety-scan --include-host-hygiene` (must be `0` findings / `0` secrets!).
3. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + verified status/balances of all 3 + clear Nebius product explanation + top ROI play for each + report path + SHA-256) and `swarm_wait` in the same turn.
