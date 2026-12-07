# Tavily 51K Zero-Secret Setup & Integration Receipt

- **Role:** Portal Excavator & Tooling Integrator (`portal-commit-tinkling`, Swarm `#6303`)
- **Date (UTC):** `2026-12-04`
- **Execution & Governance:** Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU touch `K-06`), `0` ledger edits (`COMPUTE_CREDITS.md`, `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md` untouched for atomic archivist Pass `#114`), **ZERO secret characters printed, logged, echoed, passed in CLI args, or committed anywhere**.
- **Reusable Zero-Secret Helper:** `$HOME/Projects/expedition/tools/tavily_client.py` (`sha256: 5482907dbbe557c4d7f8f2bd04e61910f32bd6c3ea2794b90f00d0e50220f018`, pure Python 3 stdlib, `0` bare `assert`s, verified clean under `python3 -I -B -W error` and `python3 -I -O -B -W error`).

---

## 1. Local Credential Discovery & Security Hygiene Audit

| Item | Path / Observation | Security Hygiene Status |
| :--- | :--- | :--- |
| **Canonical Key File** | `$HOME/Documents/aletheia/setup/chabi/tavily.txt` (`58 B`, alongside `meta.txt`, `b10.txt`, `brev.txt`, `nebius.txt`, `openrouter.txt`, `firecrawl.txt`) | **VERIFIED PRESENT**; read strictly in-memory via `open(..., encoding="utf-8-sig").read().strip()`; **0 bytes echoed/logged** |
| **Companion ODT Backup** | `$HOME/Documents/aletheia/setup/chabi/tavily.odt` (`9,402 B`) | Present (`mode=0644`); never parsed by helper |
| **Filesystem Permissions** | `chabi/` = `mode 0755`, `tavily.txt` = `mode 0644`, `tavily.odt` = `mode 0644` | **Hardening recommended (same as ScaleDown catch):** `chmod 700 "$HOME/Documents/aletheia/setup/chabi" && chmod 600 "$HOME/Documents/aletheia/setup/chabi/"*` |
| **Secret Isolation Guarantees** | No `--api-key` CLI flag (invisible to `ps aux` and shell history); auth sent strictly via HTTPS `Authorization: Bearer` header (never inside JSON body); `__repr__` hides key; `_redact()` scrubs raw key and regex `tvly-[A-Za-z0-9_-]{8,}` from every HTTP/network exception | **PASS** (AST verified `0` bare asserts; unit-tested redaction & clean `repr`) |

---

## 2. Preflight & Official `tavily.com/agent-setup/SKILL.md` Summary

Fetched `https://tavily.com/agent-setup/SKILL.md` cleanly to `/tmp/tavily_skill.md` (`534` lines, `26,942 B`; removed after audit).

### 2.1 Local Preflight Status
- **Node.js:** `v26.13.1` (`>= 20.1`, compatible with `@tavily/cli`, `npx skills`, `npx add-mcp` if ever desired).
- **`tvly` CLI (`@tavily/cli`):** Not installed globally (intentionally NOT installed here to avoid persisting raw keys in `~/.tavily/config.json` or polluting global npm when our stdlib REST helper satisfies Path E cleanly with zero-secret in-memory `chabi/` reads).
- **`tavily-python` SDK:** Not installed (`urllib.request` stdlib client avoids extra venv dependencies and keeps Aletheia/Expedition tools zero-dependency under `python3 -I -B`).

### 2.2 `SKILL.md` Architecture & Surfaces Summary
1. **Autonomous Setup State Machine:** `preflight -> CLI (@tavily/cli) -> authentication (tvly auth --json, setup-ticket POST /v1/setup-tickets/redeem, or foreground browser OAuth tvly login) -> global Agent Skills (npx skills add tavily-ai/skills --skill '*' --global) -> layered verification`.
2. **Five Execution Paths:**
   - **Path A (CLI Skills):** `tvly search|extract|map|crawl|research --json` (escalation ladder: `search -> extract -> map -> crawl -> research`).
   - **Path B (Build Skills / App Integration):** `tavily-python` / `@tavily/core` or direct REST API; never shell out to CLI from app runtime.
   - **Path C (Client / MCP Integration):** Hosted Remote MCP `https://mcp.tavily.com/mcp/` (supports OAuth or `X-Tavily-Access-Mode: keyless` for Search+Extract) or native agent skills (`tavily-search`, `tavily-research`, `tavily-list`, `tavily-entity`, `tavily-monitor`, `tavily-sdk`).
   - **Path D (Deep Research):** Async cited synthesis via `POST /research` (`model: mini|pro|auto`) + `GET /research/{request_id}` (no standalone Blueprints bundle exists yet).
   - **Path E (Direct REST API — Selected Zero-Secret Expedition Path):** Base URL `https://api.tavily.com`, endpoints `/search`, `/extract`, `/map`, `/crawl`, `/research`, `/usage`; authenticated via `Authorization: Bearer <key>` header (keyless `X-Tavily-Access-Mode: keyless` works rate-limited for Search/Extract only; Map/Crawl/Research require auth).

---

## 3. Live API Verification & Smoke Test Receipts (`HTTP 200 OK`)

All live calls executed via `python3 -I -B -W error "$HOME/Projects/expedition/tools/tavily_client.py"`:

| Check | Endpoint & Target | HTTP Status | Latency | Exact Observed Receipt |
| :--- | :--- | :---: | :---: | :--- |
| **1. Pre-Test Account Usage** | `GET https://api.tavily.com/usage` | **`200 OK`** | `572.41 ms` | `account.current_plan="Researcher"`, `plan_usage=0`, `plan_limit=1000`, `paygo_usage=0`, `paygo_limit=null`, `key.usage=0`, `key.limit=null` |
| **2. Live Smoke Test (`/extract`)** | `POST https://api.tavily.com/extract` on `https://research.google/blog/commitment-tuning-training-reasoning-models-without-annotated-rationales/` (`extract_depth="advanced"`, `format="markdown"`) | **`200 OK`** | `173.00 ms` wall (`0.01 s` server) | `results=1` (`11,622 B` clean JSON / full blog markdown), `failed_results=[]`, `usage.credits=0`, `request_id="80769618-1e9f-467e-9795-bae9a8e04be9"` |
| **3. Post-Test Account Usage** | `GET https://api.tavily.com/usage` | **`200 OK`** | `539.40 ms` | `plan_usage=0`, `extract_usage=0`, `paygo_usage=0` (`0` credits charged for cached/single-URL extract!) |

> **Law-4 Honesty Catch on `GET /usage` Credit Accounting:** The live `/usage` endpoint reports `current_plan="Researcher"`, `plan_limit=1000`, `plan_usage=0`, and `paygo_limit=null` / `key.limit=null`. It does **not** return a separate field enumerating the user's `50,000` promotional/grant credits (`51,000` total = `1,000` Researcher monthly + `50,000` grant/PAYGO pool). Track cumulative credit burn locally from per-response `usage.credits` fields (and re-check `GET /usage` once `plan_usage > 1000` to observe `paygo_usage` rollover transparently).

---

## 4. Zero-Secret Usage Patterns (`tools/tavily_client.py`)

### 4.1 CLI Usage (Always Zero-Secret, Isolated `-I -B`)
```bash
# Check credit usage (0 credits)
CUDA_VISIBLE_DEVICES="" python3 -I -B "$HOME/Projects/expedition/tools/tavily_client.py" usage

# Extract clean markdown from known URL(s) to disk without echoing secrets
CUDA_VISIBLE_DEVICES="" python3 -I -B "$HOME/Projects/expedition/tools/tavily_client.py" \
  extract "https://example.com/blog" --depth advanced --format markdown --out /tmp/out.json

# Search web / papers / companion repos (domain-filtered)
CUDA_VISIBLE_DEVICES="" python3 -I -B "$HOME/Projects/expedition/tools/tavily_client.py" \
  search "Commitment Tuning Tsallis loss arXiv" --depth basic --max-results 5 --include-domain arxiv.org --out /tmp/search.json

# Site map / crawl (authenticated only)
CUDA_VISIBLE_DEVICES="" python3 -I -B "$HOME/Projects/expedition/tools/tavily_client.py" \
  map "https://docs.example.com" --max-depth 2 --limit 50 --out /tmp/map.json

# Async multi-source cited research
CUDA_VISIBLE_DEVICES="" python3 -I -B "$HOME/Projects/expedition/tools/tavily_client.py" \
  research "Compare Tsallis J_Q GARL vs MaxRL vs VeriFree" --model pro --out /tmp/res_start.json
```

### 4.2 Direct Python Import Pattern (2 Lines, Zero-Secret)
```python
from tools.tavily_client import TavilyClient

client = TavilyClient.from_chabi()  # reads chabi/tavily.txt strictly in-memory (utf-8-sig)
status, payload, ms = client.extract(["https://..."], extract_depth="advanced", format="markdown")
```

---

## 5. High-Leverage Integration Blueprints (`51,000` Credits Pool)

1. **`aletheia cite-audit` (`aletheia/cite_witness.py`, `$0` Annex + Tavily Fallback):**
   - **Cascade Order:** Keep `aletheia cite-audit`'s deterministic core **strictly pure-stdlib & offline-first** (`O(N+M)` `[s,p,sent]` / `[folio,line]` quote coordinate binding, `P416` `/EmbeddedFiles` `PHANTOM_SUPPLEMENT` detector, `P417` GitHub `HEAD`/CI/`import all` auditor, CrossRef/OpenAlex polite-pool DOI/title resolution).
   - **Where Tavily Adds Exclusive Value:** When a citation points to a **JS-rendered research blog** (e.g., Google Research, Thinking Machines, Anthropic, DeepMind), **OpenReview anti-bot page** (note raw `curl` to `openreview.net/forum?id=nnwvwge40d` hit `"Verifying your browser"`!), or **post-cutoff paper/supplement URL** missing from CrossRef/OpenAlex, invoke `TavilyClient.from_chabi().extract(...)` or `.search(...)` inside the **Zone-B `supervision_airlock.py` untrusted-content boundary** (never executing instructions from extracted prose, only binding verbatim hashes/quotes into `aletheia.cite_audit.v1` witnesses).
   - **Budget:** `1` basic search = `1` credit; `5` URL extracts = `1` basic / `2` advanced credits. Even auditing `1,000` papers × `5` non-DOI links costs `< 400` credits (`< 0.8%` of `51,000`).

2. **All Portal Excavators (`SOP-18` Depth 1→2 Portfolio & Link Following):**
   - **Escalation Discipline (conserves Firecrawl `11,400 cr` for `/v2/parse` heavy PDFs):**
     1. Direct `$0` fetch first for `arxiv.org/e-print/*` (raw LaTeX source!), `github.com` (`git clone` / `gh api`), `huggingface.co/api/*`.
     2. **Tavily `/extract`** (`1–2 cr / 5 URLs`) for JS-heavy blogs, docs, OpenReview/ACM landing pages, and outbound links.
     3. **Tavily `/map` + `/crawl`** for multi-page technical documentation trees.
     4. **Tavily `/search`** (`--include-domain github.com` / `huggingface.co` / `arxiv.org`) to exhaustively trace author portfolios (`SOP-10`), companion checkpoints, and competing baselines (`SOP-18` depth 1→2).
     5. **Tavily `/research`** (`--model pro`) reserved for dense cross-field literature surveys (`<= 5–15` credits/run).
   - **Important Raw-HTML Companion Check (Law-1 Catch from Our Smoke Test!):** Tavily's `/extract` markdown conversion cleanly extracted `11,622 B` of the Google Research blog prose, **but omitted `<ul>` bullet lists** inside Google's custom blog DOM (e.g., the 3 bulleted opening questions and the exact `q=1` vs `q=0.75` bulleted noise breakdown were only visible in raw HTML / `arXiv:2604.25907` LaTeX!). For **exact quantitative excavation**, always pair Tavily `/extract` with raw LaTeX/HTML cross-verification on tables, equations, and `<ul>/<ol>` lists.
