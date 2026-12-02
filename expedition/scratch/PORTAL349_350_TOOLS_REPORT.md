# Wave-39 Tool & Compute Integration Report — Portals 349 (ScaleDown), 350 (Quadrillion/Qualia), and Google Colab A100/L4 Runner Plan

- **Date (UTC):** `2026-12-01`
- **Scope:** Public HTTP documentation excavation (zero CAPTCHA bypass, zero auth bypass), zero-leak credential metadata inspection & single in-memory API smoke test, safe local `.deb` artifact audit on Omarchy 4.5.0 (`ID_LIKE=arch`), read-only local Colab tooling audit, `SOP-19` Turn-0 domain-stripped interposition, and Colab A100/L4 runner architecture for `EXP-Q121`.
- **Hygiene & Scope Guarantees:** `0` API keys/substrings/prefixes printed or logged; `0` raw Unix home paths (`$HOME/...` only); `0` `sudo` commands; `0` weight downloads; `0` touches to `track-s254*`, `track-s255*`, `track-s256*`, or `EXPERIMENTATION_QUEUE.md`.
- **Law-4 Default:** `N0` (external commercial/public tooling evaluation + engineering integration design; empirical smoke test tagged `exact`, vendor docs tagged `anchor`).
- **Interposition Receipt:** `$HOME/Projects/expedition/scratch/PORTAL349_350_INTERPOSE.json` (SHA-256 `546159e0d2856a5d851e788b69ace54bdb406228ee07b4ec0797c0e203648f0c`).

---

## 1. Portal 349 — ScaleDown (`https://scaledown.ai/` & `https://docs.scaledown.ai/`)

### 1.1 Public Documentation Summary (Verified HTTP 200, Zero Bot Gate)
Verified directly from `https://docs.scaledown.ai/llms.txt`, `introduction.md`, `quickstart.md`, `api-reference/compress-overview.md`, `api-reference/compress.md`, `api-reference/openapi.json`, `dietcode/*.md`, and `slm-agent/overview.md`:

- **Core Architecture:** Suite of five **Constrained Decoding Models (CDMs)** — **Compress**, **Summarize**, **Extract**, **Classify**, and **Toolcall** — positioned as lower-latency, lower-cost task-specific small models fronting or replacing frontier LLM calls.
- **API Base URL & Auth:**
  - Base URL: `https://api.scaledown.ai` (OpenAI-compatible routes under `https://api.scaledown.ai/v1`).
  - Authentication: `x-api-key: <key>` HTTP header (or `api_key` in OpenAI Python/TypeScript SDKs for `/v1/chat/completions`).
- **Documented Endpoints & Models (`openapi.json` v1.0.0 + API refs):**
  | Capability | Endpoint | Model IDs | Payload / Notes |
  |---|---|---|---|
  | **Compress** | `POST /compress/raw/` | `gpt-4o` (tokenizer default) | `{"context": str, "prompt": str, "scaledown": {"rate": "auto" \| float(0..1)}}`; returns `results.compressed_prompt`, `original_prompt`, token counts, `compression_ratio`, `latency_ms`. |
  | **Extract** | `POST /v1/chat/completions` | `extract` | OpenAI-compatible JSON schema (`response_format.type="json_schema"`); returns entities with `type`, `confidence`, `start`/`end` offsets, `context`. |
  | **Summarize** | `POST /v1/chat/completions` | `summarize`, `summarize-1` | OpenAI-compatible abstractive summarization. |
  | **Classify / Decisions** | `POST /classify`, `POST /v1/scaledown` | `classify-1` | Typed choice / yes-no / scale questions with calibrated probabilities. |
  | **Toolcall** | `POST /v1/chat/completions` | `toolcall` | Grammar-constrained OpenAI `tool_calls` output (no prose, no hallucinated tool names). |
- **Compression Modes & Documented Limits:**
  - `scaledown.rate`: `"auto"` (recommended; content-adaptive) or float in `(0, 1)` specifying approximate fraction of tokens to **remove** (e.g., `0.5` removes ~50% / keeps ~50%; `0.8` keeps ~20%). Because compression operates on whole passages, targets are approximate rather than exact token budgets.
  - Docs note fixed rates below `0.3` can degrade dense technical text quality, and typical savings on bulky RAG/doc contexts are 50–70%.
  - Standard error codes documented: `400`, `401`, `429` (rate limit — back off and retry), `500`. Explicit per-minute rate ceilings and max input token hard caps are not published in `openapi.json` (self-serve dashboard states free tier for December 2026).
- **SDKs, CLI & Agent Tooling:**
  - OpenAI Python/TypeScript SDKs work unmodified against `https://api.scaledown.ai/v1`; direct HTTP (`urllib`/`requests`/`fetch`) for `/compress/raw/`.
  - **DietCode (`npm install -g dietcode`, `scaledown-team/DietCode`):** Hooks (`UserPromptSubmit`, `PostToolUse`, `PreCompact`) + optional local HTTP proxy (`dietcode proxy --port 8788`, `ANTHROPIC_BASE_URL=http://127.0.0.1:8788`) for Claude Code (full hooks + proxy + status line), Codex CLI (hooks only), and Cursor (`sd_retrieve` MCP tool only). Proxy preserves `[system + tools]` verbatim for prompt-cache warmth while progressively folding older turns into a running summary backed by reversible local `sd_retrieve("<id>")`.
  - **ScaleDown Agent (`scaledown-team/SLM_Agent`):** Local MCP server scanning codebases for OpenAI/Anthropic/LangChain/LlamaIndex/Cohere/Google/Vercel SDK calls without uploading source code, proposing migrations to `sd_compress`/`sd_classify`/`sd_extract`/`sd_summarize`.

### 1.2 Local Credential Audit (`$HOME/Documents/aletheia/setup/chabi/`) & Live Smoke Test
- **Metadata Only (zero content/key/prefix inspected in logs):**
  - Directory: `$HOME/Documents/aletheia/setup/chabi/` (`drwxr-xr-x`, mode `0755`).
  - File: `$HOME/Documents/aletheia/setup/chabi/scaledown` — **`8,923` bytes**, mode **`0644` (`-rw-r--r--`, group/world-readable)**, detected via `file` as **OpenDocument Text (`.odt`)** (ZIP archive with 9 XML members; 1 non-empty paragraph in `content.xml`).
- **Required Permission Hardening (User Action):**
  ```bash
  chmod 700 "$HOME/Documents/aletheia/setup/chabi"
  chmod 600 "$HOME/Documents/aletheia/setup/chabi/scaledown"
  ```
  *Optional operational tip:* Storing API keys inside `.odt` requires `zipfile` + XML parsing at load time; if integrating into local scripts, consider moving the key to a mode-`0600` plain secret file (never committed to git, never inside `expedition/`).
- **Live In-Memory Smoke Test (`POST https://api.scaledown.ai/compress/raw/`, `rate="auto"`):**
  - Key loaded purely into an ephemeral Python local variable via stdlib `zipfile` + `xml.etree.ElementTree`, transmitted solely via `urllib.request`, never echoed, logged, or written to disk.
  - **Result (`exact` live probe):**
    - HTTP Status: **`200 OK`** (`successful=true`, `results.success=true`)
    - End-to-End Wall Latency: **`365.8 ms`** (server-reported `latency_ms`: **`101 ms`**)
    - Input -> Output Tokens: **`110 -> 79` tokens** (`model_used: "gpt-4o"`)
    - Reported `compression_ratio`: **`0.7182`** (**28.2% token reduction** on a compact 489-character technical paragraph)
  - **Law-3 Calibration Catch (Important!):** On our short dense test input (`input_context_chars = 489`), `compressed_prompt_chars` remained `489` while `original_prompt_tokens` was `110` and `compressed_prompt_tokens` was `79`. Because `original_prompt_tokens` counts `context + prompt` while `compressed_prompt` returns only the compressed `context` (~79 tokens), short dense passages exhibit a **denominator accounting artifact** that makes `compression_ratio` look smaller than actual context shrinkage. Any Aletheia benchmark of ScaleDown MUST evaluate on long prose (`>=1,000` tokens) and measure `compressed_context_tokens / original_context_tokens` directly using an independent tokenizer!

### 1.3 Law-3 / Law-5 Fit Analysis & `SOP-19` Interposition for Aletheia
- **`SOP-19` Turn-0 Interposition (`PORTAL349_350_INTERPOSE.json`):** `2/7` pillars hit (`verification_swarm`: `eval_governance_efficiency`; `architecture_silicon`: `hardware_memory_sparsity`), `5` candidate RAG hits (`P084` `2DSD`, `P309` `NVIDIA/auto-ontology`, `P011` Möbius Cross-Ratio, `Moissanite-Labs/scry`, `P048` `K2-Horizon`).
  - **Law-5 Obstructions / Rejections:** `P084` (2D speculative decoding), `P011` (exact projective cross-ratios), `P048`, and `SOP-16` heritage corpus (`bayt-al-hikma`/`S89-S90`/`incentre-lattices`) have **zero exact-operator isomorphism** with hosted CDM text pruning — rejected to prevent lexical smuggling.
  - **Verified Workflow Fit (Strict Boundary):**
    - **APPROVE (High-Value Bounded Use):** Compressing verbose non-authoritative prose before scout triage or long-horizon synthesis — e.g., scraped web articles, literature whitepaper background sections, raw multi-turn research transcripts, or bulky telemetry narratives (`>=1,000` tokens) — **always archiving the untouched SHA-256 raw source on disk** (mirroring `sd_retrieve` reversibility).
    - **FORBID (Hard Law-3 / Law-5 / Rule-11 Wall):**
      1. **NEVER** lossy-compress source code under blinded audit (`SOP-11`), Lean/Coq formal proofs, exact-`Q` verifiers, cryptographic receipts (`SHA256SUMS`, `STAGE1_VERDICT.json`), `PREREG` contracts, or `AUDIT_LOG.md` entries.
      2. **NEVER** wrap external audit CLIs (`vibe`, `qwen`, `muse`, `grok`) or RL/inference prompts through a lossy compression proxy — silent context rewriting invalidates blinded verification reproducibility and contaminates benchmark prompts.
      3. **Hard No-Claude-on-RL-or-Inference Compliance:** Do **NOT** enable `dietcode claude` proxy/hooks for any RL, quantization, architecture, or inference-stack workflow.

---

## 2. Portal 350 — Quadrillion / Qualia (`https://quadrillion.ai/` & `https://docs.quadrillion.ai/`)

### 2.1 Public Documentation Summary (Verified HTTP 200, Zero Bot Gate)
Verified directly from `https://docs.quadrillion.ai/llms.txt`, `index.md`, `getting-started.md`, `hillclimb.md`, `knowledge.md`, `q-vars.md`, `hooks.md`, `independent-mode.md`, `mcp-integrations.md`, and `settings/api-keys.md`:

- **Core Architecture:** **Qualia** (by Quadrillion Labs, Inc.) is an autonomous multi-agent research workspace combining Jupyter-compatible notebooks (Python, R, Julia), parallel hypothesis agents ("ideas" & "tasks"), a persistent evidence/claim **Knowledge Graph**, live dashboards/writeups, deterministic shell hooks, and MCP connectors.
- **Standout Verification Primitives:**
  1. **Runtime-Captured Claims (`qualia` package / task variables):** Agents are structurally barred from manually typing numerical evidence values into Knowledge; Qualia extracts required task variables directly from the live running kernel/script and binds each claim ID (`C-...`) to the exact producing cell or script line.
  2. **Hillclimb Plugin (`hillclimb.md`):** Local plugin bundle (Node 22+, Claude Code `--plugin-dir` or Codex MCP helper `qualia.mjs mcp`) that delegates bounded optimization trials to Qualia Cloud (up to 200 files, 8 MiB/file, 32 MiB total). Before starting, it **freezes the evaluator**, validates baseline metrics against reference values (halting on mismatch), enforces **two exit checks** (method reproduction check + exact shipped artifact check), and downloads candidates into an isolated staging directory without overwriting local working files.
  3. **Deterministic Shell Hooks (`.quadrillion/hooks.json`):** Pre-tool, post-tool, and pre-finish shell commands (e.g., destructive command blocking, append-only `.quadrillion/hook-log.jsonl`, Python syntax verification) enforced regardless of agent prompt compliance.
  4. **Independent Mode & MCP:** Unattended execution mode (still pausing for secret additions, sign-ins, compute budget approvals, model publishing, and destructive home/root deletes); browser-OAuth MCP catalog includes Hugging Face, GitHub, Google Drive, BigQuery, Linear, Notion, Slack, Databricks, Snowflake, Postgres, plus local command MCP servers on desktop.
- **Deployment & Authentication Flow:**
  - **Qualia Cloud (Zero Install):** Browser workspace at `https://app.quadrillion.ai` (managed Python + cloud compute).
  - **Desktop / Headless:** macOS Apple Silicon `.dmg`, Windows x64 `.exe`, Linux x64 `.deb` / `.AppImage` / headless server tarball (`qualia-[VERSION]-linux-x64.tar.gz`) via `https://quadrillion.ai/download`.
  - **Auth & Sessions:** Browser OAuth ("Continue with ..." or SSO), enterprise activation key, or `quad-code` terminal sign-in (browser OAuth or pasteable token). Active sessions are auditable/revocable at `https://app.quadrillion.ai/settings/security`.
  - **BYOK / Provider Routing (`settings/api-keys.md`):** Model calls default to Qualia's servers; users can override per provider (OpenAI, Anthropic, Google Gemini, Azure, or custom OpenAI/Anthropic/Gemini-compatible endpoints) via **Settings > Models > Provider access**.
  - **Hard No-Claude-on-RL-or-Inference Guardrail:** If Qualia is ever used for RL, quantization, or inference experiments, explicitly configure **Settings > Models > Provider access** to use **non-Claude models only** (e.g., Gemini or non-Claude custom endpoints) and never route RL/inference workloads to Anthropic/Claude models.

### 2.2 Local Artifact Audit (`$HOME/Documents/aletheia/setup/qualia/`)
- **File Inventory (Read-Only Inspection via `ar` + `control.tar.xz` `control`/`postinst`/`md5sums`):**
  - Path: `$HOME/Documents/aletheia/setup/qualia/qualia-1.0.0-linux-x64.deb`
  - Size: **`781,018,472` bytes** (~`744.8 MiB` compressed; `Installed-Size: 1,297,879 KiB` ≈ **`1.24 GiB` unpacked**)
  - Type: Debian binary package (format 2.0), `control.tar.xz` + `data.tar.xz` (`499` packaged files)
  - SHA-256: `d42c934e5b77d25dea70dd01d3f0e836970c8a6406870519edbc2ef48468fd12`
  - Package Metadata: `Package: qualia`, `Version: 1.0.0`, `Architecture: amd64`, `Vendor: Quadrillion Labs, Inc. <support@quadrillion.io>`, `Homepage: https://quadrillion.ai`.
  - **Contents Anatomy (via `md5sums`, zero disk extraction):**
    - Electron desktop runtime (`/opt/Qualia/qualia`, `chrome-sandbox`, Chromium libs, `resources/app.asar`, `@vscode/ripgrep` `rg`, `koffi`, `ssh2`).
    - Compiled local backend (`/opt/Qualia/resources/backend-compiled/quadrillion-server` + Alembic SQLite/Postgres schema migrations covering task variables, table row provenance, blob SHA-256s, workspace archives, and Modal environment lifecycles).
    - Bundled helper binaries: `uv`, `uvx`, `pandoc`, `typst`; desktop/MIME entries (`qualia.desktop`, `qualia-workspace-archive.xml`, Ubuntu AppArmor profile).
- **Host Compatibility Assessment (Omarchy 4.5.0 / `ID_LIKE=arch`):**
  - **Why NOT auto-staged into `$HOME/.local/`:** This artifact is a `745 MiB` (`1.24 GiB` unpacked) Debian desktop Electron package with a `postinst` targeting `/opt/Qualia` + `/usr/bin/qualia` and interactive browser OAuth sign-in — NOT a lightweight standalone user-space binary/installer. Per policy, it was **left untouched** in `$HOME/Documents/aletheia/setup/qualia/`.
  - **Verified Host Readiness (Read-Only):** All 8 Debian `Depends` shared libraries (`libgtk-3.so.0`, `libnotify.so.4`, `libnss3.so`, `libXss.so.1`, `libXtst.so.6`, `libatspi.so.0`, `libuuid.so.1`, `libsecret-1.so.0`) are **PRESENT** via `ldconfig -p`, unprivileged user namespaces (`unshare --user true`) are **OK** (no SUID `chrome-sandbox` needed!), and `ar`, `tar`, `bsdtar`, `xdg-open`, `update-desktop-database` are all installed.

### 2.3 Exact Safe Setup & User Login Options (Choose One — Zero `sudo` Required)
1. **Option A — Zero-Install Browser Workspace (Fastest / Cleanest on Arch/Omarchy):**
   - Open `https://app.quadrillion.ai` in your browser, sign in via OAuth/SSO, and create a workspace (cloud Python kernel + cloud compute included).
2. **Option B — Native Linux AppImage or Headless Tarball (Recommended Local Option on Arch/Omarchy):**
   - Download the official Linux `.AppImage` (desktop) or `qualia-1.0.0-linux-x64.tar.gz` (headless server) from `https://quadrillion.ai/download`, `chmod +x`, and launch from `$HOME/.local/bin/`.
3. **Option C — Zero-`sudo` User-Space Extraction of the Existing `.deb` (Works on Omarchy 4.5.0 because all 8 libs + `user_ns` are verified present):**
   ```bash
   mkdir -p "$HOME/.local/opt/qualia-root" "$HOME/.local/bin" "$HOME/.local/share/applications"
   ar p "$HOME/Documents/aletheia/setup/qualia/qualia-1.0.0-linux-x64.deb" data.tar.xz \
     | tar -xJf - -C "$HOME/.local/opt/qualia-root"
   chmod 0755 "$HOME/.local/opt/qualia-root/opt/Qualia/chrome-sandbox"
   ln -sf "$HOME/.local/opt/qualia-root/opt/Qualia/qualia" "$HOME/.local/bin/qualia"
   # Optional launcher entry (rewrites /opt/Qualia path to $HOME/.local/opt/qualia-root/opt/Qualia):
   sed "s|/opt/Qualia|$HOME/.local/opt/qualia-root/opt/Qualia|g" \
     "$HOME/.local/opt/qualia-root/usr/share/applications/qualia.desktop" \
     > "$HOME/.local/share/applications/qualia.desktop"
   update-desktop-database "$HOME/.local/share/applications" 2>/dev/null || true
   ```
   - **First-Launch Login:** Run `qualia` -> click **Continue with ...** / **SSO** -> complete browser OAuth sign-in -> during onboarding either choose **Skip for now** and point **Settings > General > Python environment** at `$HOME/.venvs/aletheia-gpu/bin/python3` (or install Qualia's isolated managed Jupyter kernel). Review/revoke sessions anytime at `https://app.quadrillion.ai/settings/security`.

### 2.4 `SOP-19` Interposition & Transfer to Aletheia
- **`SOP-19` Result:** `1/7` pillars hit (`verification_swarm`: `autonomous_agent_eval_cost_contamination`, `multi_agent_collective_ladder`); all `8` RAG repo hits cleanly filtered as `REJECTED_LEXICAL_SMUGGLE`. `SOP-16` heritage bridge: `N0` (none).
- **High-Value Architectural Transfers (Clean-Room Patterns for `aletheia`):**
  - **Runtime-Captured Verdict Variables:** Mirrors/tightens our Law-3 anti-tautology checks — requiring metrics inside `STAGE1_VERDICT.json` to be emitted directly by an isolated verification harness rather than hand-transcribed by agents.
  - **Two-Stage Exit Gate (Repro Check + Separate Ship Check):** Reinforces separating mathematical/benchmark reproduction from final packaged artifact verification (`aletheia-hf-publish` / `SOP-13`).

---

## 3. Google Colab Subscription Compute Integration (`EXP-Q121` A100 / L4 Runner Plan)

### 3.1 Read-Only Local Tooling Audit
| Tool / Package | Scope Checked | Status |
|---|---|---|
| `jupyter`, `nbformat`, `gcloud`, `rclone`, `colab-cli` | System `PATH` (`which`) | **MISSING** |
| `nbformat`, `nbclient`, `jupyter`, `google.colab`, `accelerate`, `datasets` | `$HOME/.venvs/aletheia-gpu/bin/python3` | **MISSING** |
| `gh` (`v2.105.0`), `hf` (`$HOME/.local/bin/hf`) | System `PATH` | **PRESENT** |
| `torch` (`2.15.0+cu132`), `transformers` (`5.24.0`), `huggingface_hub`, `safetensors` | `$HOME/.venvs/aletheia-gpu/bin/python3` | **PRESENT** |
| Python stdlib `json` | System & venv Python | **PRESENT** (generates valid `nbformat v4.5` `.ipynb` with zero pip deps!) |

### 3.2 Exact Bottleneck Solved by Colab A100 / L4 (`EXP-Q121` / `Track S253`)
From verified `$HOME/Projects/expedition/track-s253-flagship-scaleup-qwen-gemma/STAGE_A1_VERDICT.json` and `scratch/WAVE34_PREREG_DRAFT.md`:
- Local RTX 3080 Laptop (`8 GiB` VRAM / `31 GiB` RAM) blocked **`EXP-Q121 Stage A1` (`Qwen/Qwen3.5-9B`)** with `verdict: DEFERRED_RAM_GUARD` (`MemAvailable` `9.65–10.53 GiB < 12.0 GiB` required while harness RSS holds `~11 GiB`), AND revealed that `A_ref4` (`4.25` eff. bpw + `3.8028 GiB` BF16 `embed_tokens`+`lm_head`) totals **`7.2227 GiB` > `7.2 GiB` local `KG-1` ceiling**.
- `google/gemma-4-12B-it` (`11.96B` params, `~23.9 GiB` BF16), `google/gemma-4-26B-A4B-it` (`25.81B` MoE, `~51.6 GiB` BF16), and exact BF16 teacher KL references are similarly RAM/VRAM-gated locally.
- Note on `Amazon-FMR/Ergo` (`1.1055T` params, `626 GB` MXFP4): even Colab A100 `80 GiB` cannot host full `Ergo`; instead, Colab runs the exact **micro-operator parity arm (`Ergo MXFP4 E8M0 block-32` vs `SiliQuant Block-H4 G=64`)** cleanly on the `EXP-Q121` models (`Qwen3.5-9B`, `gemma-4-12B-it`, `gemma-4-26B-A4B-it`) at exact byte parity!

### 3.3 Reproducible Colab A100 / L4 Runner Architecture (Zero Auth Hacks, Zero Secret Leaks)
1. **Pure-Stdlib Local Notebook Compiler (`nbformat v4.5`):**
   - Generate deterministic `.ipynb` files locally using Python stdlib `json` (no `jupyter`/`nbformat` install required). Embed pinned HF commit SHAs, exact script SHA-256 (`quant_stream_qwen35_9b.py` + `test_quant_stream_qwen35_9b.py`), and pinned `transformers==5.24.0` / `safetensors` / `nvidia-ml-py` versions.
2. **Notebook Execution Stages (6 Deterministic Cells):**
   - **Cell 0 — Hardware & Provenance Gate:** Captures `nvidia-smi`, GPU model (`L4 24 GiB` or `A100-SXM4-40GB/80GB`), `MemTotal`/`MemAvailable`, CUDA/PyTorch/Transformers versions, and writes `ENV_RECEIPT.json` tagged `compute_class: "CLOUD_COLAB_L4"` or `"CLOUD_COLAB_A100"` (strictly isolated from local RTX 3080 energy/latency tables!).
   - **Cell 1 — Code Verification:** Fetches or unpacks the exact pinned script bundle and asserts `sha256sum` matches the local pre-commit hash before running `python3 -I -B test_quant_stream_qwen35_9b.py` (`117/117` CPU checks) + `--torch-selftest` (`15/15` checks).
   - **Cell 2 — Pinned HF Snapshot:** Downloads pinned `revision=<exact_40hex_sha>` into `/content/hf_cache` (never inside the receipt bundle!). For gated/private assets if ever needed, reads `HF_TOKEN` solely via Colab's native encrypted Secrets UI (`google.colab.userdata.get("HF_TOKEN")`) — never hardcoded in cells.
   - **Cell 3 — Experiment Arms + Exact Teacher KL + Ergo MXFP4 Operator Arm:** Runs all preregistered arms (`A_ref4`, `A0` uniform 3.0 bpw Block-H4 G=64, `A1` S251 `(P,S)` 0-bpw folding, `A2` Fisher allocation, `A3`/`A4` nulls, plus optional byte-matched `A_mxfp4_b32` OCP E8M0 block-32 vs Block-H4 G=64 operator arm) against exact BF16 teacher logits (`Qwen3.5-9B` BF16 = `19.31 GB`, fully resident on A100 40/80 GiB!).
   - **Cell 4 — 100 Hz NVML Telemetry & Teardown Check:** Records `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` with explicit `CLOUD_SHARED_HOST_COLAB` energy disclaimer, then verifies post-teardown `torch.cuda.memory_allocated() == 0`.
   - **Cell 5 — Deterministic SHA-256 Receipt Bundle (`WEIGHTS=0`, `<5 MiB`):** Writes canonical JSON (`sort_keys=True`, `allow_nan=False`) for `STAGE_A1_COLAB_VERDICT.json`, `PAIRED_NLL_PER_SAMPLE.jsonl`, `ENV_RECEIPT.json`, `RUN_STDOUT_TAIL.txt`, generates `SHA256SUMS`, verifies `0` `.safetensors`/`.bin`/`.pt` files in the bundle, and packs `EXP_Q121_COLAB_RECEIPT_<utc>.tar.gz`.
3. **Launch & Export Workflow (Zero Extra Local CLIs Needed):**
   - **Launch:** Upload `.ipynb` directly at `https://colab.research.google.com/` (or push a clean public runner notebook via `gh` to a public repo and open `https://colab.research.google.com/github/<owner>/<repo>/blob/main/<nb>.ipynb`). Select **A100 (40/80 GiB)** or **L4 (24 GiB)** + **High-RAM**.
   - **Export back to local `$HOME/Projects/expedition/`:** Download `EXP_Q121_COLAB_RECEIPT_<utc>.tar.gz` via `google.colab.files.download(...)` (or copy from mounted Google Drive `/content/drive/MyDrive/aletheia-receipts/`), unpack into `$HOME/Projects/expedition/track-s253-flagship-scaleup-qwen-gemma/colab_receipts/<run_id>/`, and run local verification:
     ```bash
     sha256sum -c SHA256SUMS
     PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine \
       python3 -B -m aletheia audit-check <receipt_report.md> --safety-scan
     ```

### 3.4 Prioritized Immediate Colab A100 / L4 Experiment Queue
| Priority | Colab GPU Tier | Target Model (Pinned SHA) | Experiment Payload | Why Immediate |
|---|---|---|---|---|
| **1 (Run First)** | **A100 40/80 GiB** (or **L4 24 GiB** High-RAM) | `Qwen/Qwen3.5-9B` (`c202236235762e1c871ad0ccb60c8ee5ba337b9a`) | **`EXP-Q121 Stage A1`** (`A_ref4`, `A0`, `A1` `(P,S)`, `A2` Fisher, `A3`/`A4` nulls + **`Ergo MXFP4 E8M0/32` vs `BlockH4-G64`** micro-arm + exact BF16 teacher KL) | `quant_stream_qwen35_9b.py` is **already built & 117/117 + 15/15 selftest-verified**; locally blocked ONLY by `DEFERRED_RAM_GUARD` (`9.8 < 12.0 GiB`) and `A_ref4` (`7.22 > 7.2 GiB`). Completes in ~15–25 min on A100! |
| **2** | **A100 40/80 GiB** | `google/gemma-4-12B-it` (`43c9d014b231474fa7212dbb48a762566c2b255d`) | Dense control (`<=4.0 bpw` + `MXFP4/32` vs `BlockH4-G64` + `(P,S)` folding + exact BF16 teacher KL) | `~23.9 GiB` BF16 fits natively on A100 40 GiB alongside quantized arms, establishing clean dense cross-family transfer before MoE. |
| **3** | **A100 80 GiB** (or A100 40 GiB + 83.5 GiB High-RAM streaming) | `google/gemma-4-26B-A4B-it` (`4d7ae4984b7db7de8f8457170b3f1a419ee76d52`) | **`EXP-Q121 Stage B`** (`B0`..`B4` 2.0/3.0 bpw hot/cold MoE + flash-aware router distillation + `MXFP4/32` vs `BlockH4-G64` expert comparison) | Eliminates local 31 GiB RAM streaming bottleneck; enables fast teacher-KL router distillation (`B2`) and exact cold-MB/token measurement. |

---

## 4. Verification & Hygiene Checklist
- `SOP-19` Interposition JSON: `$HOME/Projects/expedition/scratch/PORTAL349_350_INTERPOSE.json` (`546159e0d2856a5d851e788b69ace54bdb406228ee07b4ec0797c0e203648f0c`).
- Local secret hygiene: `0` key values, `0` key substrings/prefixes, `0` raw Unix home-dir paths in report or logs; recommended `chmod 600` on `$HOME/Documents/aletheia/setup/chabi/scaledown`.
- `aletheia audit-check --safety-scan`: executed post-write on this report (PASS required before ledger seal).
- Untouched-scope check: `track-s254*`, `track-s255*`, `track-s256*`, `EXPERIMENTATION_QUEUE.md` untouched (`0` writes).
