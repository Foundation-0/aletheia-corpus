# Qualia Setup, Capability Probe & Pre-Reset Strategy Report

- **Date (UTC):** `2026-12-03`
- **Status:** **`NEEDS_USER_ACTION`** *(Local Qualia Desktop `v1.0.3` + `quadrillion-server` + Wayland wrapper + `qualia://` URI/MIME handlers + privacy opt-outs are installed, verified CPU-only at `$0`, and live Cloud proxy connectivity is confirmed `ok`. One interactive browser WorkOS sign-in is required by the user to bind their Quadrillion Pro session, toggle server-side `Model Improvement` OFF, and inspect live weekly quota remaining before the `2026-12-03 17:00 UTC` / noon ET reset.)*
- **Execution Discipline:** `CUDA_VISIBLE_DEVICES=""` (`0` local GPU usage), `$0` spend, zero modifications to `$HOME/Documents/aletheia/setup/`, zero secrets/tokens/emails/host home paths logged.

---

## 1. Local Package Inspection (`$HOME/Documents/aletheia/setup/qualia`)

- **Observed Artifact:** `$HOME/Documents/aletheia/setup/qualia/qualia-1.0.0-linux-x64.deb` (`781,018,472` bytes, SHA-256 `d42c934e5b77d25dea70dd01d3f0e836970c8a6406870519edbc2ef48468fd12`, Debian binary package format 2.0, byte-identical to `$HOME/Downloads/qualia-1.0.0-linux-x64.deb`; left **100% untouched**).
- **Product Identified:** **Qualia** by **Quadrillion Labs, Inc.** (`https://quadrillion.ai`, `support@quadrillion.io`) — an autonomous AI research & computational notebook platform combining an Electron desktop client, a local Nuitka-compiled Python backend (`quadrillion-server`), and hosted **Qualia Cloud** (`https://app.quadrillion.ai` / `https://app.quadrillion.cloud`).
- **OS Packaging Note:** Host runs **Omarchy (Arch Linux x86_64)** (`fuse3` only, no `fuse2`, no `dpkg`/`apt`), so `.deb` packages cannot be installed via `apt` and `.AppImage` lacks `fuse2`. Kernel user namespaces are enabled (`unshare --user true` verified), allowing clean unprivileged user-space Electron execution without SUID `chrome-sandbox`.

---

## 2. Clean User-Space Installation & Hardening (`v1.0.3`)

Installed official latest **`Qualia v1.0.3` (`2026-12-03`)** Linux x64 distribution (`https://quadrillion.ai/download/qualia-1.0.3-linux-x64.deb`, SHA-256 `81ae606f1178e433aeeaab04862db2d60ee2f49e2fea04d84272fb0bfed104c8`, verified via `ar`/`tar` + `ldd` with zero missing shared libraries) cleanly into user-space (`0` git repo modifications, `0` `/opt` writes):

| Component | Path | Purpose & Verification |
|---|---|---|
| **Runtime Tree** | `$HOME/.local/opt/qualia/` | Full `v1.0.3` Electron + `quadrillion-server` + bundled `uv`, `rg`, `typst`, `pandoc`; `ldd` passed `0` missing libraries on both `qualia` and `quadrillion-server`. |
| **CLI / Launcher Wrapper** | `$HOME/.local/bin/qualia` | On `$PATH`; sets `ELECTRON_OZONE_PLATFORM_HINT=${ELECTRON_OZONE_PLATFORM_HINT:-wayland}`, `QUALIA_ENABLE_SENTRY=${QUALIA_ENABLE_SENTRY:-false}`, and passes `--password-store=gnome-libsecret`. |
| **Desktop & MIME Handlers** | `$HOME/.local/share/applications/qualia.desktop` + `$HOME/.local/share/mime/packages/qualia-workspace-archive.xml` | Registered `xdg-mime` defaults: `x-scheme-handler/qualia -> qualia.desktop` and `application/x-qualia-workspace -> qualia.desktop` so browser OAuth callbacks return directly to the app. |
| **Local Diagnostics Hardening** | `$HOME/.config/Qualia/desktop-diagnostics.json` (`0600`) | Pre-configured `{"version": 1, "offered": true, "defaultOn": false, "choice": false}` so desktop crash/telemetry reporting starts **OFF** (overriding the Dec 1, 2026 default-on policy). |
| **Settings & Secret Store** | `$HOME/.config/io.quadrillion.qualia/settings.json` (`0600`) & `$HOME/.local/share/io.quadrillion.qualia/qualia.sqlite3` | Initialized cleanly; `--export-portable-settings` returned `{}`; all `QUADRILLION_API_KEY` / BYOK credentials are currently unset (`set: false`). |

---

## 3. `$0` Capability, Endpoint, Model & Quota Probe Results

### 3.1 Live Local `v1.0.3` Server & Cloud Connectivity Probes (`$0`, Read-Only)

| Target / Endpoint | Observed Result | Meaning |
|---|---|---|
| `quadrillion-server --version` | `1.0.3` (`0` exit) | Clean Nuitka backend binary boot on Omarchy. |
| Local `GET /api/server/info` | `200 OK`: `{"version":"1.0.3","update_supported":true,"unsupported_reason":null,"writable":true}` | User-space runtime & writable update path verified. |
| Local `GET /api/account/status` | `200 OK`: `{"status":"signed_out","reason":null}` | Confirms no cached Quadrillion session token yet. |
| Local `GET /api/diagnostics/connectivity` | `200 OK`: `{"mode":"managed","overall_ok":true,"broken_link":null,"links":[{"name":"internet","status":"ok"},{"name":"proxy","status":"ok"},{"name":"provider","status":"unknown"}]}` | Internet + Quadrillion Cloud proxy reachable (`ok`); upstream providers activate upon login. |
| Local `GET /api/server/cloud-compatibility` | `200 OK`: `{"update_required":false,"min_version":"0.0.0"}` | Version `1.0.3` passes compatibility check. |
| Local `GET /models` | `200 OK`: `{"model_groups":[],"upgrade_model_groups":[],"default":null,"ollama_loading":false}` | Hosted model catalog populates dynamically from Quadrillion Cloud after sign-in (or after adding BYOK/Ollama keys). |
| Local `GET /api/credentials/status` | `200 OK` | Supports `QUADRILLION_API_KEY` (`local`), `QUADRILLION_ACTIVATION_KEY`, `OPENAI_API_KEY`, `ANTHROPIC_API_KEY`, `GEMINI_API_KEY`, `OPENROUTER_API_KEY`, `YOU_API_KEY`, Azure Entra, Slack, GitHub, Linear. |
| Cloud `GET https://app.quadrillion.ai/api/models` & `https://app.quadrillion.cloud/api/models` | `401 {"detail":"Not authenticated"}` | Confirms live Quadrillion Cloud API backend; `GET /api/status/banners` returned `200 []`. |

### 3.2 Endpoints, Auth, Plans, Models & CLI Surfaces (Verified from Docs & App Metadata)

- **Web & Cloud API:** `https://app.quadrillion.ai` / `https://app.quadrillion.cloud`.
- **Desktop Browser Auth:** `https://quadrillion.io/desktop-login` (WorkOS SSO, Google, Microsoft, GitHub -> callback via `qualia://` deep link or manual sign-in token paste, storing a `qd_live_...` credential locally).
- **User API Keys (Pro / Max / Enterprise):** `https://app.quadrillion.cloud/v1/models/<handle>/<name>/predict` (`Authorization: Bearer $QUALIA_API_KEY`, async `202` + `Location` polling or SSE streaming; usage bills against plan limit).
- **Plan & Quota Mechanics (`https://quadrillion.ai/pricing`, `docs.quadrillion.ai/account-and-organization.md`):**
  - **Free (`$0/forever`):** Limited monthly agent usage, limited models, `4` compute credits/mo, `10 GB` storage, `50` workspaces, no API keys, phone verification required.
  - **Pro (`Free first month`, then `$20/month`):** **Increased weekly agent usage** (resets weekly — user's window resets **today `2026-12-03 17:00 UTC` / noon ET**), **`25` monthly compute credits** (**Cloud GPUs included; unused compute credits roll over 90 days**), `100 GB` cloud storage, `250` workspaces, Frontier model access, API keys, Slack & MCP connectors, optional prepaid token/compute credit top-ups.
  - **Max (`$200/month`):** Highest weekly agent usage, `250` compute credits/mo (90-day rollover), `500 GB` storage.
  - **Enterprise (Custom):** SSO, pooled billing, BYOK on Qualia Cloud, **Zero Data Retention (ZDR)**, SOC 2 Type I/II, HIPAA, on-prem/VPC.
  - *Note on Live Quota Balance:* Exact remaining weekly agent % and compute credits cannot be probed until the user completes interactive browser login (`NEEDS_USER_ACTION`).
- **Models & Context Mechanics (`https://quadrillion.ai/policies`, `model-utils`, `settings/ai.md`):**
  - **Hosted Cloud Providers:** **OpenAI**, **Anthropic**, and **Google (Gemini)** (exact live model IDs/reasoning-effort variants & upgrade locks populate `/models` from `app.quadrillion.cloud` after sign-in). **Lemma** (`https://quadrillion.ai/lemma`) is Quadrillion's waitlist research-intuition model.
  - **Desktop BYOK / Local Providers:** OpenAI, Anthropic, Google Gemini, OpenRouter, Fireworks, Ollama, LM Studio, OpenAI-Compatible, Azure OpenAI/Foundry (`api_key`, `apiKeyHelper` command, or `Azure Entra ID`).
  - **Context Management:** Automatic compaction defaults to `500,000` tokens (configurable down to `150,000` in **Settings > Agents**) plus manual `/compact`.
- **CLI, Headless Server & Agent Integrations:**
  - **Desktop / Headless Binary:** `qualia` (`$HOME/.local/bin/qualia`) and `quadrillion-server --base_path none --host 127.0.0.1 --serve-frontend` (also available standalone via `qualia-1.0.3-linux-x64.tar.gz`).
  - **Qualia Hillclimb Preview (`https://docs.quadrillion.ai/hillclimb`):** Optional MCP/skill bridge for Codex (`codex mcp add qualia -- node .../scripts/qualia.mjs mcp`) or Claude Code (avoid Claude Code on `H4`-restricted work), uploading `<= 200` files / `8 MiB` per file / `32 MiB` total to Qualia Cloud `/optimize` runs.
  - **Task Variable Client (`qualia` inside kernels):** `qualia.submit_variable`, `qualia.add_evidence`, `qualia.get`, `qualia.save_figure` (installed inside Qualia's Python/R/Julia kernels; unrelated to PyPI `qualia` or npm `quad-code`).

---

## 4. Privacy, ZDR & `H4` / `SOP-11` Compliance Guardrails

1. **No ZDR on Qualia Pro (`https://quadrillion.ai/policies` & `/pricing`):** Zero Data Retention with OpenAI, Anthropic, and Google applies **only on Enterprise**.
2. **Model Improvement Defaults ON (`Terms §7.2`):** For individual accounts created on/after **Nov 7, 2026**, Quadrillion collects Session Data (prompts, code, workspace files, notebooks, outputs) for model training by default unless toggled OFF. Turning it OFF stops new training use immediately and deletes prior training data within 30 days.
3. **Desktop Diagnostics & OTLP Tracing:** Local `desktop-diagnostics.json` (`choice: false`) and `QUALIA_ENABLE_SENTRY=false` are pre-set locally. Note that `quadrillion-server` initializes production OTLP trace export (`otlp-gateway-prod-us-east-3.grafana.net`) in `prod` mode unless restricted.
4. **Strict Data-Sharing Boundary:** **NEVER** upload private `Foundation-0/wc-opti`, `Foundation-0/wc-spec`, internal `expedition` code, API keys, or unreleased weights/circuits to Qualia Cloud/Pro. Restrict Qualia Pro exclusively to **public repositories** (`whitecircle/halo@competition`, `Foundation-0/ground0`), **public papers/models**, and **synthetic/self-contained benchmarks**.
5. **`H4` / `SOP-11` Non-Claude Mandate (`0` Claude on RL, inference, interp, quant):** Do **NOT** use **`Auto`** in Qualia's model picker (it may route to Anthropic Claude). Explicitly pin **OpenAI** or **Google Gemini** in **both** **Settings > Models > Agent Model** and **Sub-agent model** (turn **Use parent agent** off or pin both to non-Claude models).

---

## 5. Exact User Action Needed (~2 Minutes)

1. **Launch & Sign In:** Run `qualia` (from terminal or Omarchy launcher) or open `https://app.quadrillion.ai`, and complete WorkOS/Google/GitHub sign-in (`https://quadrillion.io/desktop-login`). The `qualia://` URI callback is already bound to `qualia.desktop`.
2. **Disable Cloud Training Immediately:** Open **Account Settings > Privacy** (`https://app.quadrillion.ai/settings/privacy`) and toggle **OFF** **Help improve our AI models**.
3. **Lock Non-Claude Models (`H4`):** Open **Settings > Models** and set both **Agent Model** and **Sub-agent model** explicitly to an **OpenAI** or **Google Gemini** model (never `Auto`, never Anthropic/Claude).
4. **Check Pre-Reset Quota:** Hover **Usage** in the title bar (or open `https://app.quadrillion.ai/settings/usage`) to read exact remaining weekly agent % and confirm the `2026-12-03 17:00 UTC` (noon ET) reset timestamp before starting runs.

---

## 6. Highest-ROI Pre-Noon-ET Quota Plan (`< 2026-12-03 17:00 UTC`)

**Key Billing Asymmetry:** Pro's **weekly agent token allowance resets at noon ET (`17:00 UTC`)**, whereas the **25 monthly compute credits roll over for 90 days**. Therefore, **burn the expiring weekly agent tokens aggressively on CPU-only / `0`-GPU-credit research loops**, and preserve monthly GPU compute credits for dedicated bursts!

1. **Priority 1 — `wc-spec` Pure-`Init` Lean 4.36.0 Proof & Tactic Hillclimb (Public `ground0` + Public Specs, `0` GPU Credits):**
   - In a clean **Qualia Cloud** CPU workspace containing only public `Foundation-0/ground0` specs and open Lean `4.36.0` toolchains (`Pure-Init` only, no Mathlib, no `Classical`/`sorry`/`native_decide`), run **Independent Mode + Parallel Agents** (pinned to OpenAI/Gemini) to search multi-tactic proof trajectories on hard `T2–T4` algebra/nat/list lemmas (where Day-1 Gemma-4 smoke scored `0/30`).
   - Use `qualia.submit_variable()` / `Script` mode to require live `lean` exit `0` + `#print axioms` checks on every candidate, then re-verify exported traces locally through `wc-spec`'s `R1–R5` oracle before any training use.
2. **Priority 2 — `wc-opti` Public Halo Reference Kernel Analysis & Symbolic Parity (Public `whitecircle/halo@competition` Only, `0` GPU Credits):**
   - Load **only** public `whitecircle/halo@competition` (`v1.3.0`) `Inkling-2` / `GptOss` / `Gemma-4` reference scripts (`0` private `wc-opti` code!).
   - Burn parallel agent iterations on CPU PyTorch/SymPy algebraic derivations and roofline modeling: (a) analyze why `1024x1` bottlenecks differ from `8192x1` (`compare.py` dispatch/tile geometry), (b) derive & finite-precision-check exact algebraic rewrites (RMSNorm/RoPE/LoRA/1-GEMM/NVFP4 scale folding) in BF16/FP32 CPU tests, and (c) produce standalone parity test specifications ready for local/Modal implementation.
3. **Priority 3 — Interpretability / `EXP-Q129` Synthetic Toy-Model & Open-Literature Cross-Checks (`0` GPU Credits, Non-Claude):**
   - Run parallel CPU notebooks testing **publicly known mathematical formulations** (e.g., synthetic Softplus/GELU/SiLU/SwiGLU `L2`-vs-`L3` curvature separation, `m > d` superposition recovery baselines comparing PCA / 1st-order `J^T J` / 2nd-order curvature / curl / TopK SAE, and small modular-addition MLP grokking trajectories) — keeping all private `track-s261` drafts local and exporting only clean figures/tables via `qualia.save_figure()`.
