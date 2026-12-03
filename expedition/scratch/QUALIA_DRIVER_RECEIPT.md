# Qualia Official Low-Load Automation & Pre-Noon-ET Driver Receipt

- **Date (UTC):** `2026-12-03`
- **Route Verdict:** **`CASE_C_WEB_OR_GUI_ONLY`** *(Qualia Pro weekly agent usage is driven strictly via the Desktop GUI app or the browser web app at `https://app.quadrillion.ai`; no officially documented non-interactive headless agent CLI or agent REST API is installed or publicly published.)*
- **Execution Discipline:** `CUDA_VISIBLE_DEVICES=""` (`0` GPU launches, `$0` spend), DOCUMENTED/SANCTIONED routes only (`0` undocumented local endpoint probes, `0` secret/token/keyring/sqlite/browser extraction), running Qualia desktop app left intact (`0` processes terminated), zero `/home/<user>` host paths or secrets logged.

---

## 1. Live Aletheion Footprint of Running Qualia Desktop App

Measured on Aletheion (`16` logical CPUs, `31,772 MiB` RAM, load avg `1.27 2.00 1.80`, available RAM `8,706 MiB`, swap used `12,271 MiB`):

| Component | Processes | Total RSS | `%MEM` Sum | `%CPU` Sum | Notes |
|---|---|---|---|---|---|
| **`quadrillion-server`** (Nuitka backend) | `2` | `1,747.6 MiB` (`1.71 GiB`) | `5.4%` | `8.1%` | `1,211.8 MiB` worker (`7.1%` CPU) + `535.8 MiB` parent (`1.0%` CPU) |
| **`qualia`** (Electron UI/renderers) | `8` | `1,080.0 MiB` (`1.05 GiB`) | `3.0%` | `15.9%` | Main + GPU/zygote/utility/renderer procs |
| **Total Qualia Desktop Footprint** | **`10`** | **`2,827.6 MiB` (`2.76 GiB` / `2.96 GB`)** | **`8.4%`** | **`24.0%`** | Plus `~1.7 GB` Nuitka unpacked runtime in `$HOME/.cache/qualia/tmp` (`/tmp/onefile_*` verified `0`) |

**Takeaway:** Closing the desktop app and running in **`https://app.quadrillion.ai`** (Qualia Cloud) frees **`2.76 GiB` (`2.96 GB`) RAM**, **`~24%` single-core CPU**, and **`~1.7 GB`** temp disk space on Aletheion (`0` local backend overhead).

---

## 2. Sanctioned Route Verification Matrix

Checked all official Quadrillion/Qualia binaries (`$HOME/.local/bin/qualia`, `$HOME/.local/opt/qualia/`), public documentation (`https://docs.quadrillion.ai/llms.txt` — 36 pages, `https://quadrillion.ai/download`, `https://quadrillion.ai/pricing`, `https://quadrillion.ai/changelog`), public GitHub repos (`quadrillion-labs`), PyPI, and npm:

| Official Surface | Observed Status | Can It Drive Pro Weekly Agent Usage Headlessly? |
|---|---|---|
| **Desktop App (`qualia` v1.0.3)** | Installed at `$HOME/.local/bin/qualia` & running (`10` procs). | **GUI only.** No CLI `exec`/`run` subcommand; invoking binary triggers Electron/single-instance GUI launch. |
| **`quadrillion-server` (`--help`) & Server Tarball (`qualia-1.0.3-linux-x64.tar.gz`)** | `"Quadrillion Jupyter server"` (`--base_path`, `--host`, `--serve-frontend`, `--url-prefix`, `--alembic`, `--install-jupyter`, `--with`, `--version`). | **No headless agent runner.** Tarball only serves the browser UI (`--serve-frontend`) over HTTP/port-forward while still consuming `~1.71 GiB` backend RAM on host. |
| **`quad-code` Terminal App** | Mentioned in `docs.quadrillion.ai/settings/api-keys.md`. | **Unavailable.** Not installed (`which quad-code` missing), absent from `quadrillion.ai/download`, PyPI (`404`), and `quadrillion-labs` GitHub; npm `quad-code@0.1.3` is an unrelated tmux tool (`@quadrillion/cli` `404`). |
| **`qualia-hillclimb` MCP Preview (`docs.quadrillion.ai/hillclimb.md`)** | Separate supplied plugin bundle (`scripts/qualia.mjs mcp`). | **Not present / unavailable.** Not distributed on `quadrillion.ai/download` or `github.com/quadrillion-labs`; docs explicitly note *"API keys alone do not authenticate this preview's Cloud research workflow."* |
| **Qualia User API Keys (`QUALIA_API_KEY`)** | Unset in environment (`QUALIA_API_KEY`, `QUADRILLION_API_KEY`, `QUADRILLION_ACTIVATION_KEY` all `False`). | **Model inference only.** Documented in `account-and-organization.md` for calling user-published models (`/v1/models/<handle>/<name>/predict`), not for driving Qualia Cloud research agents/notebooks/workspaces. |
| **Qualia Cloud Web App (`https://app.quadrillion.ai`) + Slack** | Live (`HTTP 200` on `app.quadrillion.ai`, `app.quadrillion.cloud`, `api.quadrillion.io`). | **YES (Browser Web App — Recommended Zero-Load Route).** Runs Script mode, `/goal`, `∞ Independent`, Parallel agents, Hooks, and Scheduled Pipelines on Cloud compute with **0 local Aletheion RAM/CPU** once desktop app is closed; optionally steerable via Slack (`Where Qualia runs: Qualia Cloud`). |

---

## 3. Compliance Guardrails & Pre-Noon-ET (`17:00 UTC`) Execution Plan

1. **Zero Private Code / Zero Secrets (`No ZDR on Pro`):** Keep `Settings > Privacy > Help improve our AI models` **OFF**. Send **100% PUBLIC** tasks only (NEVER `wc-opti`, `wc-spec`, `halo-private`, `expedition`, `[REDACTED_EXCLUDED:peer_doc]`, keys, or host paths).
2. **`H4` Non-Claude Mandate (`SOP-11`):** In **Settings > Models**, explicitly pin an **OpenAI** or **Google Gemini** model for **both** **Agent Model** and **Sub-agent model** (turn **Use parent agent** OFF; NEVER select `Auto` or Anthropic/Claude).
3. **Preserve 25 Monthly Compute Credits (90-Day Rollover):** Set **GPU spending = `Always ask`** (`Settings > Compute` or `Independence` menu) and run CPU-only tasks (`0` GPU credits) so only the **expiring weekly Pro agent allowance** (resets `2026-12-03 17:00 UTC` / noon ET) is burned.
4. **Desktop App Decision:** We left the user's running Qualia desktop app untouched. To reclaim `2.76 GiB` RAM + `~24%` single-core CPU on Aletheion immediately, close the desktop app and paste the Burn Pack prompts into **`https://app.quadrillion.ai`** (`Script` mode + `∞ Independent` / `/goal`).

---

## 4. Public Burn Pack & Local Lean 4.36.0 Verification

- **Burn Pack Artifact:** `$HOME/Projects/expedition/scratch/QUALIA_PUBLIC_BURN_PACK.md`
  - **SHA-256:** `3484f8ed2996f4c2188b930a126912e57870518c7a7a42529682e9a9d3bf1dda`
  - **`audit-check --safety-scan --include-host-hygiene`:** **`PASS`** (`passed: True`, `0` findings, `0` leaks, `0` host-hygiene issues).
  - **Contents (`0` private code, `0` internal IDs, `0` host paths, explicit non-Claude instructions):**
    - `Option A`: Master `/goal` prompt spawning `6` parallel sub-agents in Script mode.
    - `Option B`: `6` standalone copy-paste **Pure-`Init` Lean 4.36.0 `T2–T4`** proof challenges (`7` theorems: `sumFibSq_eq`, `isort_sorted`, `compile_foldConst_correct`, `runBal_append_balanced`, `fib_dvd_fib_mul`, `qEnq_spec`, `qDeq_spec`) with strict axiom/import bans and `#print axioms` checks.
    - `Option C`: Bonus `0`-GPU-credit CPU algebraic/roofline parity prompt targeting public `whitecircle/halo@competition` only.
- **Local Pre-Check of Burn Pack Lean Statements:**
  - Verified with local `$HOME/.elan/bin/lean` (`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`): exit `0` across all `7` theorem statements (only expected `sorry` placeholder warnings).
  - Verified with `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene` on scratch `.lean` suite: `0` non-`sorry` findings (`0` vacuity, `0` banned imports, `0` syntax/safety issues).
  - Downloaded proofs from Qualia Cloud can be verified locally with `lean` `4.36.0` + `R1–R5` (`aletheia audit-check --lean-audit`).

---

## 5. Receipt Audit (`SOP-17`)

- Verified `$HOME/Projects/expedition/scratch/QUALIA_PUBLIC_BURN_PACK.md` (`sha256: 3484f8ed2996f4c2188b930a126912e57870518c7a7a42529682e9a9d3bf1dda`): `audit-check --safety-scan --include-host-hygiene` **PASS** (`0` findings).
- Verified `$HOME/Projects/expedition/scratch/QUALIA_DRIVER_RECEIPT.md` via `audit-check --safety-scan --include-host-hygiene`: **PASS** (`0` findings; SHA-256 recorded in `@coordinator` handoff).
