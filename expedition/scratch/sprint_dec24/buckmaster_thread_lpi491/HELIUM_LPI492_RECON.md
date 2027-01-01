# HELIUM `LPI-492` Urgent Recon — Grok Cloud CLI, Upstream `tristanbuckmaster/*`, HF Streaming & Lean Status

---

## 1. `grok` CLI (`1.0.122`, `6601fc1d2a9d`) — Cloud / Non-Interactive Commands

**Key finding:** `grok 1.0.122` has **NO** `grok cloud` subcommand to *submit* remote cloud jobs from this CLI! What it **does** have:

| Mode | Exact Command Syntax | What It Does |
|---|---|---|
| **Local headless single-turn** | `grok -p "<prompt>" --model <id> --reasoning-effort <off\|low\|medium\|high\|xhigh> --output-format json --max-turns <N> --permission-mode <mode> --cwd <dir>` (or `--prompt-file <path>`, `--session-id <uuid>` / `-r <id>`) | Runs a single headless agent turn locally and emits JSON to stdout (what `grok-swarm` uses). |
| **Headless WS relay** | `grok agent headless [--grok-ws-origin <URL>] [--grok-ws-url <URL>] [--leader-socket <PATH>]` | Connects this machine's agent headlessly to the Grok WebSocket relay (not a job submitter). |
| **Cursor private worker** | `grok worker {start\|stop\|status\|controller} [--name <NAME>] [--worker-dir <DIR>] [--max-agents <N>] [--pool <NAME>] [--api-key <KEY>]` | Registers *this machine* as a self-hosted worker to **claim** Cursor Cloud Agent requests (`status` lists claims; `controller` runs spawn hooks). |
| **List / search / fetch sessions** | `grok sessions list` · `grok sessions search <kw>` · `grok sessions delete <id>` · `grok export <id>` · `grok usage --json` | Local session history, Markdown export, and plan usage JSON (needs Grok background service). |

**Bottom line:** To dispatch cloud jobs from this CLI you would need the web/API endpoint or Cursor Cloud Agent API; `grok worker` only makes *this* host execute incoming claims.

---

## 2. Live Upstream `tristanbuckmaster/*` GitHub State (`2027-01-01`)

| Repo | Default Branch | Last Pushed | License | Open Issues | Open PRs |
|---|---|---|---|---:|---:|
| `tristanbuckmaster/navier-stokes` | `main` | `2026-12-31T22:02:10Z` | **none** | **11** (`#1, #3, #5, #6, #7, #8, #9, #26–#29`) | **1** (`PR #4`, README `PrintAxioms` doc by `nick4fake`) |
| `tristanbuckmaster/navier-stokes-certificate-audit` | `main` | `2026-12-31T22:02:14Z` | **none** | **0** | **0** |
| `tristanbuckmaster/navier-stokes-certificate-julia` | `main` | `2027-01-01T04:43:52Z` | **none** | **0** | **0** |

- **NO open PRs exist** on any of the 3 repos for:
  - Issue `#26` (8 unchecked theorems + `CellLayerChallenge.lean` comparator gap)
  - Stage-13 Ozaki 3-schedule / aligned-RNS / Cauchy norm gate
  - `residue_product.py` / 24 cuBLAS sites / `K_BLOCK_MAX`
  - Exterior `|y| > 165` multi-zone compression (`weights/functions.py:73`, `tail.py:110,284`)
- **Latest `navier-stokes-certificate-julia` commit:** `54765839` (`2027-01-01T04:43:51Z`, `Status: 513 of 866 conditions...`). Layout is still ONLY `.gitignore`, `README.md`, `STATUS.md`, `status/` (NO Julia source!).
- **`navier-stokes` root layout:** `.gitignore`, `README.md`, `certificate`, `lean`, `paper` (no `CONTRIBUTING.md`, no `LICENSE`).
- **PRs `#16–#25` on `navier-stokes`:** ALL closed, ALL `merged=no` (unmerged external research PRs).

---

## 3. HF Dataset `tristanbuckmaster/navier-stokes-certificate` (`/tmp/hf_bm_cert_tree.json`)

- **10 outer files, total `1,362,896,255,036 B` (`1.3629 TB`):**
  - `alpha1.tar.part00` .. `alpha1.tar.part05`: `195,000,000,000 B` each (`lfs=yes`)
  - `alpha1.tar.part06`: `192,896,250,880 B` (`lfs=yes`)
  - `.gitattributes` (`2,504 B`), `README.md` (`1,064 B`), `SHA256SUMS.parts` (`588 B`)
- **HTTP Range streaming WORKS (`curl -sSI -L -r 0-0`):**
  - `HTTP/2 302` → `HTTP/2 206 Partial Content`
  - `accept-ranges: bytes`
  - `content-length: 1`
  - `content-range: bytes 0-0/195000000000`
  - **Implication for `U-1`:** We can inspect/stream individual tar headers and small top-level files (`weights.npz`, `errors.json`, `final_parameters.json`, etc.) directly over HTTP Range **without** downloading 1.36 TB!

---

## 4. Live Lean `4.37.1` Flip Check
- **`EmadDiffusionBridge.lean` (`a86bd36819ec`, 449L, Swarm M):** **FLIPPED GREEN — `READY_TO_SHIP`!** `lean_rc=0 out=0 err=0`, `leanchecker_fresh_rc=0 out=0 err=0`!
- **`SignedTreeInertia.lean` (`7d02cd4180a0`, 1,635L, Swarm H):** **Unchanged** since Round-12 (`lean_rc=1`).
