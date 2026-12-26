#!/usr/bin/env python3
"""Register LPI-172 (Cloud Agent Offload Audit across all installed CLIs) and write probe prompt."""
from pathlib import Path
import json
from datetime import datetime, timezone

HOME = Path.home()
EXP = HOME / "Projects" / "expedition"
OUT = EXP / "scratch" / "lpi172_cloud_agents"
OUT.mkdir(parents=True, exist_ok=True)

INBOX = EXP / "cartography" / "PI_INBOX.jsonl"
LEDGER = EXP / "cartography" / "PI_IDEAS_LEDGER.md"
ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

existing_ids = set()
if INBOX.exists():
    for line in INBOX.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            try:
                existing_ids.add(json.loads(line).get("id"))
            except json.JSONDecodeError:
                pass

if "LPI-172" not in existing_ids:
    entry = {
        "id": "LPI-172",
        "kind": "infrastructure",
        "ts_utc": ts,
        "text": "Audit and harness cloud/remote agent modes across all installed CLIs (codex, claude, vibe/mistral, hermes, devin, qwen, opencode, commandcode, muse, agy/gemini) to bypass local 31 GiB RAM / CPU limits while distinguishing plan-included free cloud execution vs paid spend.",
        "status": "ALIVE",
        "active_operators": [
            "cloud-agent-capability-matrix",
            "plan-included-vs-paid-gate",
            "off-host-lean-and-math-scaling"
        ],
        "pointers": [
            "scratch/lpi172_cloud_agents/CLOUD_AGENT_MATRIX.md",
            "scratch/lpi172_cloud_agents/CLOUD_SUMMARY.md"
        ]
    }
    with INBOX.open("a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")
    print("APPENDED LPI-172 to PI_INBOX.jsonl")

ledger_txt = LEDGER.read_text(encoding="utf-8") if LEDGER.exists() else ""
if "LPI-172" not in ledger_txt:
    block = (
        "\n### LPI-172 — Cloud / Remote Agent Offload Matrix Across Installed CLIs (`ALIVE`)\n"
        f"- **Logged:** {ts} | **Kind:** `infrastructure` | **Status:** `ALIVE` (read-only CLI capability + auth + billing audit dispatched)\n"
        "- **Mandate:** Bypass local 31 GiB RAM / CPU caps by harnessing remote/cloud execution modes in `codex`, `claude`, `vibe`, `hermes`, `devin`, `qwen`, `opencode`, `commandcode`, `muse`, and `agy`/`gemini` — explicitly flagging plan-included vs extra-spend gates.\n"
        "- **Outputs:** `scratch/lpi172_cloud_agents/{CLOUD_AGENT_MATRIX.md,CLOUD_SUMMARY.md}`\n"
    )
    with LEDGER.open("a", encoding="utf-8") as f:
        f.write(block)
    print("APPENDED LPI-172 to PI_IDEAS_LEDGER.md")

PROMPT = f"""# Audit Cloud / Remote Agent Capabilities Across All Installed CLIs (`LPI-172`)

Strictly READ-ONLY audit (do NOT launch any paid cloud jobs, do NOT print or leak any API keys/tokens/secrets!).

Inspect the `--help` output, subcommands, and non-secret config status of ALL installed agent CLIs on this host:
`codex`, `claude`, `vibe`, `hermes`, `devin`, `qwen`, `opencode`, `commandcode`, `muse`, `agy`, `gemini` (plus check `which jules` or any cloud-agent binaries in `$HOME/.local/bin` or PATH).

For EVERY CLI found:
1. Run `<cli> --help` and probe cloud/remote/background/web/teleport/env subcommands (e.g. `codex cloud --help`, `codex exec --help | grep -i cloud`, `claude --help | grep -iE "remote|cloud|teleport|web"`, `claude remote-control --help` if present, `devin --help`, `vibe --help`, `hermes --help`, `opencode --help`, `qwen --help`, `commandcode --help`, `muse --help`, `agy --help`, `gemini --help`).
2. Check read-only environment/list status where safe and free (e.g. `codex cloud list` if available, `devin` cloud status, etc. — NEVER create/start/submit a cloud job or spend money!).
3. Check `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` and `$HOME/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md` (bounded slices!) to see what plans/credits already cover cloud execution vs what incurs extra paid billing.
4. Note whether each cloud mode can run headless non-interactively from CLI, whether it requires a pushed GitHub branch, whether it can build Lean 4 / run Python off-host, and whether H4 (`0` Claude on RL/ML/Inference/WSP) applies.

**Deliverables (MUST WRITE BOTH):**
- Full matrix & copy-paste verified CLI syntax: `{OUT}/CLOUD_AGENT_MATRIX.md`
- Compact executive summary (`<= 28 lines`!): `{OUT}/CLOUD_SUMMARY.md`

NEVER print secrets, tokens, or `.env` values. Do NOT start any remote job.
"""

(OUT / "PROMPT_CLOUD_AUDIT.md").write_text(PROMPT, encoding="utf-8")
print("WROTE PROMPT_CLOUD_AUDIT.md")
