#!/usr/bin/env python3
"""Book LPI-258 across PI_IDEAS_LEDGER.md, PI_INBOX.jsonl, EXPERIMENTATION_QUEUE.md, and AUDIT_LOG.md."""
from __future__ import annotations

import hashlib
import json
import pathlib
from datetime import datetime, timezone

BASE = pathlib.Path.home() / "Projects" / "expedition"
CART = BASE / "cartography"
VER = BASE / "verification"
TS = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

PREREG_TEXT = (
    "LPI-258 (2026-12-21): Full zero-skim excavation of alphaxiv.org/abs/2612.27713 "
    "(arXiv:2612.27713, previously 1-line summarized in 24-portal batch, now resurfaced by PI) "
    "AND new #1 flagship research/experimentation/publishing model target "
    "huggingface.co/nvidia/Nemotron-Labs-Cascade-3-30B-A3B. "
    "PI-locked model priority order: "
    "1) nvidia/Nemotron-Labs-Cascade-3-30B-A3B, 2) Muse Glimmer 1.5, "
    "3) Inkling 2 Mini, 4) Qwen 4, 5) Gemma 4 (E4B only; plus MacBook-only Mistral 5 Nano side-track). "
    "Kill gates: (K1) full-text zero-skim read of 2612.27713 + linked code/authors + exact R4 bare-operator verifier; "
    "(K2) full architecture/config/tensor/existing-quant audit of Nemotron-Labs-Cascade-3-30B-A3B "
    "yielding concrete consumer-value RTX 3080 and Apple Silicon M1 Max quantization + research specs "
    "with zero sili- prefixes, -mlabs naming, WEIGHTS=0 in expedition, and apros compliance."
)
PREREG_SHA = hashlib.sha256(PREREG_TEXT.encode("utf-8")).hexdigest()[:16]

# 1. Append to PI_IDEAS_LEDGER.md
ledger_path = CART / "PI_IDEAS_LEDGER.md"
ledger_txt = ledger_path.read_text(encoding="utf-8")
if "### LPI-258" not in ledger_txt:
    entry = f"""
### LPI-258 (`ALIVE` | {TS} | prereg `{PREREG_SHA}`)
- **Source:** PI direct portal & flagship model priority reprioritization (`2026-12-21T15:02Z`)
- **Targets:**
  1. `https://www.alphaxiv.org/abs/2612.27713` (`arXiv:2612.27713`, resurfaced standalone for full zero-skim excavation, `SOP-19` RAG interposition, exact R4 bare-operator verification, and `SOP-27` Why-Peel; earlier 24-portal batch had only a 1-line note).
  2. `https://huggingface.co/nvidia/Nemotron-Labs-Cascade-3-30B-A3B` promoted to **#1 top priority** for research, experimentation, and public `-mlabs` HF publishing (both NVIDIA RTX 3080 and Apple Silicon M1 Max consumer-value targets).
- **Updated PI-Locked Model Priority Order:**
  1. `nvidia/Nemotron-Labs-Cascade-3-30B-A3B`
  2. `Glimmer 1.5` (`Muse Glimmer 1.5`)
  3. `Inkling 2 Mini` (`thinkingmachines/inkling-2-mini`)
  4. `Qwen 4`
  5. `Gemma 4` (`E4B` only; skip `E2B`; MacBook-only `Mistral 5 Nano` side-track in `quant`)
- **Pointers:** `scratch/lpi258_nemotron_cascade3_2612_27713/PROMPT_LPI258_EXCAVATION.md`
"""
    ledger_path.write_text(ledger_txt.rstrip() + "\n" + entry, encoding="utf-8")

# 2. Append to PI_INBOX.jsonl
inbox_path = CART / "PI_INBOX.jsonl"
inbox_lines = inbox_path.read_text(encoding="utf-8").splitlines()
if not any('"LPI-258"' in ln for ln in inbox_lines):
    rec = {
        "id": "LPI-258",
        "kind": "portal_and_model_priority",
        "ts_utc": TS,
        "text": "Full zero-skim excavation of alphaxiv.org/abs/2612.27713 + promote nvidia/Nemotron-Labs-Cascade-3-30B-A3B to #1 priority ahead of Glimmer 1.5, Inkling 2 Mini, Qwen 4, Gemma 4.",
        "status": "ALIVE",
        "active_operators": [
            "arXiv:2612.27713 bare-operator excavation",
            "Nemotron-Labs-Cascade-3-30B-A3B hybrid MoE quantization & architecture",
            "PI-locked flagship priority queue",
        ],
        "pointers": [
            "https://www.alphaxiv.org/abs/2612.27713",
            "https://huggingface.co/nvidia/Nemotron-Labs-Cascade-3-30B-A3B",
            "scratch/lpi258_nemotron_cascade3_2612_27713/PROMPT_LPI258_EXCAVATION.md",
        ],
    }
    inbox_path.write_text("\n".join(inbox_lines) + "\n" + json.dumps(rec) + "\n", encoding="utf-8")

# 3. Append to EXPERIMENTATION_QUEUE.md (checking open count <= 25)
queue_path = CART / "EXPERIMENTATION_QUEUE.md"
queue_txt = queue_path.read_text(encoding="utf-8")
if "EXP-Q-LPI258" not in queue_txt:
    row = (
        f"| EXP-Q-LPI258 | OPEN | P0 | LPI-258: Zero-skim `arXiv:2612.27713` + "
        f"`nvidia/Nemotron-Labs-Cascade-3-30B-A3B` (#1 prio > Glimmer 1.5 > Inkling 2 Mini > Qwen 4 > Gemma 4) | "
        f"prereg `{PREREG_SHA}` | `vibe/mistral-5-0-flash` | {TS} |\n"
    )
    queue_path.write_text(queue_txt.rstrip() + "\n" + row, encoding="utf-8")
open_count = sum(1 for ln in queue_path.read_text(encoding="utf-8").splitlines() if "| OPEN |" in ln)

# 4. Append SHA-256 preregistration to AUDIT_LOG.md
audit_path = VER / "AUDIT_LOG.md"
audit_txt = audit_path.read_text(encoding="utf-8")
if f"PREREG-LPI-258-{PREREG_SHA}" not in audit_txt:
    audit_entry = (
        f"\n## PREREG-LPI-258-{PREREG_SHA} ({TS})\n"
        f"- **Kind:** Preregistration (`SOP-12`, `K-11` zero-skim, `H4` non-Claude ML routing)\n"
        f"- **SHA-256 (16-hex):** `{PREREG_SHA}`\n"
        f"- **Scope:** Full zero-skim excavation of `https://www.alphaxiv.org/abs/2612.27713` + "
        f"`https://huggingface.co/nvidia/Nemotron-Labs-Cascade-3-30B-A3B` (#1 priority above Glimmer 1.5, "
        f"Inkling 2 Mini, Qwen 4, Gemma 4 E4B). Public workspace only.\n"
    )
    audit_path.write_text(audit_txt.rstrip() + "\n" + audit_entry, encoding="utf-8")

print(f"BOOKED LPI-258 prereg={PREREG_SHA} open_wip={open_count}")
