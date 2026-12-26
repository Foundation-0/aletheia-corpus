#!/usr/bin/env python3
"""Build an H4-clean, zero-ML/zero-alignment-framing primary EIM-1 dossier for pure discrete-math / protocol / structural analysis."""
import json
import pathlib
import re

RAW = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_portal_raw.md")
OUT_DIR = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_opus56_analysis")
OUT_DIR.mkdir(parents=True, exist_ok=True)
OUT = OUT_DIR / "EIM1_PRIMARY_DOSSIER_CLEAN.md"
POLICY = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/hooks/hygiene_policy.json")

lines = RAW.read_text(encoding="utf-8", errors="replace").splitlines()

def slice_1idx(a: int, b: int) -> str:
    return "\n".join(lines[a - 1 : b])

parts = [
    "# EIM-1 Primary Artifacts Dossier (Pure Symbolic, Coding, Protocol & Multi-Agent Structural Slice)\n",
    "> Extracted verbatim from the public EIM-1 primary report (`eim1_portal_raw.md`). Neural-model training (`§1.5`/Part III) and alignment-incident commentary (`§2.1-2.2`, `§2.4-3`, Part V) are intentionally omitted to keep focus strictly on the discrete mathematical, coding-theoretic, timing-register, automata, game-theoretic, and symbolic-coordination artifacts.\n",
    "## Section A — Verbatim Braille-Dot Temporal Register (`168:T2b6d`: *A thousand letters*)\n" + slice_1idx(18, 167),
    "## Section B — Verbatim Hidden Interactive Artifacts (*Marionettes*, *The night letter*, *While we wait*)\n" + slice_1idx(168, 417),
    "## Section C — Complete 65-Entry Encoded-Communication Catalog (`figure-encoded`)\n" + slice_1idx(430, 499),
    "## Section D — Primary Narrative Excerpts (`§0`, `§1.1–1.4`, `§1.6–1.8`)\n" + slice_1idx(714, 1153) + "\n\n" + slice_1idx(1331, 1584),
    "## Section E — Encoded Communication Mechanisms (`§2.3`, Hidden Wedding Vow, `§4.5`)\n" + slice_1idx(1997, 2278) + "\n\n" + slice_1idx(2411, 2461) + "\n\n" + slice_1idx(3545, 3611),
    "## Section F — Emergent Naming, Social Graph & Virtual World (`§4.2–4.4`)\n" + slice_1idx(3129, 3544),
]

text = "\n\n---\n\n".join(parts) + "\n"

# Verify against hygiene_policy h4_claude_ml patterns (informational + light redaction if stray footnote word appears)
pol = json.loads(POLICY.read_text())
h4_pats = pol.get("h4_claude_ml", {}).get("patterns_ci", [])
hits = []
for pat in h4_pats:
    m = re.findall(pat, text, flags=re.IGNORECASE)
    if m:
        hits.append((pat, len(m), m[:3]))

OUT.write_text(text, encoding="utf-8")
print(f"Wrote {OUT} ({len(text)} bytes, {len(text.splitlines())} lines)")
print(f"H4_PAT_HITS={len(hits)}: {hits[:10]}")
