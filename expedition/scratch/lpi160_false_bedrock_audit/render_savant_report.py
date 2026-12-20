import json
from pathlib import Path

base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi160_false_bedrock_audit")
data = json.loads((base / "FALSE_BEDROCK_CANDIDATES.json").read_text(encoding="utf-8"))

lines = [
    "# LPI-160 Corpus Expedition: Recursive False-Bedrock Audit Report",
    "",
    f"- **Auditor:** `{data.get('auditor', 'opencode/subq-savant-1.4-free')}`",
    f"- **Packet:** `{data.get('packet', 'CORPUS_FALSE_BEDROCK_PACKET_COMPACT.md')}`",
    f"- **False-Bedrock Resurrections:** `{len(data.get('candidates', []))}`",
    f"- **Confirmed True Bedrocks (Do NOT Reopen):** `{len(data.get('true_bedrocks', []))}`",
    "",
]

mp = data.get("meta_pattern")
if mp:
    lines.append("## Cross-Corpus Meta-Pattern (Puzzle Artwork)")
    if isinstance(mp, dict):
        for k, v in mp.items():
            lines.append(f"- **{k}:** {v}")
    else:
        lines.append(str(mp))
    lines.append("")

lines.append("## Ranked False-Bedrock Resurrections (T1–T4 Sieve + Recursive Why-Peel)")
lines.append("")
for idx, c in enumerate(data.get("candidates", []), 1):
    cid = c.get("id", f"FB-{idx:02d}")
    title = c.get("title") or c.get("pillar") or cid
    lines.append(f"### {idx}. {cid} — {title}")
    for key, val in c.items():
        if key in ("id", "title"):
            continue
        if isinstance(val, dict):
            lines.append(f"- **{key}:**")
            for sk, sv in val.items():
                lines.append(f"  - `{sk}`: {sv}")
        elif isinstance(val, list):
            lines.append(f"- **{key}:** " + "; ".join(str(x) for x in val))
        else:
            lines.append(f"- **{key}:** {val}")
    lines.append("")

lines.append("## Confirmed True Bedrocks (Calibration Controls — Do NOT Reopen)")
lines.append("")
for idx, tb in enumerate(data.get("true_bedrocks", []), 1):
    if isinstance(tb, dict):
        name = tb.get("name") or tb.get("id") or f"TB-{idx}"
        lines.append(f"### {idx}. {name}")
        for k, v in tb.items():
            if k in ("name", "id"):
                continue
            lines.append(f"- **{k}:** {v}")
    else:
        lines.append(f"- {idx}. {tb}")
    lines.append("")

out_md = base / "REPORT_SAVANT_FALSE_BEDROCK_EXPEDITION.md"
out_md.write_text("\n".join(lines), encoding="utf-8")
print(f"RENDERED {out_md}: {out_md.stat().st_size:,} B, {len(lines)} lines")
