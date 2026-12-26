from pathlib import Path
import re

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
OUT = ROOT / "scratch/lpi160_false_bedrock_audit/CORPUS_FALSE_BEDROCK_PACKET.md"

WALL_RE = re.compile(
    r"(FALSIFIED|KILLED|PARTIAL|FRAGILE|OBSTRUCTION|SURPRISE|WALL|DROPPED|NO_SIGNAL|DEAD|CAVEAT|MISMATCH|IMPOSSIB|FAIL|REFUTED|BLOCKED|STALLED)",
    re.IGNORECASE,
)

parts = ["# Pre-Compiled Corpus False-Bedrock Packet (LPI-160)\n"]

def add_full_file(rel: str, max_bytes: int = 250_000) -> None:
    p = ROOT / rel
    if not p.exists():
        return
    txt = p.read_text(encoding="utf-8", errors="replace")
    parts.append(f"\n---\n## FILE: {rel} ({len(txt)} B)\n")
    if len(txt) <= max_bytes:
        parts.append(txt)
    else:
        lines = txt.splitlines()
        keep = set()
        for i, ln in enumerate(lines):
            if WALL_RE.search(ln) or ln.startswith("#"):
                for j in range(max(0, i - 3), min(len(lines), i + 8)):
                    keep.add(j)
        out_lines = []
        prev = -2
        for idx in sorted(keep):
            if idx > prev + 1:
                out_lines.append(f"... [skipped lines {prev+2}..{idx}] ...")
            out_lines.append(f"L{idx+1}: {lines[idx]}")
            prev = idx
        joined = "\n".join(out_lines)
        parts.append(joined[:max_bytes])

for rel in [
    "cartography/PI_IDEAS_LEDGER.md",
    "cartography/UNLOCK_FRONTIER.md",
    "cartography/CONVERGENCE_WEAVES.md",
    "cartography/EXPERIMENTATION_QUEUE.md",
    "cartography/KAIZEN_CHANGELOG.md",
    "verification/AUDIT_LOG.md",
    "cartography/frontier_portals.md",
]:
    limit = 600_000 if rel == "verification/AUDIT_LOG.md" else 220_000
    add_full_file(rel, max_bytes=limit)

parts.append("\n---\n## SCRATCH SUMMARIES & FINDINGS WITH WALL/KILL/SURPRISE SIGNALS\n")
scratch = ROOT / "scratch"
scratch_count = 0
scratch_budget = 600_000
scratch_used = 0
for p in sorted(scratch.rglob("*.md")):
    name = p.name
    if not (
        name.startswith("SUMMARY_")
        or name.startswith("FINDINGS")
        or name.startswith("VERDICT")
        or "WALL" in name.upper()
        or "OBSTRUCTION" in name.upper()
    ):
        continue
    if "lpi160_false_bedrock_audit" in p.parts:
        continue
    txt = p.read_text(encoding="utf-8", errors="replace")
    if not WALL_RE.search(txt):
        continue
    chunk = txt[:8000]
    rel = str(p.relative_to(ROOT))
    entry = f"\n### {rel} ({len(txt)} B)\n{chunk}\n"
    if scratch_used + len(entry) > scratch_budget:
        break
    parts.append(entry)
    scratch_used += len(entry)
    scratch_count += 1

final = "\n".join(parts)
OUT.write_text(final, encoding="utf-8")
print(f"WROTE {OUT}: {len(final):,} B (~{len(final)//4:,} tok), scratch_docs={scratch_count}")
