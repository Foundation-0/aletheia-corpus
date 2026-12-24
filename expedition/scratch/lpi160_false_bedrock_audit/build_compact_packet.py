from pathlib import Path
import re

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
OUT = ROOT / "scratch/lpi160_false_bedrock_audit/CORPUS_FALSE_BEDROCK_PACKET_COMPACT.md"

STRONG_WALL_RE = re.compile(
    r"(FALSIFIED|KILLED|PARTIAL|FRAGILE|OBSTRUCTION|SURPRISE|WALL|DROPPED|NO_SIGNAL|DEAD END|REFUTED|IMPOSSIB|BLOCKED|STALLED|DEFERRED|FALSE_BEDROCK|CAVEAT|DISPROVED|FAIL)",
    re.IGNORECASE,
)

lines_out = ["# Compact High-Signal False-Bedrock Corpus Packet (LPI-160)\n"]

def add_targeted(rel: str, max_lines: int) -> int:
    p = ROOT / rel
    if not p.exists():
        return 0
    raw = p.read_text(encoding="utf-8", errors="replace").splitlines()
    lines_out.append(f"\n---\n## FILE: {rel} (total {len(raw)} lines)")
    if len(raw) <= max_lines:
        for i, ln in enumerate(raw, 1):
            lines_out.append(f"L{i}: {ln[:220]}")
        return len(raw)
    picked = []
    for i, ln in enumerate(raw, 1):
        if STRONG_WALL_RE.search(ln) or ln.startswith("## ") or ln.startswith("### "):
            picked.append(f"L{i}: {ln[:220]}")
    # Sample evenly if still over budget (keep head, tail, and evenly spaced middle)
    if len(picked) > max_lines:
        head_n = max_lines // 4
        tail_n = max_lines // 2
        mid_n = max_lines - head_n - tail_n
        mid_pool = picked[head_n : len(picked) - tail_n]
        step = max(1, len(mid_pool) // max(1, mid_n))
        picked = picked[:head_n] + mid_pool[::step][:mid_n] + picked[-tail_n:]
    lines_out.extend(picked)
    return len(picked)

budgets = [
    ("cartography/PI_IDEAS_LEDGER.md", 1200),
    ("cartography/UNLOCK_FRONTIER.md", 600),
    ("cartography/CONVERGENCE_WEAVES.md", 600),
    ("cartography/EXPERIMENTATION_QUEUE.md", 500),
    ("cartography/KAIZEN_CHANGELOG.md", 500),
    ("verification/AUDIT_LOG.md", 1800),
    ("cartography/frontier_portals.md", 700),
]

counts = {}
for rel, b in budgets:
    counts[rel] = add_targeted(rel, b)

lines_out.append("\n---\n## SCRATCH WALL/KILL/SURPRISE SUMMARIES")
scratch = ROOT / "scratch"
scratch_lines = 0
scratch_cap = 1500
scratch_files = 0
for p in sorted(scratch.rglob("*.md"), key=lambda x: x.stat().st_mtime, reverse=True):
    name = p.name
    if not (name.startswith("SUMMARY_") or name.startswith("FINDINGS") or "WALL" in name.upper() or "OBSTRUCTION" in name.upper()):
        continue
    if "lpi160_false_bedrock_audit" in p.parts:
        continue
    txt = p.read_text(encoding="utf-8", errors="replace").splitlines()
    hits = [f"L{i}: {ln[:200]}" for i, ln in enumerate(txt, 1) if STRONG_WALL_RE.search(ln)]
    if not hits:
        continue
    rel = str(p.relative_to(ROOT))
    block = [f"### {rel} ({len(txt)}L)"] + hits[:12]
    if scratch_lines + len(block) > scratch_cap:
        break
    lines_out.extend(block)
    scratch_lines += len(block)
    scratch_files += 1

OUT.write_text("\n".join(lines_out) + "\n", encoding="utf-8")
total_lines = len(lines_out)
total_bytes = OUT.stat().st_size
print(f"WROTE {OUT}: {total_lines} lines, {total_bytes:,} B (~{total_bytes//4:,} tok), scratch_files={scratch_files}, counts={counts}")
