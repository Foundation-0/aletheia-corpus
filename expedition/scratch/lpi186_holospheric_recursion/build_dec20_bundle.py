#!/usr/bin/env python3
"""Build the Dec 2026 Mathematical Breakthroughs 4M-Context Holospheric Recursion Bundle."""
import os
import re
from pathlib import Path

HOME = Path.home()
EXP = HOME / "Projects" / "expedition"
PLUGIN = HOME / ".gemini" / "config" / "plugins" / "aletheia-research"
OUT_DIR = EXP / "scratch" / "lpi186_holospheric_recursion"
OUT_DIR.mkdir(parents=True, exist_ok=True)
BUNDLE_PATH = OUT_DIR / "HOLOSPHERIC_MATH_CORPUS_DEC20.md"
MANIFEST_PATH = OUT_DIR / "BUNDLE_MANIFEST.txt"

SKIP_DIR_PARTS = {
    ".git", ".lake", "__pycache__", "node_modules", ".venv", "chabi",
    "private-publish", "checkout", "astra_checkout", "_tmp_sparse", "repo",
    "pr_stage", "runs",
}
FORBIDDEN_RE = re.compile(
    r"(chabi/|HOLD_PRIVATE_TOS|-----BEGIN .*PRIVATE KEY-----|ghp_[A-Za-z0-9]{20,}|sk-[A-Za-z0-9]{20,}|hf_[A-Za-z0-9]{20,})"
)

PRIORITY_FILES = [
    # 1. Holospheric / Hyperspheric Recursion Protocol Guides
    PLUGIN / "profiles" / "kaizen-core.md",
    PLUGIN / "profiles" / "kaizen-weaver.md",
    PLUGIN / "skills" / "aletheia-research" / "references" / "RETRODICTIVE_RECURSIVE_WHY.md",
    PLUGIN / "skills" / "aletheia-research" / "references" / "TANGENTIAL_APERTURE_PROTOCOL.md",
    PLUGIN / "skills" / "aletheia-research" / "references" / "NEIGHBOR_EXCAVATION_PROTOCOL.md",
    EXP / "tools" / "caelis_interpose.py",
    # 2. Living Crystals, Ledgers & Prior Dec-16 4M Recursion Baseline
    EXP / "cartography" / "crystals" / "coordinator_crystal.md",
    EXP / "cartography" / "crystals" / "kaizen-core.md",
    EXP / "cartography" / "UNLOCK_FRONTIER.md",
    EXP / "cartography" / "PI_IDEAS_LEDGER.md",
    EXP / "scratch" / "corpus_recursion_4m_receipt.txt",
    # 3. Brand-New Dec 19-20 Community Portals (math0#211/#270 + openai/math#10 Family 386)
    EXP / "scratch" / "portals" / "math0_pr211_270" / "REPORT.md",
    EXP / "scratch" / "portals" / "math0_pr211_270" / "pr270_peeling" / "REPORT_PEELING.md",
    EXP / "scratch" / "portals" / "math0_pr211_270" / "pr270_latest" / "REPORT_PR270_LATEST.md",
    EXP / "scratch" / "portals" / "openai_math_pr10" / "QUICK_TRIAGE.md",
    EXP / "scratch" / "portals" / "openai_math_pr10" / "DEEP_SUMMARY.md",
    EXP / "scratch" / "portals" / "openai_math_pr10" / "DEEP_AUDIT_REPORT.md",
]

SCAN_DIRS = [
    EXP / "scratch" / "lpi179_strikes",
    EXP / "scratch" / "lpi178_pingpong",
    EXP / "scratch" / "lpi173_blitz",
    EXP / "scratch" / "lpi171_neon_astra_collab",
    EXP / "scratch" / "lpi170_post_abc_frontier",
    EXP / "scratch" / "lpi166_work",
    EXP / "scratch" / "lpi163_daze_full_paper",
    EXP / "scratch" / "lpi162_headline_frontier",
    EXP / "scratch" / "lpi161_strike2_and_portals",
    EXP / "scratch" / "lpi160_false_bedrock_audit",
    EXP / "scratch" / "lpi159_neural_mediums",
    EXP / "scratch" / "portals" / "openai_math_pr10" / "astra_hard_peel",
    EXP / "publish" / "aletheia-corpus" / "torus-knot-analysis",
]

ALLOW_NAMES_RE = re.compile(
    r"(FINDINGS|REPORT|SUMMARY|RECEIPT|PR_BODY|ROUND[1-4]|STAGE_V|SPEC_|PEEL|WHY|THEOREM|BREAKTHROUGH|SYNTHESIS|KEY|README).*\.md$",
    re.IGNORECASE,
)

MAX_FILE_BYTES = 80_000
MAX_TOTAL_BYTES = 3_200_000  # ~800K-1M tokens: huge signal, huge headroom inside 4M ctx

seen: set[Path] = set()
selected: list[Path] = []

def add_file(p: Path) -> None:
    rp = p.resolve()
    if rp in seen or not rp.is_file():
        return
    if any(part in SKIP_DIR_PARTS for part in rp.parts):
        return
    if rp.stat().st_size == 0 or rp.stat().st_size > MAX_FILE_BYTES:
        return
    seen.add(rp)
    selected.append(rp)

for p in PRIORITY_FILES:
    add_file(p)

for d in SCAN_DIRS:
    if not d.is_dir():
        continue
    for root, dirs, files in os.walk(d):
        dirs[:] = sorted(x for x in dirs if x not in SKIP_DIR_PARTS)
        for fn in sorted(files):
            if ALLOW_NAMES_RE.search(fn) or fn in ("key.txt",):
                add_file(Path(root) / fn)

# Also add recent frontier_portals.md tail (last 45KB) so latest portals are included
fp = EXP / "cartography" / "frontier_portals.md"

total_bytes = 0
manifest_lines: list[str] = []
parts: list[str] = [
    "# HOLOSPHERIC RECURSION 4M MATHEMATICAL BREAKTHROUGH CORPUS (DEC 2026)\n",
    "Curated primary T^0 bundle of the Holospheric Recursion protocol guides and recent mathematical breakthroughs.\n\n",
]

for p in selected:
    try:
        raw = p.read_text(encoding="utf-8", errors="replace")
    except OSError:
        continue
    if FORBIDDEN_RE.search(raw):
        manifest_lines.append(f"SKIP_FORBIDDEN {p}")
        continue
    chunk = f"\n\n==================== FILE: {p} ====================\n{raw}\n"
    b = len(chunk.encode("utf-8"))
    if total_bytes + b > MAX_TOTAL_BYTES:
        manifest_lines.append(f"SKIP_CAP {b} {p}")
        continue
    parts.append(chunk)
    total_bytes += b
    manifest_lines.append(f"OK {b:7d} {p}")

if fp.is_file():
    raw_fp = fp.read_text(encoding="utf-8", errors="replace")[-45_000:]
    if not FORBIDDEN_RE.search(raw_fp):
        chunk = f"\n\n==================== FILE_TAIL: {fp} ====================\n{raw_fp}\n"
        parts.append(chunk)
        total_bytes += len(chunk.encode("utf-8"))
        manifest_lines.append(f"OK_TAIL {len(chunk):7d} {fp}")

BUNDLE_PATH.write_text("".join(parts), encoding="utf-8")
MANIFEST_PATH.write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")
ok_count = sum(1 for x in manifest_lines if x.startswith("OK"))
print(f"BUNDLE_OK files={ok_count} bytes={total_bytes} (~{total_bytes//4} tok) path={BUNDLE_PATH}")
