#!/usr/bin/env python3
"""Build a zero-skim structural outline of all 224 pages of Craig's LPI-256 monograph."""
from __future__ import annotations

import pathlib
import re

BASE = pathlib.Path.home() / "Projects" / "expedition" / "scratch" / "lpi256_chiral_lattice_gauge"
SRC = BASE / "paper_text.txt"
OUT = BASE / "STRUCTURAL_INDEX_224P.md"

lines = SRC.read_text(encoding="utf-8", errors="replace").splitlines()
total_lines = len(lines)

# Detect form-feed page breaks and headings / theorem environments / appendices / numeric tables
heading_re = re.compile(
    r"^\s*(?:"
    r"(?:Appendix\s+[A-Z]|Section\s+\d+|Chapter\s+\d+|Supplement\w*)"
    r"|(?:[A-Z]\.\d+(?:\.\d+)?\s+[A-Z])"
    r"|(?:\d+(?:\.\d+){0,2}\s+[A-Z][A-Za-z0-9 ,\-/:()]{3,})"
    r"|(?:Theorem|Lemma|Proposition|Corollary|Conjecture|Definition|Remark|Claim)\s+[A-Z0-9.]+"
    r"|(?:Abstract|Introduction|Conclusion|Discussion|Acknowledgments|References|Contents)"
    r")\b"
)
num_row_re = re.compile(r"^\s*(?:[-−]?\d*\.?\d+(?:[eE][-−+]?\d+)?\s+){4,}")

headings: list[tuple[int, str]] = []
num_table_lines: list[int] = []
for idx, raw in enumerate(lines, 1):
    s = raw.strip()
    if not s:
        continue
    if num_row_re.match(s):
        num_table_lines.append(idx)
        continue
    if len(s) <= 130 and heading_re.match(s):
        headings.append((idx, s))

# Compress numeric-table line runs
runs: list[tuple[int, int]] = []
for ln in num_table_lines:
    if not runs or ln > runs[-1][1] + 5:
        runs.append((ln, ln))
    else:
        runs[-1] = (runs[-1][0], ln)
table_runs = [(a, b) for a, b in runs if b - a >= 10]

# Extract equation tags like (S186) or (12)
eq_tags = sorted(set(re.findall(r"\(S\d+[a-z]?\)", "\n".join(lines))), key=lambda t: (int(re.findall(r"\d+", t)[0]), t))

out_lines = [
    "# Structural Index of Craig 224-Page Monograph (`paper_text.txt`)",
    "",
    f"- Total lines: `{total_lines}`",
    f"- Matched headings / theorem markers: `{len(headings)}`",
    f"- Distinct `(S*)` supplemental equation tags: `{len(eq_tags)}` (`{eq_tags[0] if eq_tags else 'none'}` .. `{eq_tags[-1] if eq_tags else 'none'}`)",
    f"- Numeric data-table blocks (>=10 rows): `{len(table_runs)}` (`{sum(b - a + 1 for a, b in table_runs)}` lines total)",
    "",
    "## Numeric Data-Table Ranges (Raw Coefficient Tables)",
]
for a, b in table_runs[:40]:
    out_lines.append(f"- Lines `{a}..{b}` (`{b - a + 1}` lines)")

out_lines.append("")
out_lines.append("## Headings, Sections, Appendices & Theorems (Exact Line Numbers)")
for idx, h in headings[:400]:
    out_lines.append(f"- L{idx}: {h}")

OUT.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
print(f"INDEXED total={total_lines} headings={len(headings)} s_eqs={len(eq_tags)} table_runs={len(table_runs)}")
