#!/usr/bin/env python3
"""Independent structural and semantic scanner for constantterm/gln Challenge.lean."""

import json
import re
import sys
from collections import Counter
from pathlib import Path

RAW_DIR = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw"
)
CHALLENGE = RAW_DIR / "mit_gln_challenge.lean"
COMPARATOR = RAW_DIR / "mit_gln_comparator.json"


def main() -> int:
    text = CHALLENGE.read_text(encoding="utf-8")
    lines = text.splitlines()
    comp = json.loads(COMPARATOR.read_text(encoding="utf-8"))

    print(f"Challenge lines: {len(lines)}, bytes: {len(text.encode('utf-8'))}")
    print(f"Comparator keys: {list(comp.keys())}")
    print(f"Comparator challenge_module: {comp.get('challenge_module')}")
    print(f"Comparator solution_module: {comp.get('solution_module')}")
    print(f"Comparator permitted_axioms: {comp.get('permitted_axioms')}")
    print(f"Comparator theorem count: {len(comp.get('theorem_names', []))}")

    # Check for suspicious keywords across entire Challenge.lean
    patterns = {
        "axiom": re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b"),
        "opaque": re.compile(r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*opaque\b"),
        "implemented_by": re.compile(r"implemented_by"),
        "extern": re.compile(r"@\[.*extern"),
        "elab_or_macro": re.compile(r"^\s*(?:elab|macro|syntax)\b"),
        "RiemannHypothesis_def": re.compile(r"\bdef\s+RiemannHypothesis\b|\babbrev\s+RiemannHypothesis\b|\btheorem\s+RiemannHypothesis\b"),
        "RiemannHypothesis_ref": re.compile(r"RiemannHypothesis"),
        "riemannZeta_ref": re.compile(r"riemannZeta"),
        "new_file": re.compile(r"^\s*new_file\b"),
        "sorry": re.compile(r"\bsorry\b"),
        "admit": re.compile(r"\badmit\b"),
        "import": re.compile(r"^\s*import\b"),
        "attribute_neg_inst": re.compile(r"attribute\s+\[-instance\]"),
        "unsafe": re.compile(r"\bunsafe\b"),
    }

    hits = {k: [] for k in patterns}
    for idx, line in enumerate(lines, 1):
        for k, pat in patterns.items():
            if pat.search(line):
                hits[k].append((idx, line.strip()[:140]))

    print("\n=== KEYWORD SCAN ===")
    for k, v in hits.items():
        print(f"{k}: {len(v)} hits")
        for idx, snippet in v[:15]:
            print(f"  L{idx}: {snippet}")
        if len(v) > 15:
            print(f"  ... ({len(v) - 15} more)")

    # Count namespaces and top-level sections
    ns_counts = Counter()
    ns_first = {}
    for idx, line in enumerate(lines, 1):
        m = re.match(r"^\s*namespace\s+([A-Za-z0-9_.'₀₁₂₃₄₅₆₇₈₉]+)", line)
        if m:
            ns = m.group(1)
            ns_counts[ns] += 1
            if ns not in ns_first:
                ns_first[ns] = idx

    print(f"\n=== NAMESPACES ({len(ns_counts)} distinct) ===")
    for ns, idx in sorted(ns_first.items(), key=lambda kv: kv[1]):
        print(f"  L{idx:5d}: {ns} (x{ns_counts[ns]})")

    # Find all declarations in Results and GaussianFoundations
    print("\n=== DECLARATIONS IN GaussianFoundations & Results ===")
    cur_ns = []
    for idx, line in enumerate(lines, 1):
        m_ns = re.match(r"^\s*namespace\s+(\S+)", line)
        if m_ns:
            cur_ns.append(m_ns.group(1))
        m_end = re.match(r"^\s*end\s+(\S+)", line)
        if m_end and cur_ns and cur_ns[-1] == m_end.group(1):
            cur_ns.pop()
        if any(x.startswith("GaussianFoundations") or x == "Results" for x in cur_ns):
            if re.match(r"^\s*(?:noncomputable\s+)?(?:def|abbrev|structure|class|inductive|theorem|lemma)\s+", line):
                print(f"  L{idx:5d} [{'.'.join(cur_ns)}]: {line.strip()[:120]}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
