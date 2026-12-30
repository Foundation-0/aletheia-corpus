#!/usr/bin/env python3
"""Check every `sorry` in Challenge.lean against comparator.json theorem_names."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque)\s+([^\s:({\[<]+)"
)
NS_RE = re.compile(r"^namespace\s+([^\s]+)")
END_RE = re.compile(r"^end(?:\s+([^\s]+))?\s*$")
NEW_FILE_RE = re.compile(r"^new_file(?:\s+([^\s]+))?\s*$")
SORRY_WORD_RE = re.compile(r"\bsorry\b")


def parse_challenge_sorries(path: Path) -> list[dict[str, object]]:
    lines = path.read_text(encoding="utf-8").splitlines()
    ns_stack: list[list[str]] = []
    cur_kind = "<top>"
    cur_name = "<top>"
    cur_fq = "<top>"
    cur_line = 0
    hits: list[dict[str, object]] = []
    in_block_comment = False

    for idx, raw in enumerate(lines, 1):
        line = raw
        if in_block_comment:
            if "-/" in line:
                in_block_comment = False
            continue
        stripped = line.strip()
        if stripped.startswith("/-"):
            if "-/" not in stripped[2:]:
                in_block_comment = True
            continue
        code = line.split("--", 1)[0]
        s = code.strip()
        if not s:
            continue

        m_nf = NEW_FILE_RE.match(s)
        if m_nf:
            ns_stack.clear()
            cur_kind = "<new_file>"
            cur_name = "<new_file>"
            cur_fq = "<new_file>"
            cur_line = idx
            continue

        m_ns = NS_RE.match(s)
        if m_ns:
            parts = m_ns.group(1).split(".")
            ns_stack.append(parts)
            continue

        m_end = END_RE.match(s)
        if m_end:
            target = m_end.group(1)
            if target is not None and ns_stack:
                tparts = target.split(".")
                if ns_stack[-1] == tparts:
                    ns_stack.pop()
                else:
                    # pop matching suffix if multi-segment
                    flat = [p for seg in ns_stack for p in seg]
                    if len(flat) >= len(tparts) and flat[-len(tparts) :] == tparts:
                        rem = len(tparts)
                        while rem > 0 and ns_stack:
                            if len(ns_stack[-1]) <= rem:
                                rem -= len(ns_stack[-1])
                                ns_stack.pop()
                            else:
                                ns_stack[-1] = ns_stack[-1][:-rem]
                                rem = 0
            continue

        m_d = DECL_RE.match(s)
        if m_d:
            cur_kind = m_d.group(1)
            cur_name = m_d.group(2)
            cur_line = idx
            prefix = ".".join(p for seg in ns_stack for p in seg)
            if cur_name.startswith("_root_."):
                cur_fq = cur_name[len("_root_.") :]
            elif prefix:
                cur_fq = f"{prefix}.{cur_name}"
            else:
                cur_fq = cur_name

        if SORRY_WORD_RE.search(code):
            hits.append(
                {
                    "sorry_line": idx,
                    "decl_line": cur_line,
                    "kind": cur_kind,
                    "name": cur_name,
                    "fq": cur_fq,
                    "snippet": s[:140],
                }
            )
    return hits


def main() -> int:
    base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw")
    ch_path = base / "mit_gln_challenge.lean"
    cmp_path = base / "mit_gln_comparator.json"
    if not ch_path.exists() or not cmp_path.exists():
        print("ERROR: missing raw files", file=sys.stderr)
        return 2

    cmp_data = json.loads(cmp_path.read_text(encoding="utf-8"))
    thm_set = set(cmp_data["theorem_names"])
    hits = parse_challenge_sorries(ch_path)

    by_kind: dict[str, int] = {}
    in_cmp = 0
    not_in_cmp: list[dict[str, object]] = []
    for h in hits:
        k = str(h["kind"])
        by_kind[k] = by_kind.get(k, 0) + 1
        fq = str(h["fq"])
        if fq in thm_set:
            in_cmp += 1
        else:
            not_in_cmp.append(h)

    print(f"Total sorry occurrences: {len(hits)}")
    print(f"Comparator theorem_names: {len(thm_set)}")
    print(f"Exact fq match in comparator.json: {in_cmp}")
    print(f"By decl kind: {json.dumps(by_kind, sort_keys=True)}")
    print(f"Not exact-matched in comparator.json: {len(not_in_cmp)}")
    non_thm = [h for h in not_in_cmp if h["kind"] not in ("theorem", "lemma")]
    print(f"  of which non-theorem/lemma kind: {len(non_thm)}")
    for item in non_thm[:25]:
        print(f"  NON-THM L{item['sorry_line']} ({item['kind']} {item['fq']} @L{item['decl_line']}): {item['snippet']}")
    thm_unmatched = [h for h in not_in_cmp if h["kind"] in ("theorem", "lemma")]
    print(f"  of which theorem/lemma not matched: {len(thm_unmatched)}")
    for item in thm_unmatched[:20]:
        print(f"  THM-UNM L{item['sorry_line']} ({item['kind']} {item['fq']} @L{item['decl_line']}): {item['snippet']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
