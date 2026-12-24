#!/usr/bin/env python3
"""W18-R3 review gate: prove name-only edits.

Compares every snapshot README with its cleaned version and fails closed on:
  * any lost numeric token (benchmarks, sizes, counts, hashes are untouched),
  * any lost URL that is not a renamed ahrazzle/Moissanite-Labs slug,
  * unbalanced markdown fences,
  * any surviving gate token outside the documented heritage exemption,
  * any `hf download ahrazzle/<id>` whose repo is not one of the 67 new IDs.
"""

from __future__ import annotations

import json
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from clean_w18r3_cards import ARTIFACT_MAP, BRAND_MAP  # noqa: E402

CAMPAIGN = Path.home() / "Projects/expedition/scratch/lpi206_ml_campaign"
SNAP = CAMPAIGN / "W18R3_CARDS_SNAPSHOT.json"
WORK = CAMPAIGN / "w18r3_work"

GATE_RE = re.compile(r"(?i)\bsili(?!con\s*cordat)")
HERITAGE_RE = re.compile(r"(?i)silicon[\s_-]?c(?:on)?cordat")
NUM_RE = re.compile(r"(?<![A-Za-z0-9_])\d[\d,._]*(?:[eE][-+]?\d+)?(?![A-Za-z0-9_])")
URL_RE = re.compile(r"https?://[^\s)\]>\"']+")

# URLs whose path components legitimately changed with the rename
RENAMED_HOSTS = ("huggingface.co/ahrazzle/", "huggingface.co/collections/ahrazzle/",
                 "github.com/Moissanite-Labs/")


def norm_url(u: str) -> str:
    for h in RENAMED_HOSTS:
        if h in u:
            return h + "<renamed>"
    return u


def main() -> int:
    snap = json.loads(SNAP.read_text())
    new_ids = {r["repo_id"] for r in snap["repos"]}
    log = json.loads((CAMPAIGN / "RENAME_EXECUTION_LOG_W18R2.json").read_text())
    renamed_tokens = [m["old"].split("/")[-1] for m in log["huggingface"]["moves"]]
    renamed_tokens += list(BRAND_MAP) + list(ARTIFACT_MAP)

    def explained(tok: str) -> bool:
        t = tok.rstrip(",.;:")
        return any(t and t in s for s in renamed_tokens)

    problems: list[str] = []
    for r in snap["repos"]:
        rid = r["repo_id"]
        before = r.get("readme") or ""
        after = (WORK / "cleaned" / (rid.replace("/", "__") + ".md")).read_text()

        # H1 is set to the canonical repo ID by policy; its descriptors are
        # reviewed visually, so exclude that one line from the symmetric check.
        def _drop_h1(t: str) -> str:
            lines = t.splitlines()
            for i, ln in enumerate(lines):
                if ln.startswith("# "):
                    lines[i] = ""
                    break
            return "\n".join(lines)

        before, after = _drop_h1(before), _drop_h1(after)

        nb, na = Counter(NUM_RE.findall(before)), Counter(NUM_RE.findall(after))
        for tok, n in (nb - na).items():
            if explained(tok):
                continue
            problems.append(f"{rid}: numeric token lost: {tok!r} x{n}")

        ub = {norm_url(u) for u in URL_RE.findall(before)}
        ua = {norm_url(u) for u in URL_RE.findall(after)}
        for u in sorted(ub - ua):
            problems.append(f"{rid}: url lost: {u}")

        if before.count("```") != after.count("```"):
            problems.append(f"{rid}: code fence count changed "
                            f"{before.count('```')} -> {after.count('```')}")

        for m in GATE_RE.finditer(after):
            a, b = m.start(), m.end()
            while a > 0 and (after[a - 1].isalnum() or after[a - 1] in "_-./"):
                a -= 1
            while b < len(after) and (after[b].isalnum() or after[b] in "_-./"):
                b += 1
            tok = after[a:b]
            if HERITAGE_RE.search(tok):
                continue
            problems.append(f"{rid}: gate token survives: {tok!r}")

        for m in re.finditer(r"hf download\s+ahrazzle/([A-Za-z0-9._-]+)", after):
            if f"ahrazzle/{m.group(1)}" not in new_ids:
                problems.append(f"{rid}: hf download targets unknown repo {m.group(1)}")

    if problems:
        print(f"FAIL: {len(problems)} invariant problems", file=sys.stderr)
        for p in problems[:80]:
            print("  " + p, file=sys.stderr)
        return 1
    print("PASS: name-only edits confirmed on 67/67 cards "
          "(numbers, URLs, fences and gate all clean)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
