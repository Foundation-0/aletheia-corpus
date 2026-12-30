#!/usr/bin/env python3
"""Pre-portal prior-work dedup gate (SOP-26 Option A).

Checks incoming portal terms (repo slugs, URLs, authors, keywords) against
all disk-backed cartography ledgers, archives, crystals, and local publish
clones BEFORE a portal can be labeled 'new' after context compaction.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from pathlib import Path


DEFAULT_ROOT = Path(os.environ.get("ALETHEIA_EXPEDITION_ROOT", Path.home() / "Projects" / "expedition"))
MAX_HITS_PER_FILE = 3
MAX_FILES_REPORTED = 20


def normalize_terms(raw_terms: list[str]) -> list[str]:
    terms: list[str] = []
    for raw in raw_terms:
        cleaned = raw.strip()
        if not cleaned:
            continue
        cleaned = re.sub(r"^https?://(www\.)?github\.com/", "", cleaned).strip("/")
        if cleaned and cleaned.lower() not in {t.lower() for t in terms}:
            terms.append(cleaned)
        if "/" in cleaned:
            repo_part = cleaned.split("/", 1)[1].split("/", 1)[0]
            if len(repo_part) >= 4 and repo_part.lower() not in {t.lower() for t in terms}:
                terms.append(repo_part)
    return terms


def collect_cartography_files(root: Path) -> list[Path]:
    carto = root / "cartography"
    if not carto.is_dir():
        return []
    files: list[Path] = []
    for p in sorted(carto.rglob("*")):
        if p.is_file() and p.suffix.lower() in {".md", ".json", ".jsonl", ".txt"}:
            if p.stat().st_size <= 25 * 1024 * 1024:
                files.append(p)
    return files


def scan_prior_work(root: Path, terms: list[str]) -> dict[str, object]:
    if not terms:
        raise ValueError("at least one non-empty term is required")
    pattern = re.compile("|".join(re.escape(t) for t in terms), re.IGNORECASE)
    carto_hits: list[dict[str, object]] = []
    total_line_hits = 0

    for path in collect_cartography_files(root):
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        if not pattern.search(text):
            continue
        matched_lines: list[dict[str, object]] = []
        for idx, line in enumerate(text.splitlines(), start=1):
            if pattern.search(line):
                total_line_hits += 1
                if len(matched_lines) < MAX_HITS_PER_FILE:
                    matched_lines.append({"line": idx, "snippet": line.strip()[:140]})
        if matched_lines:
            rel = str(path.relative_to(root))
            carto_hits.append({"file": rel, "sample_hits": matched_lines})

    publish_dir = root / "publish"
    publish_hits: list[str] = []
    if publish_dir.is_dir():
        for entry in sorted(publish_dir.iterdir()):
            if pattern.search(entry.name):
                publish_hits.append(entry.name)

    verdict = "ALREADY_WORKED_PRIOR_PORTAL" if (carto_hits or publish_hits) else "NO_PRIOR_LOCAL_HIT"
    return {
        "verdict": verdict,
        "terms": terms,
        "cartography_file_hits": len(carto_hits),
        "total_line_hits": total_line_hits,
        "publish_dir_hits": publish_hits[:MAX_FILES_REPORTED],
        "files": carto_hits[:MAX_FILES_REPORTED],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pre-portal prior-work dedup check (SOP-26).")
    parser.add_argument("terms", nargs="+", help="Repo slugs, URLs, authors, or keywords to check.")
    parser.add_argument("--root", type=Path, default=DEFAULT_ROOT, help="Expedition workspace root.")
    parser.add_argument("--json", action="store_true", help="Emit JSON output.")
    args = parser.parse_args(argv)

    terms = normalize_terms(args.terms)
    result = scan_prior_work(args.root, terms)
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print(f"VERDICT: {result['verdict']} (files={result['cartography_file_hits']}, lines={result['total_line_hits']}, publish={len(result['publish_dir_hits'])})")
        for item in result["files"]:
            first = item["sample_hits"][0]
            print(f"  - {item['file']}:L{first['line']} | {first['snippet']}")
        for pub in result["publish_dir_hits"]:
            print(f"  - publish/{pub}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
