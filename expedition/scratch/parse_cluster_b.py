#!/usr/bin/env python3
"""Read-only parser for Cluster B excavation JSON dumps."""
from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any


def load_json_after_header(path: Path) -> Any:
    raw = path.read_text(encoding="utf-8", errors="replace")
    # Find the JSON start ('{' or '[')
    idx_obj = raw.find("{")
    idx_arr = raw.find("[")
    starts = [i for i in (idx_obj, idx_arr) if i >= 0]
    if not starts:
        raise ValueError(f"No JSON found in {path}")
    start = min(starts)
    # Strip trailing gh hint lines if any
    chunk = raw[start:]
    decoder = json.JSONDecoder()
    obj, _ = decoder.raw_decode(chunk)
    return obj


def summarize_pr_view(label: str, path: Path) -> None:
    data = load_json_after_header(path)
    print(f"=== PR VIEW: {label} ===")
    for k in (
        "number", "title", "state", "isDraft", "headRefName", "headRefOid",
        "baseRefName", "mergeable", "mergeStateStatus", "additions",
        "deletions", "changedFiles", "createdAt", "updatedAt", "mergedAt", "url"
    ):
        print(f"  {k}: {data.get(k)}")
    author = data.get("author") or {}
    print(f"  author: {author.get('login')} ({author.get('name')})")
    files = data.get("files") or []
    print(f"  files ({len(files)}):")
    for f in files:
        print(f"    - {f.get('path')} [{f.get('changeType')}] +{f.get('additions')}/-{f.get('deletions')}")
    checks = data.get("statusCheckRollup") or []
    print(f"  statusCheckRollup ({len(checks)}):")
    for c in checks:
        wf = c.get("workflowName") or c.get("context") or ""
        name = c.get("name") or c.get("context") or ""
        st = c.get("status") or c.get("state") or ""
        conc = c.get("conclusion") or ""
        print(f"    - [{wf}] {name}: status={st} conclusion={conc}")


def summarize_files_api(label: str, path: Path) -> None:
    data = load_json_after_header(path)
    print(f"=== FILES API: {label} ({len(data)} files) ===")
    for f in data:
        fn = f.get("filename")
        st = f.get("status")
        add = f.get("additions")
        dele = f.get("deletions")
        patch = f.get("patch") or ""
        print(f"  - {fn} ({st}, +{add}/-{dele}, patch_chars={len(patch)})")


def summarize_search_prs(path: Path) -> None:
    data = load_json_after_header(path)
    print(f"=== ZERO-ASKA PR SEARCH ({len(data)} PRs) ===")
    for pr in data:
        repo = (pr.get("repository") or {}).get("nameWithOwner")
        print(
            f"  - {repo}#{pr.get('number')} [{pr.get('state')} draft={pr.get('isDraft')}] "
            f"{pr.get('createdAt')} :: {pr.get('title')}"
        )


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        print("Usage: parse_cluster_b.py <steps_dir>")
        return 2
    steps = Path(argv[1])
    summarize_pr_view("math0#77", steps / "13" / "output.txt")
    summarize_pr_view("aletheia#145", steps / "14" / "output.txt")
    summarize_pr_view("cave-expedition#38", steps / "15" / "output.txt")
    summarize_files_api("math0#77", steps / "23" / "output.txt")
    summarize_files_api("aletheia#145", steps / "24" / "output.txt")
    summarize_files_api("cave-expedition#38", steps / "25" / "output.txt")
    summarize_search_prs(steps / "26" / "output.txt")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
