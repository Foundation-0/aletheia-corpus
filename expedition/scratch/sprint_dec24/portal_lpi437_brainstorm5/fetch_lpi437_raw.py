#!/usr/bin/env python3
"""Lossless T0 raw harvester for LPI-437 (5 org brainstorming issues)."""
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

TARGETS = [
    ("siliconcordat", "loom", 15),
    ("Moissanite-Labs", "train", 8),
    ("Moissanite-Labs", "kernels", 113),
    ("Foundation-0", "math0", 522),
    ("Foundation-0", "math0", 523),
]

OUT_DIR = Path(sys.argv[1])
RAW_DIR = OUT_DIR / "raw"
RAW_DIR.mkdir(parents=True, exist_ok=True)

URL_RE = re.compile(r"https?://[^\s\)\]>\"'`]+")
REF_RE = re.compile(r"(?:[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+)?#[0-9]+")


def gh_json(endpoint: str):
    proc = subprocess.run(
        ["gh", "api", "--paginate", endpoint],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return {"error": proc.stderr.strip()[:240], "returncode": proc.returncode}
    txt = proc.stdout.strip()
    if not txt:
        return []
    try:
        return json.loads(txt)
    except json.JSONDecodeError:
        # --paginate may concatenate JSON arrays
        merged = []
        dec = json.JSONDecoder()
        idx = 0
        while idx < len(txt):
            while idx < len(txt) and txt[idx].isspace():
                idx += 1
            if idx >= len(txt):
                break
            obj, end = dec.raw_decode(txt, idx)
            if isinstance(obj, list):
                merged.extend(obj)
            else:
                merged.append(obj)
            idx = end
        return merged


manifest = []
for owner, repo, num in TARGETS:
    slug = f"{owner.lower()}_{repo.lower()}_{num}"
    issue = gh_json(f"repos/{owner}/{repo}/issues/{num}")
    comments = gh_json(f"repos/{owner}/{repo}/issues/{num}/comments?per_page=100")
    if not isinstance(comments, list):
        comments = []
    record = {
        "owner": owner,
        "repo": repo,
        "number": num,
        "issue": issue,
        "comments": comments,
    }
    raw_json = json.dumps(record, indent=2, sort_keys=True) + "\n"
    json_path = RAW_DIR / f"{slug}.json"
    json_path.write_text(raw_json, encoding="utf-8")

    title = issue.get("title", "<ERR>") if isinstance(issue, dict) else "<ERR>"
    state = issue.get("state", "?") if isinstance(issue, dict) else "?"
    user = (issue.get("user") or {}).get("login", "?") if isinstance(issue, dict) else "?"
    body = (issue.get("body") or "") if isinstance(issue, dict) else ""
    is_pr = isinstance(issue, dict) and ("pull_request" in issue)

    md_lines = [
        f"# {owner}/{repo}#{num}: {title}",
        f"- State: {state} | Author: {user} | IsPR: {is_pr} | Comments: {len(comments)}",
        "",
        "## Issue Body",
        body,
        "",
    ]
    for idx_c, c in enumerate(comments, 1):
        c_user = (c.get("user") or {}).get("login", "?") if isinstance(c, dict) else "?"
        c_ts = c.get("created_at", "?") if isinstance(c, dict) else "?"
        c_body = (c.get("body") or "") if isinstance(c, dict) else ""
        md_lines.extend([
            f"## Comment {idx_c} ({c_user}, {c_ts})",
            c_body,
            "",
        ])
    md_text = "\n".join(md_lines)
    md_path = RAW_DIR / f"{slug}.md"
    md_path.write_text(md_text, encoding="utf-8")

    urls = sorted(set(URL_RE.findall(md_text)))
    refs = sorted(set(REF_RE.findall(md_text)))
    sha = hashlib.sha256(md_text.encode("utf-8")).hexdigest()
    manifest.append({
        "target": f"{owner}/{repo}#{num}",
        "title": title,
        "state": state,
        "author": user,
        "is_pr": is_pr,
        "comments": len(comments),
        "bytes": len(md_text.encode("utf-8")),
        "lines": len(md_text.splitlines()),
        "urls_count": len(urls),
        "refs_count": len(refs),
        "urls": urls[:25],
        "refs": refs[:25],
        "md_file": f"raw/{slug}.md",
        "sha256": sha,
    })

manifest_path = OUT_DIR / "RAW_MANIFEST.json"
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

for row in manifest:
    print(
        f"{row['target']} | {row['state']} | pr={row['is_pr']} | "
        f"c={row['comments']} | {row['bytes']}B/{row['lines']}L | "
        f"sha={row['sha256'][:12]} | {row['title']}"
    )
