#!/usr/bin/env python3
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

REPO = "Moissanite-Labs/siliquant"
PR_NUM = 177
EXPECTED_SHA = "2a8a58b6a0d366993287b0462351a6bdb37d2cea"
SNAP_DIR = Path.home() / ".cache" / "aletheia-snaps" / "sq177_audit"

def run_gh(args):
    p = subprocess.run(["gh"] + args, capture_output=True, check=True)
    return p.stdout

def git_blob_sha(data: bytes) -> str:
    header = f"blob {len(data)}\0".encode("utf-8")
    return hashlib.sha1(header + data).hexdigest()

def main():
    if SNAP_DIR.exists():
        subprocess.run(["chmod", "-R", "u+w", str(SNAP_DIR)], check=True)
        shutil.rmtree(SNAP_DIR)
    SNAP_DIR.mkdir(parents=True, exist_ok=True)

    pr_meta = json.loads(run_gh([
        "pr", "view", str(PR_NUM), "--repo", REPO,
        "--json", "number,title,state,isDraft,mergeable,headRefName,headRefOid,baseRefName,body"
    ]))
    if pr_meta["headRefOid"] != EXPECTED_SHA:
        raise RuntimeError(f"HEAD SHA mismatch: {pr_meta['headRefOid']} != {EXPECTED_SHA}")

    pr_files = json.loads(run_gh([
        "api", "--paginate", f"repos/{REPO}/pulls/{PR_NUM}/files"
    ]))

    manifest = []
    total_bytes = 0
    for f in pr_files:
        path = f["filename"]
        expected_blob_sha = f["sha"]
        status = f["status"]
        if status != "added":
            raise RuntimeError(f"Non-added file found: {path} ({status})")
        raw = run_gh([
            "api",
            "-H", "Accept: application/vnd.github.raw+json",
            f"repos/{REPO}/contents/{path}?ref={EXPECTED_SHA}"
        ])
        actual_blob_sha = git_blob_sha(raw)
        if actual_blob_sha != expected_blob_sha:
            raise RuntimeError(f"Blob SHA mismatch for {path}: {actual_blob_sha} != {expected_blob_sha}")
        dest = SNAP_DIR / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        total_bytes += len(raw)
        manifest.append({
            "path": path,
            "bytes": len(raw),
            "git_blob_sha": actual_blob_sha,
            "sha256": hashlib.sha256(raw).hexdigest(),
        })

    pr_body_md = (
        f"# PR #{pr_meta['number']}: {pr_meta['title']}\n\n"
        f"- **Head Commit:** `{pr_meta['headRefOid']}` (`{pr_meta['headRefName']}` -> `{pr_meta['baseRefName']}`)\n"
        f"- **State:** `{pr_meta['state']}` (`isDraft={str(pr_meta['isDraft']).lower()}`, `mergeable={pr_meta['mergeable']}`)\n\n"
        f"{pr_meta['body']}\n"
    )
    (SNAP_DIR / "PR_177_BODY.md").write_text(pr_body_md, encoding="utf-8")
    total_bytes += len(pr_body_md.encode("utf-8"))

    print(json.dumps({
        "snap_dir": str(SNAP_DIR),
        "head_sha": EXPECTED_SHA,
        "pr_file_count": len(manifest),
        "total_snap_files": len(manifest) + 1,
        "total_bytes": total_bytes,
        "files": manifest,
    }, indent=2))

if __name__ == "__main__":
    main()
