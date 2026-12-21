#!/usr/bin/env python3
"""W18-R3 step 1: fetch live README + file inventory for all 67 ahrazzle HF repos.

Fail-closed: every repo in the W18-R2 rename log must resolve, and every
README must be downloadable; otherwise the script exits non-zero.
"""

from __future__ import annotations

import json
import os
import sys
import time
from pathlib import Path

from huggingface_hub import HfApi

CAMPAIGN = Path.home() / "Projects/expedition/scratch/lpi206_ml_campaign"
RENAME_LOG = CAMPAIGN / "RENAME_EXECUTION_LOG_W18R2.json"
OUT_JSON = CAMPAIGN / "W18R3_CARDS_SNAPSHOT.json"

os.environ["HF_HUB_OFFLINE"] = "0"


def main() -> int:
    log = json.loads(RENAME_LOG.read_text())
    moves = log["huggingface"]["moves"]
    api = HfApi()

    out = {"fetched_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "repos": []}
    failures = []
    for i, m in enumerate(moves, 1):
        repo_id, repo_type = m["new"], m["repo_type"]
        entry = {
            "repo_id": repo_id,
            "repo_type": repo_type,
            "upstream": m.get("upstream"),
            "old_name": m["old"],
        }
        try:
            if repo_type == "model":
                info = api.model_info(repo_id, files_metadata=True)
            elif repo_type == "dataset":
                info = api.dataset_info(repo_id, files_metadata=True)
            else:
                info = api.space_info(repo_id, files_metadata=True)
            siblings = [
                {"name": s.rfilename, "size": s.size} for s in (info.siblings or [])
            ]
            entry["siblings"] = siblings
            entry["total_bytes"] = sum(s["size"] or 0 for s in siblings)
            entry["license"] = getattr(info, "card_data", None) and (
                info.card_data.get("license") if isinstance(info.card_data, dict)
                else getattr(info.card_data, "license", None)
            )
            entry["pipeline_tag"] = getattr(info, "pipeline_tag", None)
            entry["library_name"] = getattr(info, "library_name", None)
            entry["sha"] = getattr(info, "sha", None)
            entry["last_modified"] = str(getattr(info, "lastModified", None))
        except Exception as exc:  # noqa: BLE001
            failures.append(f"{repo_id}: info failed: {type(exc).__name__}: {exc}")
            entry["error"] = f"{type(exc).__name__}: {exc}"
            out["repos"].append(entry)
            continue

        try:
            readme_path = api.hf_hub_download(
                repo_id=repo_id, filename="README.md", repo_type=repo_type
            )
            entry["readme"] = Path(readme_path).read_text(encoding="utf-8", errors="replace")
        except Exception as exc:  # noqa: BLE001
            failures.append(f"{repo_id}: README failed: {type(exc).__name__}: {exc}")
            entry["readme_error"] = f"{type(exc).__name__}: {exc}"

        out["repos"].append(entry)
        print(f"[{i:2d}/67] {repo_type:7s} {repo_id} "
              f"files={len(entry.get('siblings', []))} "
              f"GB={entry.get('total_bytes', 0)/1e9:.3f}", flush=True)

    OUT_JSON.write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n")
    print(f"\nsnapshot: {OUT_JSON}")
    if failures:
        print(f"FAIL-CLOSED: {len(failures)} failures", file=sys.stderr)
        for f in failures:
            print("  " + f, file=sys.stderr)
        return 1
    print(f"OK: {len(out['repos'])}/67 repos fetched with README")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
