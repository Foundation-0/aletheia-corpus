#!/usr/bin/env python3
"""W18-R3 step 4: push cleaned README cards to the 67 ahrazzle HF repos.

Fail-closed policy:
  * only README.md is ever uploaded -- no weight, config or visibility change;
  * live README is fetched first: identical content is skipped;
  * a live README that differs from both the snapshot and the cleaned card is
    reported as CONFLICT and left untouched for manual review;
  * transient errors (rate limits, 5xx, timeouts) retry with exponential
    backoff, and the per-repo state file makes the run resumable.

Run with the project venv, e.g.
  HF_HUB_OFFLINE=0 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B \
      scratch/lpi206_ml_campaign/scripts/push_w18r3_cards.py
"""

from __future__ import annotations

import argparse
import json
import os
import time
from pathlib import Path

os.environ["HF_HUB_OFFLINE"] = "0"

from huggingface_hub import HfApi  # noqa: E402

CAMPAIGN = Path.home() / "Projects/expedition/scratch/lpi206_ml_campaign"
WORK = CAMPAIGN / "w18r3_work"
CLEANED = WORK / "cleaned"
SNAP = CAMPAIGN / "W18R3_CARDS_SNAPSHOT.json"
STATE = WORK / "push_state.json"
COMMIT_MSG = "Clean model card naming and Moissanite Labs repo links"


def with_retry(fn, what: str, attempts: int = 7):
    delay = 5.0
    for i in range(attempts):
        try:
            return fn()
        except Exception as exc:  # noqa: BLE001 - transient HF/network errors
            if i == attempts - 1:
                raise
            print(f"    retry {i + 1}/{attempts - 1} {what}: "
                  f"{type(exc).__name__}: {exc}", flush=True)
            time.sleep(delay)
            delay = min(delay * 2, 180.0)
    raise RuntimeError("unreachable")


def load_state() -> dict:
    if STATE.exists():
        return json.loads(STATE.read_text())
    return {}


def save_state(state: dict) -> None:
    tmp = STATE.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(state, indent=1, sort_keys=True) + "\n")
    tmp.replace(STATE)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--only", nargs="*", default=None,
                    help="restrict to these repo ids (full ahrazzle/... ids or suffixes)")
    ap.add_argument("--limit", type=int, default=None)
    ap.add_argument("--force", action="store_true",
                    help="push even when the live README differs from the snapshot "
                         "(only after reviewing the live-vs-staged difference)")
    args = ap.parse_args()

    snap = {r["repo_id"]: r for r in json.loads(SNAP.read_text())["repos"]}
    order = [r["repo_id"] for r in json.loads(SNAP.read_text())["repos"]]
    if args.only:
        wanted = set()
        for token in args.only:
            for rid in order:
                if rid == token or rid.split("/")[-1] == token or token in rid:
                    wanted.add(rid)
        order = [rid for rid in order if rid in wanted]
    if args.limit is not None:
        order = order[: args.limit]

    api = HfApi()
    state = load_state()
    counts = {"pushed": 0, "skipped": 0, "conflict": 0, "failed": 0, "dry": 0}

    for i, rid in enumerate(order, 1):
        meta = snap[rid]
        repo_type = meta["repo_type"]
        local = CLEANED / (rid.replace("/", "__") + ".md")
        want = local.read_text(encoding="utf-8")
        prev = state.get(rid, {})
        print(f"[{i:2d}/{len(order)}] {repo_type:7s} {rid}", flush=True)

        try:
            live_path = with_retry(
                lambda: api.hf_hub_download(repo_id=rid, filename="README.md",
                                           repo_type=repo_type),
                f"download README of {rid}",
            )
            live = Path(live_path).read_text(encoding="utf-8", errors="replace")
        except Exception as exc:  # noqa: BLE001
            live = None
            print(f"    WARN no live README ({type(exc).__name__}: {exc})", flush=True)

        if live == want:
            print("    SKIP already clean", flush=True)
            state[rid] = {"status": "skipped_already_clean"}
            save_state(state)
            counts["skipped"] += 1
            continue

        original = meta.get("readme")
        if (not args.force and live is not None and original is not None
                and live != original):
            print("    CONFLICT live README changed since snapshot -- left untouched",
                  flush=True)
            state[rid] = {"status": "conflict_live_changed"}
            save_state(state)
            counts["conflict"] += 1
            continue

        if args.dry_run:
            print("    DRY would push", flush=True)
            counts["dry"] += 1
            continue

        try:
            with_retry(
                lambda: api.upload_file(
                    repo_id=rid,
                    repo_type=repo_type,
                    path_or_fileobj=str(local),
                    path_in_repo="README.md",
                    commit_message=COMMIT_MSG,
                ),
                f"upload README of {rid}",
            )
        except Exception as exc:  # noqa: BLE001
            print(f"    FAIL {type(exc).__name__}: {exc}", flush=True)
            state[rid] = {"status": "failed", "error": f"{type(exc).__name__}: {exc}"}
            save_state(state)
            counts["failed"] += 1
            continue

        print("    PUSHED", flush=True)
        state[rid] = {"status": "pushed", "at": time.strftime(
            "%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
        save_state(state)
        counts["pushed"] += 1

    print("\nSUMMARY", json.dumps(counts, sort_keys=True), flush=True)
    return 1 if counts["failed"] or counts["conflict"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
