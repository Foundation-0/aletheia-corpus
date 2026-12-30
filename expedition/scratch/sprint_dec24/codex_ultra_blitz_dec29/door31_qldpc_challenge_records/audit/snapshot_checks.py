"""Bind every audited code blob to the file list of the corresponding PR."""

import csv
import hashlib
import json
import subprocess
import sys
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ValueError(why)


for tag in ["", "refresh", "mid", *sys.argv[1:]]:
    folder = Path("audit") / tag
    opened = json.loads((folder / "open.json").read_bytes())
    check(len(opened) < 1000, "open PR query may be truncated")
    pending = set()
    for change in opened:
        pr = folder / f"pr-{change['number']}"
        items = json.loads((pr / "files.json").read_bytes())
        check(len(items) < 100, "file list may be truncated")
        for info in items:
            path = Path(info["filename"])
            if (
                path.parent != Path("codes")
                or path.suffix != ".json"
                or info["status"] == "removed"
            ):
                continue
            data = (pr / path.name).read_bytes()
            git_hash = hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data
            ).hexdigest()
            check(git_hash == info["sha"], pr / path.name)
            pending.add((pr.name, path.stem))
    rows = list(csv.DictReader((folder / "pending.csv").read_text().splitlines()))
    check(pending == {(a["source"], a["slug"]) for a in rows}, "incomplete PR table")
    head = (folder / "head.txt" if tag else folder / "pin.txt").read_text().strip()
    paths = (
        subprocess.check_output(
            ["git", "-C", "official", "ls-tree", "-r", "--name-only", head, "codes/"]
        )
        .decode()
        .splitlines()
    )
    board = list(csv.DictReader((folder / "board.csv").read_text().splitlines()))
    check(
        {Path(p).stem for p in paths if p.endswith(".json")}
        == {a["slug"] for a in board},
        "incomplete board",
    )
    d = json.loads((folder / "comparison.json").read_bytes())
    check(
        all(
            not row["open"] and row["new"]["k"] > row["side_by_side_all"][0]
            for row in d["results"]
        ),
        "challenges",
    )
    print(
        folder,
        head,
        len(board),
        "board documents,",
        len(opened),
        "open PRs,",
        len(pending),
        "pending blobs, all matched",
    )
