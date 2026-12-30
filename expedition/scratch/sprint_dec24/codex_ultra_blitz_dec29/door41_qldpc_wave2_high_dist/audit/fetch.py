import datetime, json, subprocess, os, sys
from pathlib import Path
from board import row, save

dir = Path("audit") / sys.argv[1]
dir.mkdir(exist_ok=True)


def run(*a):
    return subprocess.check_output(a, text=True).strip()


def git(*a):
    return run("git", "-C", "official", *a)


def savefile(name, s):
    (dir / name).write_text(s + "\n")


repo = os.environ["repo"]


def prs():
    return json.loads(
        run(
            "gh",
            "pr",
            "list",
            "--repo",
            repo,
            "--state",
            "open",
            "--limit",
            "1000",
            "--json",
            "number,title,headRefOid,url,body,updatedAt",
        )
    )


def states():
    return [
        json.loads(
            run(
                "gh",
                "pr",
                "view",
                str(i),
                "--repo",
                repo,
                "--json",
                "number,state,headRefOid,mergeCommit,url",
            )
        )
        for i in (19060, 19061, 19062, 19063, 19064, 19066)
    ]


while True:
    p = prs()
    git(
        "fetch",
        "-q",
        "--no-tags",
        "origin",
        "+refs/heads/main:refs/remotes/origin/main",
        *[f"+refs/pull/{r['number']}/head:refs/heads/audit-{r['number']}" for r in p],
    )
    head = git("rev-parse", "origin/main")
    if any(git("rev-parse", f"audit-{r['number']}") != r["headRefOid"] for r in p):
        continue
    if [(a["number"], a["headRefOid"]) for a in p] != [
        (a["number"], a["headRefOid"]) for a in prs()
    ]:
        continue
    if head == run("gh", "api", f"repos/{repo}/commits/main", "--jq", ".sha"):
        break
print(head, len(p), flush=True)
savefile("time.txt", datetime.datetime.now(datetime.UTC).isoformat())
savefile("head.txt", head)
savefile("open.json", json.dumps(p, indent=1))
savefile("wave1.json", json.dumps(states(), indent=1))
pending = []
for pr in p:
    rev = pr["headRefOid"]
    base = git("merge-base", rev, head)
    files = git("diff", "--name-status", "--no-renames", base, rev)
    folder = dir / ("pr-" + str(pr["number"]))
    folder.mkdir(exist_ok=True)
    savefile(folder.name + "/files.tsv", files)
    for f in files.splitlines():
        a, b = f.split("\t")[:2]
        if a == "D" or not (b.startswith("codes/") and b.endswith(".json")):
            continue
        q = folder / Path(b).name
        q.write_bytes(
            subprocess.check_output(["git", "-C", "official", "show", rev + ":" + b])
        )
        pending.append(row(q, folder.name))
        print(folder.name, q.name, flush=True)
save(pending, dir / "pending.csv")
if sys.argv[1] == "initial":
    git("switch", "-qd", head)
    git("update-ref", "refs/remotes/pin/main", head)
    save(
        (row(p, head[:12]) for p in sorted(Path("official/codes").glob("*.json"))),
        dir / "board.csv",
    )
else:
    import csv

    old = Path("audit/initial")
    start = (old / "head.txt").read_text().strip()
    diff = git("diff", "--name-status", "--no-renames", start, head)
    savefile("changes.tsv", diff)
    board = {x[1]: x for x in list(csv.reader(open(old / "board.csv")))[1:]}
    for line in diff.splitlines():
        a, b = line.split("\t")[:2]
        if not (b.startswith("codes/") and b.endswith(".json")):
            continue
        if a == "D":
            del board[Path(b).stem]
        else:
            q = dir / b
            q.parent.mkdir(exist_ok=True)
            q.write_bytes(
                subprocess.check_output(
                    ["git", "-C", "official", "show", head + ":" + b]
                )
            )
            board[q.stem] = row(q, head[:12])
    save(board.values(), dir / "board.csv")
