#!/usr/bin/env python3
"""Pin the full qLDPC Challenge board, then compare candidate submissions.

Use Python from the challenge environment (NumPy and jsonschema). Run at the
project root. Both "refresh" and "current" query GitHub. "compare" uses
the exact pinned revisions already fetched. No checkout is changed.
"""

import argparse
import csv
import datetime
import json
import os
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

os.environ.update(
    CUDA_VISIBLE_DEVICES="",
    OPENBLAS_NUM_THREADS="1",
    MKL_NUM_THREADS="1",
    NUMEXPR_NUM_THREADS="1",
    OMP_NUM_THREADS="1",
    GOMAXPROCS="1",
)
sys.dont_write_bytecode = True

REPO = "unitaryfoundation/qldpc-challenge"
TMP = Path(".work/board")
GIT = TMP / "base.git"
OUT = Path("results/inventory")
LOCAL = ["local-2d-single", "local-2d-bilayer", "unrestricted"]
FIELDS = [
    "source",
    "slug",
    "code_type",
    "n",
    "k",
    "d",
    "w",
    "locality_class",
    "weight_class",
    "d_circ",
    "proved",
    "code_blob",
    "cert_blob",
]
GITCMD = ["git", "-C", str(GIT), "-c", "pack.threads=1", "-c", "gc.auto=0"]


def run(*args):
    return subprocess.check_output(args, text=True).strip()


def git(*args):
    return run(*GITCMD, *args)


def gh(*args):
    return json.loads(run("gh", *args))


def timestamp():
    return datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds")


def dump(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def dump_csv(path, fields, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def live():
    prs = gh(
        "pr",
        "list",
        "--repo",
        REPO,
        "--state",
        "open",
        "--limit",
        "1000",
        "--json",
        "number,title,headRefOid,baseRefName,url,isDraft",
    )
    if len(prs) >= 1000 or len({p["number"] for p in prs}) != len(prs):
        raise RuntimeError("open PR list may be incomplete")
    if any(p["baseRefName"] != "main" for p in prs):
        raise RuntimeError("a pull request targets a different base, inspect its diff separately")
    main = gh("api", f"repos/{REPO}/commits/main", "--jq", "{sha:.sha}")["sha"]
    return main, sorted(prs, key=lambda p: p["number"])


def is_current(snapshot):
    main, prs = live()
    refs = [(p["number"], p["headRefOid"]) for p in prs]
    pinned = [(p["number"], p["headRefOid"]) for p in snapshot["open_prs"]]
    return main == snapshot["main"] and refs == pinned


def prior():
    fields = "number state title url mergedAt mergeCommit{oid} author{login}"
    queries = " ".join(f"p{i}:pullRequest(number:{i}){{{fields}}}" for i in range(19060, 19102))
    query = 'query {repository(owner:"unitaryfoundation", name:"qldpc-challenge"){' + queries + "}}"
    rows = gh("api", "graphql", "-f", "query=" + query)["data"]["repository"]
    return [rows[f"p{i}"] for i in range(19060, 19102)]


def pin():
    TMP.mkdir(exist_ok=True, parents=True)
    if not GIT.exists():
        subprocess.run(["git", "init", "--bare", "--quiet", GIT], check=True)
        git("remote", "add", "origin", f"https://github.com/{REPO}.git")
        git("remote", "set-url", "--push", "origin", "disabled://local")
    if git("remote", "get-url", "origin") != f"https://github.com/{REPO}.git":
        raise RuntimeError("unexpected upstream")
    for _ in range(4):
        started = timestamp()
        main, prs = live()
        specs = [f"+refs/pull/{p['number']}/head:refs/heads/audit-{p['number']}" for p in prs]
        git("fetch", "-q", "--no-tags", "origin", "+refs/heads/main:refs/heads/live", *specs)
        if main != git("rev-parse", "live"):
            continue
        if any(p["headRefOid"] != git("rev-parse", f"audit-{p['number']}") for p in prs):
            continue
        earlier = prior()
        if live() == (main, prs):
            return {
                "repo": REPO,
                "main": main,
                "open_prs": prs,
                "started_utc": started,
                "confirmed_utc": timestamp(),
                "prior_prs": earlier,
            }
    raise RuntimeError("main or open PR set moved during fetch")


def official(main):
    """Load only the verifier and schema from the pinned main tree."""
    folder = TMP / main
    folder.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryFile() as f:
        subprocess.run([*GITCMD, "archive", main, "verify", "schema"], stdout=f, check=True)
        f.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", folder], stdin=f, check=True)
    sys.path.insert(0, str((folder / "verify").resolve()))
    import check_frontier as frontier

    return frontier


class Blobs:
    """Read JSON documents by Git blob ID, with no PR checkout or import."""

    def __enter__(self):
        self.proc = subprocess.Popen(
            [*GITCMD, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE
        )
        return self

    def read(self, blob):
        self.proc.stdin.write((blob + "\n").encode())
        self.proc.stdin.flush()
        oid, kind, size = self.proc.stdout.readline().decode().split()
        if oid != blob or kind != "blob":
            raise RuntimeError("unexpected git object")
        raw = self.proc.stdout.read(int(size))
        if self.proc.stdout.read(1) != b"\n":
            raise RuntimeError("incomplete git object")
        return json.loads(raw)

    def __exit__(self, *args):
        self.proc.stdin.close()
        self.proc.stdout.close()
        if self.proc.wait():
            raise RuntimeError("git cat-file failed")


def indexes(rev, *paths):
    result = {}
    for line in git("ls-tree", "-r", rev, "--", *paths).splitlines():
        desc, filename = line.split("\t", 1)
        mode, kind, oid = desc.split()
        if kind != "blob" or mode not in ("100644", "100755"):
            raise RuntimeError(f"unexpected file mode on {filename}")
        result[filename] = oid
    return result


def sources(snapshot):
    main = snapshot["main"]
    index = indexes(main, "codes", "certs")
    paths = sorted(p for p in index if p.startswith("codes/") and p.endswith(".json"))
    yield "main", index, paths
    for pr in snapshot["open_prs"]:
        ref = pr["headRefOid"]
        base = git("merge-base", main, ref)
        changes = git("diff", "--name-status", "--no-renames", base, ref).splitlines()
        pr["merge_base"] = base
        pr["changes"] = changes
        paths = []
        for line in changes:
            status, path = line.split("\t", 1)
            if status != "D" and path.startswith("codes/") and path.endswith(".json"):
                paths.append(path)
        files = [*paths, *[f"certs/{Path(p).name}" for p in paths]]
        yield f"PR-{pr['number']}", indexes(ref, *files) if files else {}, paths


def board_rows(snapshot, frontier, prior_main=None):
    with Blobs() as reader:
        for source, index, paths in sources(snapshot):
            if source == "main" and prior_main is not None:
                if set(prior_main) != set(paths):
                    raise RuntimeError("cached main listing changed")
                for path in paths:
                    row = prior_main[path]
                    if row["code_blob"] != index[path] or row["cert_blob"] != index.get("certs/" + Path(path).name, ""):
                        raise RuntimeError("cached main input changed")
                    yield row
                continue
            for path in paths:
                if path.count("/") != 1:
                    raise RuntimeError("non-standard code path")
                blob = index[path]
                doc = reader.read(blob)
                cert_blob = index.get(f"certs/{Path(path).name}", "")
                cert = reader.read(cert_blob) if cert_blob else None
                yield dict(
                    frontier.row_of(doc, Path(path).stem),
                    source=source,
                    code_blob=blob,
                    cert_blob=cert_blob,
                    proved=frontier.proved_distance(doc, cert),
                )


def thresholds(rows, limit=200):
    """Pilot grid for search. packed_k includes exact repeated placements."""
    relevant = [
        (
            r["n"],
            r["k"],
            r["d"],
            r["w"],
            LOCAL.index(r["locality_class"]),
            r["code_type"] == "CSS",
            r["proved"],
        )
        for r in rows
        if r["n"] <= limit
    ]
    for loc in range(len(LOCAL)):
        for w in range(4, 9):
            for d in range(6, 17):
                cell, css, all_codes, pack = [[0] * (limit + 1) for _ in range(4)]
                for n, k, dist, wt, lay, is_css, lb in relevant:
                    if wt > w or dist < d:
                        continue
                    all_codes[n] = max(all_codes[n], k)
                    if is_css:
                        css[n] = max(css[n], k)
                        if lay <= loc:
                            cell[n] = max(cell[n], k)
                            if lb >= d:
                                pack[n] = max(pack[n], k)
                for n in range(1, limit + 1):
                    for arr in cell, css, all_codes:
                        arr[n] = max(arr[n], arr[n - 1])
                    for t in range(1, n // 2 + 1):
                        pack[n] = max(pack[n], pack[t] + pack[n - t])
                    pack[n] = max(pack[n], pack[n - 1])
                    yield (loc, w, d, n, cell[n], css[n], all_codes[n], max(cell[n], pack[n]))


def refresh(reuse_main=False):
    snap = pin()
    frontier = official(snap["main"])
    prior_main = None
    if reuse_main:
        old, rows = load_board()
        if snap["main"] == old["main"]:
            prior_main = {"codes/" + row["slug"] + ".json": row for row in rows if row["source"] == "main"}
            snap["main_full_read_utc"] = old.get("main_full_read_utc", old["confirmed_utc"])
    rows = list(board_rows(snap, frontier, prior_main))
    if not is_current(snap):
        raise RuntimeError("remote board moved during audit. Run refresh again")
    snap["confirmed_utc"] = timestamp()
    counts = Counter(r["source"] for r in rows)
    snap["main_codes"] = counts["main"]
    snap["open_codes"] = len(rows) - counts["main"]
    OUT.mkdir(exist_ok=True, parents=True)
    dump(OUT / "snapshot.json", snap)
    dump_csv(OUT / "board.csv", FIELDS, rows)
    with (OUT / "thresholds.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["locality", "w", "d", "n", "k", "css_k_all", "all_k", "packed_k"])
        writer.writerows(thresholds(rows))
    print(
        snap["confirmed_utc"],
        snap["main"],
        counts["main"],
        "main codes,",
        len(snap["open_prs"]),
        "open PRs,",
        snap["open_codes"],
        "added/changed codes",
    )


def load_board():
    snap = json.loads((OUT / "snapshot.json").read_text())
    with (OUT / "board.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    for r in rows:
        for key in ["n", "k", "d", "w", "proved"]:
            r[key] = int(r[key])
        r["d_circ"] = int(r["d_circ"]) if r["d_circ"] else None
    if len(rows) != snap["main_codes"] + snap["open_codes"]:
        raise RuntimeError("board size does not match snapshot")
    return snap, rows


def labels(rows):
    return " ".join(f"{r['source']}/{r['slug']}" for r in rows)


def best(rows):
    return max((r["k"] for r in rows), default=0)


def best_labels(rows):
    k = best(rows)
    return labels(r for r in rows if r["k"] == k)


def placement(frontier, c, rows, distance="proved"):
    # The upstream routine returns a maximum solution when the target k is
    # one. This shows the exact margin, including when no placement blocks.
    pieces = frontier.side_by_side(dict(c, k=1), rows, distance) or []
    return sum(r["k"] for r in pieces), labels(pieces)


def compare_one(frontier, c, board, batch, all_css, reader, cache):
    def document(r):
        return r["document"] if "document" in r else reader.read(r["code_blob"])

    def identity(r):
        key = (r["source"], r["slug"])
        if key not in cache:
            cache[key] = frontier.prs_api.identity_sets(frontier.Q.identity_keys(document(r)))
        return cache[key]

    # n and k are invariant under row operations, relabeling or local
    # Hadamards. All n,k ties get the official fingerprint and WL checks.
    fp, wl = identity(c)
    aliases, warnings, ties, slugs, equal_nkd = [], [], [], [], []
    for r in board + batch:
        if r["slug"] == c["slug"]:
            slugs.append(r)
        if r["n"] != c["n"] or r["k"] != c["k"]:
            continue
        if r["d"] == c["d"]:
            equal_nkd.append(r)
        if frontier.is_tie(r, c):
            ties.append(r)
        r_fp, r_wl = identity(r)
        if fp & r_fp:
            aliases.append(r)
        elif wl & r_wl:
            warnings.append(r)
    # A lower-weight verified logical on a peer excludes equivalence to
    # an independently certified candidate. Permutations and local
    # Cliffords preserve support weight. Keep unresolved WL flags visible.
    resolved = []
    for r in warnings:
        report = frontier.Q.verify(document(r), refute=False)
        if report["ok"] and report["earned_distance"]["d"]["value"] < c["d"]:
            resolved.append(r)
    # Use actual row weight even within a weight class. Ignore locality for
    # two additional comparisons to show when the layout is decisive.
    raw = [r for r in board if r["n"] <= c["n"] and r["w"] <= c["w"] and r["d"] >= c["d"]]
    css = [r for r in raw if r["code_type"] == "CSS"]
    cell = [r for r in css if frontier.holds(r, dict(c, k=0))]
    active = [r for r in cell if r["source"] == "main"]
    pending = [r for r in cell if r["source"] != "main"]
    holders = [r for r in cell if frontier.holds(r, c)]
    mutual = [r for r in batch if frontier.holds(r, c)]
    main_pack, _ = placement(frontier, c, active)
    merged_pack, pieces = placement(frontier, c, cell)
    pack, joint_pieces = placement(frontier, c, cell + batch)
    claimed_pack, _ = placement(frontier, c, cell + batch, "d")
    d_only, beaten = [], []
    for r in board:
        if r["code_type"] != "CSS" or LOCAL.index(r["locality_class"]) > LOCAL.index(c["locality_class"]):
            continue
        if frontier._WEIGHT_ORDER[r["weight_class"]] > frontier._WEIGHT_ORDER[c["weight_class"]]:
            continue
        if frontier.is_tie(r, c):
            continue
        if r["n"] >= c["n"] and r["d"] <= c["d"] and r["k"] <= c["k"] and r["w"] >= c["w"]:
            beaten.append(r)
            if r["d"] > 1 and all(r[key] == c[key] for key in ("n", "k", "w")):
                d_only.append(r)
    reject = bool(aliases or ties or slugs or holders or mutual or pack >= c["k"])
    if all_css and best(css) >= c["k"]:
        reject = True
    return {
        "slug": c["slug"],
        "n": c["n"],
        "k": c["k"],
        "d": c["d"],
        "w": c["w"],
        "kd2_over_n": f"{c['k'] * c['d'] ** 2 / c['n']:.8f}",
        "locality": c["locality_class"],
        "weight_class": c["weight_class"],
        "cell_main_k": best(active),
        "cell_open_k": best(pending),
        "cell_k": best(cell),
        "cell_k_gain": c["k"] - best(cell),
        "cell_best": best_labels(cell),
        "cell_holders": labels(holders),
        "batch_holders": labels(mutual),
        "css_unrestricted_k": best(css),
        "css_unrestricted_best": best_labels(css),
        "css_unrestricted_gain": c["k"] - best(css),
        "all_types_k": best(raw),
        "all_types_best": best_labels(raw),
        "all_types_gain": c["k"] - best(raw),
        "main_proved_pack": main_pack,
        "main_open_proved_pack": merged_pack,
        "main_open_pieces": pieces,
        "with_batch_proved_pack": pack,
        "with_batch_pieces": joint_pieces,
        "with_batch_claimed_pack": claimed_pack,
        "nkdw_ties": len(ties),
        "nkdw_tie_refs": labels(ties),
        "nkd_refs": labels(equal_nkd),
        "slug_conflicts": labels(slugs),
        "identity_ties": len(aliases),
        "identity_refs": labels(aliases),
        "wl_flags": labels(warnings),
        "wl_excluded_by_witness": labels(resolved),
        "wl_unresolved": labels(r for r in warnings if r not in resolved),
        "dominated_in_cell": len(beaten),
        "d_only_peers": labels(d_only),
        "status": "HOLD" if reject else "PASS",
    }


def compare(candidates, dest, all_css):
    snapshot, board = load_board()
    frontier = official(snapshot["main"])
    batch = []
    for path in sorted(candidates.glob("*/codes/*.json")):
        if path.parent.parent.name != path.stem:
            raise RuntimeError(f"mismatched slug {path}")
        doc = json.loads(path.read_bytes())
        item = frontier.row_of(doc, path.stem)
        if item["code_type"] != "CSS":
            raise RuntimeError(f"expected CSS candidate {path}")
        batch.append(dict(item, source="batch", document=doc, proved=item["d"]))
    if not batch:
        raise RuntimeError(f"no submissions found in {candidates}/*/codes/*.json")
    result = []
    with Blobs() as reader:
        cache = {}
        for c in batch:
            peers = [r for r in batch if r is not c]
            row = compare_one(frontier, c, board, peers, all_css, reader, cache)
            row.update(base=snapshot["main"], checked_utc=snapshot["confirmed_utc"])
            result.append(row)
            print(
                row["slug"],
                row["status"],
                "cell gain",
                row["cell_k_gain"],
                "CSS gain",
                row["css_unrestricted_gain"],
                "pooled gain",
                row["all_types_gain"],
            )
    dump_csv(dest, result[0].keys(), result)
    return int(any(row["status"] != "PASS" for row in result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    refresh_cmd = actions.add_parser("refresh", help="fetch and audit all upstream submissions")
    refresh_cmd.add_argument("--reuse-main", action="store_true", help="reuse verified main rows only for the same commit and identical code and certificate blobs")
    actions.add_parser("current", help="confirm that main and all open PR heads are unchanged")
    check = actions.add_parser("compare", help="compare against the pinned board")
    check.add_argument("--candidates", type=Path, default=Path("candidates"))
    check.add_argument("--out", type=Path, default=Path("results/pareto_table.csv"))
    check.add_argument("--all-css", action="store_true", help="require victory even ignoring CSS locality")
    args = parser.parse_args()
    if args.action == "refresh":
        refresh(args.reuse_main)
        return 0
    if args.action == "current":
        snap, _ = load_board()
        ok = is_current(snap)
        print(timestamp(), snap["main"], "UNCHANGED" if ok else "STALE")
        return int(not ok)
    return compare(args.candidates, args.out, args.all_css)


if __name__ == "__main__":
    sys.exit(main())
