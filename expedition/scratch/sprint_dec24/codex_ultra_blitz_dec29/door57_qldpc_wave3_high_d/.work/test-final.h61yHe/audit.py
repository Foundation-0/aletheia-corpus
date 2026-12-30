"""Offline release audit. Run build.sh, then execute from the evidence root."""

import csv
import hashlib
import json
import re
from pathlib import Path

from css_io import cert


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def read(p):
    return json.loads(Path(p).read_bytes())


def table(p):
    with Path(p).open(newline="") as f:
        return list(csv.DictReader(f))


def keyed(p, slugs):
    rows = table(p)
    data = {r["slug"]: r for r in rows}
    if len(rows) != len(slugs) or set(data) != slugs:
        raise ValueError(p)
    return data


def records(p):
    return [json.loads(line) for line in Path(p).read_text().splitlines()]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    results = Path("results")
    snaps = read(results / "inventory/snapshot.json")
    raw = table(results / "inventory/board.csv")
    require(len(raw) == snaps["main_codes"] + snaps["open_codes"], "inventory")
    require(sum(r["source"] == "main" for r in raw) == snaps["main_codes"], "main")
    slugs = {p.name for p in Path("candidates").iterdir() if p.is_dir()}
    require(len(slugs) == 15, "candidate count")
    board = keyed(results / "pareto_table.csv", slugs)
    official = keyed(results / "official/receipts.csv", slugs)
    staged = keyed(results / "staging/status.csv", slugs)
    require(
        "15 new entries"
        in (results / "staging/combined.check_frontier.txt").read_text(),
        "frontier",
    )
    require(
        {s + " OK" for s in slugs}
        == set((results / "staging/family.txt").read_text().splitlines()),
        "family",
    )
    r4 = results / "r4/isolated.jsonl"
    for name in ("optimized", "warnings", "optimized2"):
        require(digest(r4) == digest(results / f"r4/{name}.jsonl"), name)
    require(
        digest("verify_door57_qldpc_exact.py") in Path("R4.txt").read_text(), "source"
    )
    require(digest(r4) in Path("R4.txt").read_text(), "R4 output")
    independent = {Path(r["code"]).stem: r for r in records(r4)}
    standalone = {
        Path(r["code"]).stem: r for r in records(results / "r4/standalone.jsonl")
    }
    require(set(independent) == set(standalone) == slugs, "Python coverage")
    selection = set(Path("selection.txt").read_text().splitlines())
    for s in sorted(slugs):
        root = Path("candidates") / s
        p = root / "codes" / (s + ".json")
        cp = root / "certs" / p.name
        doc, bound, x = read(p), read(cp), read(root / "exact.json")
        selection.remove(x["input"])
        n, k, d, w = point = tuple(x[u] for u in "nkdw")
        require(x["solver_sha256"] == digest("exact_css_dist.c"), s)
        for key, value in cert(n, doc["checks"]).items():
            if not key.endswith("_cpu_seconds"):
                require(x[key] == value, (s, key))
        a, b = independent[s].copy(), standalone[s].copy()
        require(len(set(a.pop("rejected"))) == 16, s)
        require(
            a.pop("certificate_checked")
            and not b.pop("certificate_checked")
            and a == b,
            s,
        )
        require(
            all(
                a[key] == x[key]
                for key in (
                    "n",
                    "k",
                    "d",
                    "dx",
                    "dz",
                    "w",
                    "q",
                    "rank_x",
                    "rank_z",
                    "checks_sha256",
                )
            ),
            s,
        )
        require(bound["d_exact"] and bound["d_lower"] == bound["d"] == d, s)
        for side in "XZ":
            require(a["proof_" + side]["excluded_through"] == d - 1, s)
            require(
                doc["distance"][side]["witness"]
                == bound["sides"][side]["witness"]
                == x["L" + side],
                s,
            )
        o, t, r = official[s], staged[s], board[s]
        require(digest(p) == o["code_sha256"] and digest(cp) == o["cert_sha256"], s)
        require(
            all(
                v == "0"
                for row in (o, t)
                for key, v in row.items()
                if key.endswith("_rc")
            ),
            s,
        )
        verdict = read(results / "official" / s / "verify.json")
        require(
            verdict["ok"]
            and any(
                q["check"] == "distance_not_refuted" and q["ok"]
                for q in verdict["checks"]
            ),
            s,
        )
        v = read(results / "validator" / p.name)
        require(v["passed"] and v["gates"]["novelty"]["board_advancing"], s)
        patch = Path("patches", s + ".patch").read_bytes()
        pieces = re.split(rb"(?m)^diff --git ", patch)[1:]
        require(len(pieces) == 3, s)
        for piece in pieces:
            lines = piece.splitlines(keepends=True)
            filename = lines[0].split()[0][2:].decode()
            require(
                filename in (f"certs/{s}.json", f"codes/{s}.json", f"notes/{s}.md"),
                filename,
            )
            content = b"".join(line[1:] for line in lines[5:] if line.startswith(b"+"))
            require(content == (root / filename).read_bytes(), filename)
        require(
            tuple(int(r[i]) for i in "nkdw") == point
            and r["base"] == snaps["main"]
            and r["checked_utc"] == snaps["confirmed_utc"],
            s,
        )
        require(
            r["status"] == "PASS"
            and not r["wl_unresolved"]
            and int(r["with_batch_proved_pack"]) < k,
            s,
        )
        require(
            all(
                not r[i]
                for i in (
                    "batch_holders",
                    "cell_holders",
                    "slug_conflicts",
                    "identity_refs",
                    "nkdw_tie_refs",
                )
            ),
            s,
        )
        others = [
            u for u in raw if int(u["n"]) <= n and int(u["d"]) >= d and int(u["w"]) <= w
        ]
        require(all(tuple(int(u[j]) for j in "nkdw") != point for u in others), s)
        old = max((int(u["k"]) for u in others if u["code_type"] == "CSS"), default=0)
        pooled = max((int(u["k"]) for u in others), default=0)
        require(
            k > old
            and k - old == int(r["css_unrestricted_gain"])
            and k - pooled == int(r["all_types_gain"]),
            s,
        )
        require(
            not any(
                int(u["n"]) <= n
                and int(u["d"]) >= d
                and int(u["w"]) <= w
                and int(u["k"]) >= k
                for name, u in board.items()
                if name != s
            ),
            s,
        )
        print(s, "PASS", "CSS gain", k - old, "pooled gain", k - pooled)
    require(not selection, "selection")
    peers = records(results / "exact_peers.jsonl")
    require(len(peers) == 6, "peers")
    for row in peers:
        peer = read(results / "peers" / (row["slug"] + ".json"))
        require(
            peer["exit_code"] == 0
            and all(i["verdict"] == "holds" for i in peer["results"]),
            row,
        )
        require(
            row["peer_minima"]["d"]
            == next(i["claim"] for i in peer["results"] if i["stem"] == row["peer"]),
            row,
        )
    print(
        "PASS. 15 C transcripts, Python standalone and R4, 240 rejected mutations, 15 official receipts, 15 patches, 6 matched peers and all inventory comparisons."
    )


if __name__ == "__main__":
    main()
