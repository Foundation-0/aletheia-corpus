import json
import pathlib

board = []
for path in pathlib.Path("../upstream_qldpc_challenge/codes/").glob("*.json"):
    x = json.loads(path.read_text())
    if x["code_type"] != "CSS":
        continue
    loc = x.get("locality", {})
    if loc.get("layers") != 1 or loc.get("interaction_radius", 1000) > 4.0000000001:
        continue
    n, k = x["n"], x["k"]
    d = x["distance"]["d"]
    w = max(len(r) for rs in x["checks"].values() for r in rs)
    board.append((n, k, d, w, path.stem))
board.sort()
print("Entries", len(board))
pathlib.Path("board.json").write_text(json.dumps(board))
for d in range(2, 12):
    for w in [4, 5, 6, 8, 10, 12, 32]:
        b = [c for c in board if c[2] >= d and c[3] <= w]
        if b:
            print(
                "d>=",
                d,
                "w<=",
                w,
                "count",
                len(b),
                "by rate",
                max(b, key=lambda c: c[1] / c[0]),
                "by k",
                max(b, key=lambda c: c[1]),
            )
