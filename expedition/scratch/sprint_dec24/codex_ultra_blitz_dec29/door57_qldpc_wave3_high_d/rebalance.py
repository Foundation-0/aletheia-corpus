"""Exchange basis checks for redundant sparse rows of the parent."""

from shorten import *
import random


def balance(data, seed=57):
    root = read(data["source"])["checks"]
    s = data["side"]
    i = data["moves"][0]
    n = data["n"]
    rng = random.Random(seed)
    opts = {k: [strip(mask(r), i) for r in rows if k == s or i not in r] for k, rows in root.items()}
    order = {k: list(range(len(rows))) for k, rows in opts.items()}
    best = 1000
    for _ in range(20000):
        for v in order.values():
            rng.shuffle(v)
        new = {
            k: [list(indices(r)) for r in thin(opts[k][j] for j in order[k])] + data["add"][k]
            for k in "XZ"
        }
        q = max(sum(i in v for side in new.values() for v in side) for i in range(n))
        if q < best:
            best = q
            if q <= 8:
                data["checks"] = new
                data["order"] = {
                    k: [opts[k].index(mask(r)) for r in new[k][: len(new[k]) - len(data["add"][k])]]
                    for k in "XZ"
                }
                return data
    raise ValueError(best)


if __name__ == "__main__":
    orig = next(Path(".work/short").glob("63-13*X-0.json"))
    out = balance(json.loads(orig.read_bytes()))
    Path(".work/rebalanced.json").write_text(json.dumps(out))
    print(out["order"], cert(out["n"], out["checks"])["q"])
