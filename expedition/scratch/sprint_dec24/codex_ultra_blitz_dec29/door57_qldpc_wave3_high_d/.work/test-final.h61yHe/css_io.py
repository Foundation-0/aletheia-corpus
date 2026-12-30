import json, subprocess, os
from pathlib import Path

MAIN = Path(os.getenv("UPSTREAM", ".work/main"))


def read(slug):
    return json.loads((MAIN / "codes" / f"{slug}.json").read_text())


def matrix(n, c):
    rows = c["X"] + c["Z"]
    return f"{n} {len(c['X'])} {len(c['Z'])}\n" + "".join(
        f"{len(v)} " + " ".join(map(str, v)) + "\n" for v in rows
    )


def call(n, c, *args):
    return subprocess.check_output([".work/exact", *map(str, args)], input=matrix(n, c), text=True)


def cert(n, c):
    return json.loads(call(n, c))


def logs(n, c, s, d):
    return [json.loads(v) for v in call(n, c, s, d, "all").splitlines()]


if __name__ == "__main__":
    import sys

    for s in sys.argv[1:]:
        r = read(s)
        p = cert(r["n"], r["checks"])
        print(s, p["dx"], p["dz"], p["X_cpu_seconds"], p["Z_cpu_seconds"], flush=True)
