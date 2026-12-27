"""Rebuild and recheck everything, then compare with the sealed RESULTS.json.

  python3 -I -B run_all.py           rebuild, recheck, compare, verify SHA256SUMS
  python3 -I -B run_all.py --write   regenerate netlists and RESULTS.json (then reseal)

Needs g++ with C++17 and Yosys 0.72 (pip package yowasp-yosys works). Set PROOFTILE_YOSYS when it is not on PATH.
Temporary files live in the system temporary directory and are removed.
"""
import hashlib
import json
import os
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import energy
import flow
import formal
import hazard
import theory_bounds
import torture
from bench import compile_sim


def files():
    out = []
    for d, _, names in os.walk(HERE):
        out += [os.path.relpath(os.path.join(d, n), HERE) for n in names]
    return sorted(x for x in out if x != "SHA256SUMS")


def digest(rel):
    with open(os.path.join(HERE, rel), "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def rebuild(tmp, write):
    nls = flow.build(flow.NETDIR if write else tmp)
    if not write:
        for n in nls:
            for ext in (".json", ".v"):
                with open(os.path.join(tmp, n + ext), "rb") as f, open(os.path.join(flow.NETDIR, n + ext), "rb") as g:
                    flow.need(f.read() == g.read(), f"netlist {n}{ext} differs from the shipped one")
    nls["reference_nrz"] = flow.load("reference_nrz")
    for n, nl in nls.items():
        # Loops may close only through storage, joins, or the cross-coupled pairs named here.
        pairs = {b for k, bits in nl["names"].items() for b in bits if k.split(".")[-1] in ("msf", "mcf", "done", "q0", "q1", "q2", "idle", "live")}
        flow.topo(nl, cut=pairs)
    return {n: {"cells": flow.cells(nl), "transistors": flow.transistors(nl)} for n, nl in sorted(nls.items())}


def main():
    t0, write = time.time(), "--write" in sys.argv[1:]
    with tempfile.TemporaryDirectory(prefix="prooftile_") as tmp:
        area = rebuild(tmp, write)
        print(f"synthesis {time.time() - t0:.1f}s", flush=True)
        exe = compile_sim(tmp)
        work = {"hazard": hazard.run, "theory": lambda: theory_bounds.plain(theory_bounds.run()), "formal": formal.run,
                "energy": lambda: energy.show(energy.run(exe))} | {k: (lambda f=f: f(exe)) for k, f in torture.SECTIONS.items()}

        def timed(item):
            r = item[1]()
            print(f"{item[0]} done at {time.time() - t0:.1f}s", flush=True)
            return r
        with ThreadPoolExecutor(len(work)) as pool:
            got = dict(zip(work, pool.map(timed, work.items())))
    stress = {}
    for k in torture.SECTIONS:
        stress |= got.pop(k)
    res = json.loads(json.dumps({"area": area, "stress": torture.finish(stress)} | got))
    path = os.path.join(HERE, "RESULTS.json")
    if write:
        with open(path, "w") as f:
            json.dump(res, f, indent=1)
            f.write("\n")
    else:
        with open(path) as f:
            old = json.load(f)
        flow.need(old == res, f"results differ from RESULTS.json in {[k for k in res if res[k] != old.get(k)]}")
        with open(os.path.join(HERE, "SHA256SUMS")) as f:
            want = dict(reversed(x.split("  ", 1)) for x in f.read().splitlines())
        flow.need({x: digest(x) for x in files()} == want, "SHA256SUMS does not match the directory")
    print(json.dumps(res["stress"]["protected totals"]))
    print(f"PASS in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
