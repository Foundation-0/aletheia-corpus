"""Extract bus/branch tables from MATPOWER case files into exact decimal-string JSON.

Reads only numeric rows of mpc.baseMVA, mpc.bus and mpc.branch; nothing in the
input files is executed. Numbers are kept as decimal strings so that downstream
code can build exact fractions.Fraction values from them.

usage: python3 -I -B extract_cases.py OUT.json CASE.m [CASE.m ...]
"""
import hashlib
import json
import os
import re
import sys

NUM = re.compile(r"^[+-]?(\d+(\.\d*)?|\.\d+)([eE][+-]?\d+)?$")
SOURCE_BASE = "https://raw.githubusercontent.com/MATPOWER/matpower/master/data/"


def table(text, name):
    m = re.search(r"mpc\." + name + r"\s*=\s*\[(.*?)\];", text, re.S)
    if m is None:
        raise SystemExit("missing table " + name)
    rows = []
    for line in m.group(1).splitlines():
        line = line.split("%", 1)[0].strip().rstrip(";").strip()
        if not line:
            continue
        cells = line.split()
        for c in cells:
            if not NUM.match(c):
                raise SystemExit("non-numeric cell %r in %s" % (c, name))
        rows.append(cells)
    return rows


def main(argv):
    if len(argv) < 3:
        raise SystemExit(__doc__)
    out = {"source": SOURCE_BASE, "cases": {}}
    for path in argv[2:]:
        raw = open(path, "rb").read()
        text = raw.decode("ascii")
        base = re.search(r"mpc\.baseMVA\s*=\s*([0-9.]+)\s*;", text)
        if base is None:
            raise SystemExit("missing baseMVA")
        bus = table(text, "bus")
        branch = table(text, "branch")
        name = os.path.basename(path)[:-2]
        out["cases"][name] = {
            "file": os.path.basename(path),
            "file_sha256": hashlib.sha256(raw).hexdigest(),
            "baseMVA": base.group(1),
            # BUS_I BUS_TYPE PD QD GS BS BUS_AREA VM VA
            "bus": [[r[0], r[1], r[2], r[3], r[4], r[5], r[7], r[8]] for r in bus],
            # F_BUS T_BUS BR_R BR_X BR_B TAP SHIFT BR_STATUS
            "branch": [[r[0], r[1], r[2], r[3], r[4], r[8], r[9], r[10]] for r in branch],
        }
    with open(argv[1], "w") as fh:
        json.dump(out, fh, indent=1, sort_keys=True)
        fh.write("\n")
    for k, v in out["cases"].items():
        print(k, "buses", len(v["bus"]), "branches", len(v["branch"]), v["file_sha256"][:16])


if __name__ == "__main__":
    main(sys.argv)
