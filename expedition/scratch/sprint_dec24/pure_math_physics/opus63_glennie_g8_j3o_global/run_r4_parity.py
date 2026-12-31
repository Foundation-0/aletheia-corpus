#!/usr/bin/env python3
"""run_r4_parity.py -- run verifier and mutation gate in 3 interpreter modes (concurrently) and
require RC=0, empty stderr, byte-identical stdout and byte-identical JSON reports."""
import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
JOBS = [("verify_glennie_global_j3o.py", "verify_report.json"),
        ("mutate_glennie_global_j3o.py", "mutation_report.json")]
SOURCES = ["verify_glennie_global_j3o.py", "mutate_glennie_global_j3o.py", "run_r4_parity.py", "explore_f4_global.py"]


def main():
    env = dict(os.environ, MUT_WORKERS=str(max(1, (os.cpu_count() or 2) // 4)))
    sha = lambda b: hashlib.sha256(b).hexdigest()
    out, ok = {}, True
    with tempfile.TemporaryDirectory() as tmp:
        def one(job):
            n, script, mode = job
            js = os.path.join(tmp, "r%d.json" % n)
            p = subprocess.run(["python3"] + mode + [os.path.join(HERE, script), "--json", js],
                               capture_output=True, env=env, cwd=HERE)
            with open(js, "rb") as fh:
                return p.returncode, p.stdout, p.stderr, fh.read()
        for script, report in JOBS:
            with ThreadPoolExecutor(3) as ex:
                res = list(ex.map(one, [(i, script, m) for i, m in enumerate(MODES)]))
            same = len({r[1] for r in res}) == 1 and len({r[3] for r in res}) == 1
            good = same and all(r[0] == 0 and r[2] == b"" for r in res)
            ok = ok and good
            out[script] = {"parity": good, "summary": res[0][1].decode().strip().splitlines()[-1],
                           "modes": [{"cmd": "python3 " + " ".join(m), "rc": r[0], "stderr_bytes": len(r[2]),
                                      "stdout_sha256": sha(r[1]), "json_sha256": sha(r[3])} for m, r in zip(MODES, res)]}
            with open(os.path.join(HERE, report), "wb") as fh:
                fh.write(res[0][3])
    n_assert = 0
    for s in SOURCES:
        with open(os.path.join(HERE, s), encoding="utf-8") as fh:
            n_assert += sum(isinstance(nd, ast.Assert) for nd in ast.walk(ast.parse(fh.read())))
    out["bare_asserts_in_authored_python"] = n_assert
    out["all_ok"] = ok and n_assert == 0
    with open(os.path.join(HERE, "R4_PARITY.json"), "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=1)
        fh.write("\n")
    print(json.dumps(out, indent=1))
    return 0 if out["all_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
