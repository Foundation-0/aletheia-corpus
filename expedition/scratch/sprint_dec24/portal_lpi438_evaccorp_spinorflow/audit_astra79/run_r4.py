#!/usr/bin/env python3
"""Run isolated exact audits and bind their outputs to the local evidence."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parent / "repo"
REV = "3cb46d2b99c83a5321d8b992242ffe33dbe2439f"
SCRIPTS = ("verify_smem_and_operators.py", "mutate_audit.py", "run_r4.py")
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
REPORT = "ASTRA79_SPINORFLOW_AUDIT_REPORT.md"
CPU = "CPU_REPLAY.json"
RECEIPT = "R4_RECEIPT.json"
SUMS = "SHA256SUMS.txt"
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1",
           GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git(*args):
    return subprocess.run(["git", "-C", str(REPO), *args], env=ENV, check=True,
                          capture_output=True).stdout.decode().strip()


def sources():
    check(git("rev-parse", "HEAD") == REV, "revision mismatch")
    check(not git("status", "--porcelain"), "checkout dirty")
    return {f: digest((REPO / f).read_bytes()) for f in sorted(git("ls-files").splitlines())}


def lint():
    check(not list(HERE.rglob("__pycache__")) and not list(HERE.rglob("*.pyc")), "bytecode")
    counts = {}
    for f in SCRIPTS:
        tree = ast.parse((HERE/f).read_text(), filename=f)
        a = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
        b = sum(isinstance(n, ast.Constant) and isinstance(n.value, (float, complex))
                or isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                and n.func.id in {"float", "complex"} for n in ast.walk(tree))
        check(a == b == 0, "unexpected assertion or inexact literal/conversion in " + f)
        counts[f] = dict(bare_asserts=a, inexact_literals_or_casts=b)
    return counts


def reject_inexact(value):
    raise ValueError("invalid number in output " + value)


def parse(data):
    return json.loads(data, parse_float=reject_inexact, parse_constant=reject_inexact)


def audit():
    inventory, trees = sources(), lint()
    modes, expected = [], {}
    for flags in MODES:
        runs = {}
        for f in SCRIPTS[:2]:
            proc = subprocess.run([sys.executable, *flags, f], cwd=HERE, env=ENV,
                                  capture_output=True, timeout=180)
            check(proc.returncode == 0 and not proc.stderr,
                  f + " failed " + proc.stderr.decode(errors="replace")[-1200:])
            check(expected.setdefault(f, proc.stdout) == proc.stdout, f + " mode drift")
            runs[f] = dict(exit=proc.returncode, stderr_bytes=len(proc.stderr),
                           stdout_sha256=digest(proc.stdout))
        modes.append(dict(flags=flags, runs=runs))
    exact, faults = (parse(expected[f]) for f in SCRIPTS[:2])
    items = faults["cases"]
    check(len(items) == faults["killed"] == faults["records"] + faults["code"]
          and len(items) >= 25 and all(x["assigned"] == x["actual"] for x in items)
          and faults["survivors"] == faults["misattributed"] == 0, "mutation result")
    check(inventory == sources() and trees == lint(), "input drift")
    cpu = parse((HERE/CPU).read_bytes())
    check(cpu["commit"] == REV and cpu["status"]["rebuilt"] == 0, "CPU record")
    check([[r["off"]["base"], r["off"]["total"], r["on"]["total"]] for r in exact["layout"]]
          == cpu["layout_observations"], "CPU layout mismatch")
    data = dict(commit=REV, interpreter=sys.version, cuda_visible_devices="", bytecode="disabled",
                inputs_sha256=inventory, ast=trees, modes=modes, byte_identical=True,
                cpu_record_sha256=digest((HERE/CPU).read_bytes()), exact=exact, mutations=faults)
    return (json.dumps(data, sort_keys=True, indent=2)+"\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true")
    group.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = audit()
    outputs = {f: (HERE/f).read_bytes() for f in (*SCRIPTS, REPORT, CPU)}
    outputs[RECEIPT] = result
    manifest = "".join(f"{digest(payload)}  {name}\n" for name,payload in sorted(outputs.items())).encode()
    for name, raw in ((RECEIPT, result), (SUMS, manifest)):
        dest = HERE/name
        if args.check:
            check(dest.read_bytes() == raw, "receipt drift in " + name)
        else:
            dest.write_bytes(raw)
    print("R4 OK | 3 modes | 6 exits zero | no byte drift |",
          parse(result)["mutations"]["killed"], "assigned kills |", digest(result))


if __name__ == "__main__":
    main()
