"""Regenerate or verify the two deterministic suites and their byte receipts."""

import argparse
import ast
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.environ.update(CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1")
MODES = ("-I -B", "-I -O -B", "-I -B -W error")
TOOLS = {"benchmark_phase1.py": "BENCHMARK_PHASE1.json",
         "verify_phase1.py": "VERIFY_PHASE1.json", "mutate_phase1.py": "MUTATIONS_PHASE1.json"}


def check(ok, label):
    if not ok:
        raise ValueError(label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pack(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode()


def lint():
    paths = sorted(ROOT.rglob("*.py"))
    check(not any(ROOT.rglob("__pycache__")) and not any(ROOT.rglob("*.pyc")), "bytecode present")
    for p in paths:
        rel = p.relative_to(ROOT)
        tree = ast.parse(p.read_bytes(), filename=str(rel))
        for n in ast.walk(tree):
            banned = (isinstance(n, (ast.Assert, ast.Div))
                      or isinstance(n, ast.Constant) and type(n.value) in (float, complex)
                      or isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                      and n.func.id in ("float", "complex"))
            check(not banned, f"{rel} line {getattr(n, 'lineno', '?')} unsafe arithmetic or assertion")
    return {"files": [str(p.relative_to(ROOT)) for p in paths], "bare_asserts": 0,
            "violations": [], "pycache_free": True}


def run(program, flags, *args, invalid=False):
    child = subprocess.run([sys.executable, *flags.split(), program, *args],
                           capture_output=True, cwd=ROOT, timeout=900)
    if invalid:
        check(child.returncode == 2 and not child.stdout and child.stderr
              and b"Traceback" not in child.stderr, program + " CLI")
    else:
        check(child.returncode == 0 and not child.stderr, program + " " + flags + " failed\n"
              + (child.stderr or child.stdout)[-800:].decode(errors="replace"))
    return child.stdout


def run_checks(write):
    before = lint()
    # This runs the 65 checks and 79 mutation probes freshly under each mode.
    legacy_output = run("n0sys/run_r4.py", MODES[0], "--write" if write else "--check")
    check(json.loads(legacy_output.splitlines()[-1])["ok"], "legacy parity")
    legacy = json.loads(ROOT.joinpath("R4_PHASE0_RECEIPT.json").read_bytes())
    check(legacy["modes"] == list(MODES) and legacy["gates_ok"], "legacy gates")
    outputs = {}
    for program in [*TOOLS, "run_r4.py"]:
        for args in [("--bogus",), ("-h", "--bogus")]:
            run(program, MODES[0], *args, invalid=True)
    for tool, filename in TOOLS.items():
        trials = [run(tool, mode) for mode in MODES]
        check(trials[0] == trials[1] == trials[2], tool + " byte parity")
        check(pack(json.loads(trials[0])) == trials[0], tool + " canonical JSON")
        outputs[filename] = trials[0]

    bench, verify, mutants = [json.loads(outputs[path]) for path in TOOLS.values()]
    check(bench["phase0"] == {"checks": 65, "mutants": 79, "ok": True}, "sealed checks")
    check(bench["gates"] == {f"KG-{k}": True for k in range(1, 6)}, "kill gates")
    check(verify["ok"] and not verify["failed"] and verify["checks"] > 0 and
          verify["benchmark_sha256"] == sha(outputs["BENCHMARK_PHASE1.json"]), "oracle coverage")
    check(mutants["ok"] and mutants["total"] == mutants["killed"] == len(mutants["mutations"])
          and mutants["total"] >= 40 and all(m["status"] == "killed" for m in mutants["mutations"].values())
          and not any(mutants[k] for k in ("survivors", "misattributed", "crashes")), "mutation audit")
    check(before == lint(), "source inventory changed")
    summary = {"modes": list(MODES), "scope": bench["scope"], "gates": bench["gates"],
               "phase0": bench["phase0"], "phase0_receipt_sha256": sha(ROOT.joinpath("R4_PHASE0_RECEIPT.json").read_bytes()),
               "phase1": {"checks": verify["checks"], "graphs": verify["graphs"],
                          **{k: mutants[k] for k in ("total", "killed", "survivors", "misattributed", "crashes")}},
               "lint": before, "strict_cli": True, "gates_ok": True,
               "tools": {tool: {"stdout_sha256": [sha(outputs[path])] * len(MODES),
                                "byte_identical": True, "stderr_empty": True} for tool, path in TOOLS.items()}}
    outputs["R4_RECEIPT.json"] = pack(summary)
    return outputs


def manifest(outputs):
    # Exclude the manifest itself, the report that quotes its digest and
    # unrelated workspace material. Cover every source, fixture and receipt.
    files = {str(p.relative_to(ROOT)): p.read_bytes() for p in ROOT.rglob("*")
             if p.is_file() and (p.suffix in {".py", ".json"} or p.parent.name == "docs"
                                 or p.name in {"INTERFACE_CONTRACT.md", "README.md", "SHA256SUMS_PHASE0.txt"})}
    files.update(outputs)
    return "".join(f"{sha(data)}  {path}\n" for path, data in sorted(files.items())).encode()


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--check", action="store_true", help="read-only replay (default)")
    parser.add_argument("--write", action="store_true", help="regenerate receipts")
    if len(sys.argv) > 2:
        parser.error("only one option is permitted")
    args = parser.parse_args()
    outputs = run_checks(args.write)
    outputs["SHA256SUMS.txt"] = manifest(outputs)
    for name, content in outputs.items():
        if args.write:
            ROOT.joinpath(name).write_bytes(content)
        check(ROOT.joinpath(name).read_bytes() == content, "mismatch " + name)
    print(json.dumps(dict(ok=True, files=len(outputs["SHA256SUMS.txt"].splitlines()),
                          sums_sha256=sha(outputs["SHA256SUMS.txt"]),
                          receipt_sha256=sha(outputs["R4_RECEIPT.json"])), sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(str(exc))
