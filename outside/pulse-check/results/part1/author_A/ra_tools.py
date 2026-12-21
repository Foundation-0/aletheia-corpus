"""Author A, section 4.3: run the corpus tools four ways on the COPY, hash outputs, scan the AST.
Usage: python3 -I -B ra_tools.py <corpus_copy_root> <python_exe> <track_key>
track_key in s19a s19b s19c s19d. Prints one JSON document. No bare assert."""
import ast
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT, PY, TRACK = sys.argv[1], sys.argv[2], sys.argv[3]
BASE = os.path.join(ROOT, "torus-knot-analysis")
DIRS = {"s19a": "track-s19a-torus-activity-tomography", "s19b": "track-s19b-torus-content-weaving",
        "s19c": "track-s19c-zone-b-fuzzer", "s19d": "track-s19d-aletheia-v21-magnetic-field-upgrades"}
MODES = [("m1", ["-I", "-B"], {}), ("m2", ["-I", "-O", "-B"], {}), ("m3", ["-I", "-B", "-W", "error"], {}),
         ("m4", ["-I", "-B"], {"PYTHONHASHSEED": "42"})]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def run(d, script, args, flags, extra_env):
    env = {"PATH": os.environ.get("PATH", ""), "PYTHONDONTWRITEBYTECODE": "1", "TMPDIR": os.environ.get("TMPDIR", "")}
    env.update(extra_env)
    try:
        p = subprocess.run([PY] + flags + [script] + args, cwd=d, env=env, capture_output=True, timeout=900)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -999, b"", b"TIMEOUT"


def test_summary(err, out):
    t = (err + out).decode("utf-8", "replace")
    m = re.search(r"Ran (\d+) tests? in", t)
    ran = int(m.group(1)) if m else None
    skipped = None
    ms = re.search(r"skipped=(\d+)", t)
    skipped = int(ms.group(1)) if ms else 0
    warn = len(re.findall(r"Warning", t))
    ok = bool(re.search(r"^OK", t, re.M))
    return {"ran": ran, "skipped": skipped, "warning_lines": warn, "ok_line": ok, "tail": t.strip().split("\n")[-3:]}


def scan_ast(path):
    b = open(path, "rb").read()
    src = b.decode("utf-8")
    tree = ast.parse(src)
    asserts = []
    boolops = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts.append(node.lineno)
        if isinstance(node, ast.BoolOp):
            boolops += 1
    return {"bytes": len(b), "lines_lf": b.count(b"\n"), "crlf": b.count(b"\r\n"), "bare_cr": b.count(b"\r"),
            "asserts_all": len(asserts), "assert_lines": asserts[:20], "boolop_nodes": boolops,
            "sha256": sha(b)}


def main():
    d = os.path.join(BASE, DIRS[TRACK])
    names = sorted(os.listdir(d))
    res = {"track": TRACK, "dir": DIRS[TRACK], "files": {}, "runs": []}
    for n in names:
        p = os.path.join(d, n)
        if os.path.isfile(p):
            if n.endswith(".py"):
                res["files"][n] = scan_ast(p)
            else:
                b = open(p, "rb").read()
                res["files"][n] = {"bytes": len(b), "lines_lf": b.count(b"\n"), "sha256": sha(b)}
    py = [n for n in names if n.endswith(".py")]
    tests = [n for n in py if n.startswith("test_")]
    cert = [n for n in names if n.endswith("_certificate.json")]
    plan = []
    if TRACK in ("s19a", "s19b"):
        audit = [n for n in py if n.endswith("_audit.py")][0]
        plan.append((audit, ["--standalone", "--json"], "standalone"))
        plan.append((audit, ["--check", cert[0]], "check"))
        plan.append((tests[0], [], "tests"))
    elif TRACK == "s19c":
        fz = [n for n in py if n == "zone_b_fuzzer.py"][0]
        plan.append((fz, ["--standalone", "--json"], "standalone"))
        plan.append((tests[0], [], "tests"))
    else:
        for n in sorted(py):
            if not n.startswith("test_"):
                plan.append((n, ["--self-test", "--json"], "selftest"))
        plan.append((tests[0], [], "tests"))
    certbytes = open(os.path.join(d, cert[0]), "rb").read() if cert else None
    for script, args, kind in plan:
        row = {"script": script, "args": args, "kind": kind, "modes": {}}
        for mname, flags, env in MODES:
            rc, out, err = run(d, script, args, flags, env)
            m = {"rc": rc, "stdout_sha256": sha(out), "stdout_bytes": len(out), "stderr_sha256": sha(err), "stderr_bytes": len(err)}
            if kind == "tests":
                m["tests"] = test_summary(err, out)
            if kind in ("standalone",) and certbytes is not None:
                m["stdout_equals_cert_bytes"] = (out == certbytes)
            if kind in ("check", "selftest"):
                m["stdout_head"] = out.decode("utf-8", "replace")[:120] if kind == "check" else None
            row["modes"][mname] = m
        hs = set(v["stdout_sha256"] for v in row["modes"].values())
        rcs = set(v["rc"] for v in row["modes"].values())
        row["identical_stdout_all_modes"] = len(hs) == 1
        row["rc_all_zero"] = rcs == {0}
        res["runs"].append(row)
    sys.stdout.write(json.dumps(res, sort_keys=True, indent=1) + "\n")


main()
