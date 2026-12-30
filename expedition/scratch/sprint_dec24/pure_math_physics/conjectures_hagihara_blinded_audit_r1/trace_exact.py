"""Observe the unchanged verifiers under CPython tracing, separate from their code."""
import ast
import contextlib
import hashlib
import io
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
SNAP = Path("[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/conjectures_hagihara_blinded_r1")
CANDIDATE = SNAP.joinpath("verify_conjectures_exact.py")
OWN = HERE.joinpath("independent_audit_hagihara.py")


def require(condition, msg):
    if not condition:
        raise RuntimeError(msg)


def audit_source(path):
    tree = ast.parse(path.read_bytes())
    for node in ast.walk(tree):
        require(not isinstance(node, (ast.Assert, ast.Div)), "division or assertion in "+path.name)
        if isinstance(node, ast.Constant):
            require(type(node.value).__name__ not in ("complex", "float"), "inexact literal")
        if isinstance(node, ast.Name):
            require(node.id not in ("float", "complex"), "inexact constructor")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(path):
    target = str(path)
    hits = 0
    events = {"call": 0, "line": 0, "return": 0, "exception": 0}
    count = 0
    kinds = ("float", "complex")

    def observe(frame, event, result):
        nonlocal count, hits
        if frame.f_code.co_filename != target:
            return None
        events[event] += 1
        if event == "return":
            count += 1
            if type(result).__name__ in kinds:
                hits += 1
        if frame.f_code.co_name != "<module>":
            for value in frame.f_locals.values():
                count += 1
                if type(value).__name__ in kinds:
                    hits += 1
        return observe

    saved = sys.argv
    sys.argv = [target]
    output = io.StringIO()
    rc = 0
    with contextlib.redirect_stdout(output):
        try:
            sys.settrace(observe)
            runpy.run_path(target, run_name="__main__")
        except SystemExit as exc:
            rc = exc.code
        finally:
            sys.settrace(None)
            sys.argv = saved
    data = output.getvalue().encode("utf-8")
    if path == CANDIDATE:
        require(data.endswith(b"ACCEPT: all 14 checks passed\n"), "candidate acceptance")
    else:
        require(json.loads(data)["status"] == "PASS", "independent acceptance")
    require(rc == 0 and hits == 0 and events["line"] > 1000 and count > 10000, "trace failed")
    return dict(events=events, direct_values_seen=count, float_or_complex_hits=hits,
                rc=rc, stdout_sha256=hashlib.sha256(data).hexdigest())


def main():
    scripts = [CANDIDATE, OWN, HERE.joinpath("adversarial_probe_hagihara.py"), Path(__file__)]
    hashes = {path.name: audit_source(path) for path in scripts}
    results = {path.name: run(path) for path in (CANDIDATE, OWN)}
    print(json.dumps(dict(source_sha256=hashes, traces=results), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
