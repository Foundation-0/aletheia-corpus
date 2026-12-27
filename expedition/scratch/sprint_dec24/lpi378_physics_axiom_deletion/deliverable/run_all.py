#!/usr/bin/env python3
"""Run the verifier in three interpreter modes and require byte-identical receipts.

Also scans both Python files for bare asserts and float literals. With --write the agreed receipt
is stored as receipt.json; without it the stored receipt must match.
"""
import ast
import hashlib
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def fail(text):
    raise RuntimeError(text)


def scan(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            fail(f"{name}:{node.lineno}: bare assert")
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            fail(f"{name}:{node.lineno}: float literal")
        if isinstance(node, ast.Name) and node.id == "float":
            fail(f"{name}:{node.lineno}: float conversion")


def main():
    for name in ("verify_axiom_deletion.py", "run_all.py"):
        scan(name)
    print("source scan: no bare assert, no float")
    script = os.path.join(HERE, "verify_axiom_deletion.py")
    with tempfile.TemporaryDirectory() as tmp:
        outs = [os.path.join(tmp, f"{i}.json") for i in range(len(MODES))]
        procs = [subprocess.Popen([sys.executable, *m, script, "--out", o],
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                 for m, o in zip(MODES, outs)]
        for m, p in zip(MODES, procs):
            text = p.communicate()[0].strip()
            print(f"python3 {' '.join(m)}: exit {p.returncode}: {text}")
            if p.returncode:
                fail("verifier failed")
        blobs = []
        for o in outs:
            with open(o, "rb") as fh:
                blobs.append(fh.read())
    if len(set(blobs)) != 1:
        fail("receipts differ between modes")
    print("three receipts byte-identical, sha256", hashlib.sha256(blobs[0]).hexdigest())
    stored = os.path.join(HERE, "receipt.json")
    if sys.argv[1:] == ["--write"]:
        with open(stored, "wb") as fh:
            fh.write(blobs[0])
        print("receipt.json written")
    else:
        with open(stored, "rb") as fh:
            if fh.read() != blobs[0]:
                fail("stored receipt.json differs")
        print("stored receipt.json matches")


if __name__ == "__main__":
    main()
