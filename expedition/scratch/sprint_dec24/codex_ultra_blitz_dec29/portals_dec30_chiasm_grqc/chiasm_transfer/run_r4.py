"""Verify isolated gate, test suite and 512K branch replay in all R4 modes."""
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODES = (("-I","-B"), ("-I","-O","-B"), ("-I","-B","-W","error"))
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES="", HIP_VISIBLE_DEVICES="", ROCR_VISIBLE_DEVICES="")


def hashes(paths):
    return {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


def main():
    sources = sorted(HERE.glob("*.py"))
    bad = [(p.name,n.lineno) for p in sources for n in ast.walk(ast.parse(p.read_bytes()))
           if isinstance(n,ast.Assert)]
    if bad:
        raise ValueError(bad)
    report = dict(bare_asserts=len(bad), files=hashes(sources), python=sys.version.split()[0], modes={})
    first = None
    for flags in MODES:
        def call(name):
            return subprocess.check_output([sys.executable,*flags,str(HERE/name)],env=ENV,cwd=HERE)
        stdout = call("ascertainment_gate.py")
        checked = json.loads(call("test_gate.py"))
        if checked != hashes([HERE/k for k in checked]):
            raise ValueError("CLI / checked replay disagreement")
        ledger = call("replay_512k.py")
        records = dict(products=checked | hashes([HERE/key for key in
                       ("TRIALS_512K.csv","REQUIRED_512K.json","LEDGER_512K.json")]),
                       stdout_sha256=hashlib.sha256(stdout+ledger).hexdigest())
        if first is not None and first != records:
            raise ValueError("R4 mismatch")
        first = records
        report["modes"][" ".join(flags)] = records
        print(" ".join(flags), "passed", flush=True)
    report["identical"] = True
    (HERE/"R4_PARITY.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")


if __name__ == "__main__":
    main()
