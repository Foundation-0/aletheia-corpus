#!/usr/bin/env python3
"""Run each verifier in three interpreter modes at once and require byte-identical JSON."""
import hashlib
import json
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODES = {"-I -B": ["-I", "-B"], "-I -O -B": ["-I", "-O", "-B"], "-I -B -W error": ["-I", "-B", "-W", "error"]}
PROGRAMS = {
    "evid_cert_q/mutation_tests.py": "evid_cert_q/results/mutation_tests.json",
    "evid_cert_q/verify_sharp_inflation.py": "evid_cert_q/results/sharp_inflation.json",
    "certified_knn/certified_knn_oracle.py": "certified_knn/results/certified_knn_oracle.json",
}


def main():
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(5) as pool:
        def run(job):
            program, mode = job
            out = Path(tmp) / f"{Path(program).stem}{list(MODES).index(mode)}.json"
            done = subprocess.run([sys.executable, *MODES[mode], str(HERE / program), "--out", str(out)], capture_output=True, text=True)
            return done.returncode, done.stderr[-400:], out.read_bytes() if out.is_file() else b""
        jobs = [(p, m) for p in PROGRAMS for m in MODES]
        results = dict(zip(jobs, pool.map(run, jobs)))
    receipt, ok = {}, True
    for program, target in PROGRAMS.items():
        runs = [results[program, m] for m in MODES]
        same = len({r[2] for r in runs}) == 1 and all(r[0] == 0 and r[2] and not r[1] for r in runs)
        if same:
            report = json.loads(runs[0][2])
            same = (report.get("summary", {}).get("pass") is True if program.endswith("mutation_tests.py")
                    else report.get("status") == "VERIFIED")
        ok &= same
        receipt[program] = {"modes": list(MODES), "exit_codes": [r[0] for r in runs], "byte_identical": same,
                            "sha256": hashlib.sha256(runs[0][2]).hexdigest(), "output": target,
                            "mode_sha256": {mode: hashlib.sha256(r[2]).hexdigest() for mode,r in zip(MODES, runs)}}
        if same:
            (HERE / target).parent.mkdir(exist_ok=True)
            (HERE / target).write_bytes(runs[0][2])
        else:
            print([r[1] for r in runs], file=sys.stderr)
    (HERE / "R4_RECEIPT.json").write_text(json.dumps(receipt, indent=1, sort_keys=True) + "\n", encoding="ascii")
    for program, row in receipt.items():
        print(row["byte_identical"], row["exit_codes"], row["sha256"], program)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
