"""Check the review sources, run the original tests and reject actual source mutants."""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys


def main():
    here = Path(__file__).resolve().parent
    base = here.parents[3] / "astra-w3o-solved-conjectures"
    source = base / "repo/results/brown-mol"
    for name in ("THRESHOLD.md", "threshold.py", "test_threshold.py"):
        if (source/name).read_bytes() != (here/name).read_bytes():
            raise ValueError(f"review source changed: {name}")
    args = [sys.executable, "-I", "-B"] + ["-O"]*sys.flags.optimize
    for option in sys.warnoptions:
        args.extend(["-W", option])
    old = subprocess.check_output([*args, source/"check.py"])
    if json.loads(old) != json.loads((source/"check-output.json").read_bytes()):
        raise ValueError("1001-vertex regression")
    transcript = b"".join(subprocess.check_output([*args, p]) for p in
                          (source/"threshold.py", source/"test_threshold.py",
                           base/"verification/mutations.py"))
    if sha256(transcript).hexdigest() != "1de254f3ce4115c6a23f15f68139173ebb0b77a19e34c65c47531c5e09e0a011":
        raise ValueError("unexpected threshold transcript")
    sys.stdout.buffer.write(transcript)


if __name__ == "__main__":
    main()
