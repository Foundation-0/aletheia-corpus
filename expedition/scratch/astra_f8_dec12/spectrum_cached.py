"""Replay unmodified driver using recorded list-sixths stdout, all other binaries live."""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess

base = Path(__file__).resolve().parent
verify = base / "wt/results/six-speed-spectrum/verify.py"
manifest = dict(json.loads(verify.with_name("primes.json").read_text()))
root = base / "producer"
real = subprocess.check_output
producer = "f3e75c907ff8459e94a603d80be31ef727352128bc1165c4173d698fd0258852"
stream = hashlib.sha256()
seen = set()


def replay(argv, *args, **kwargs):
    if Path(argv[0]).name != "list":
        return real(argv, *args, **kwargs)
    if argv[1:] != ["--list-sixths"] or hashlib.sha256(Path(argv[0]).read_bytes()).hexdigest() != producer:
        raise ValueError("producer identity")
    p = int(kwargs["input"])
    data = (root / str(p)).read_bytes()
    if data.count(b"\n") != manifest[p] or p in seen:
        raise ValueError("row count")
    if p in (223, 227, 229, 233, 239, 251) and data != real(argv, *args, **kwargs).encode():
        raise ValueError("producer comparison")
    stream.update(data)
    seen.add(p)
    return data.decode("ascii")


subprocess.check_output = replay
runpy.run_path(str(verify), run_name="__main__")
if seen != set(manifest):
    raise ValueError("prime coverage")
print("recorded producer", len(seen), sum(manifest.values()), stream.hexdigest())
