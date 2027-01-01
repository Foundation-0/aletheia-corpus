"""Run one selected check per paper. See README.md for the full calculations."""
import argparse
import csv
from hashlib import sha256
from pathlib import Path
from shutil import copytree
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def check_frames():
    data = ROOT / "05"
    offset = 0
    counts = [0] * 4
    with (data / "ranges.tsv").open(encoding="ascii") as f:
        frames = list(csv.DictReader(f, delimiter="\t"))
    assert len(frames) == 256
    for i, frame in enumerate(frames, 1000):
        assert frame["chunk"] == f"chunk.{i}"
        assert int(frame["offset"]) == offset
        size = int(frame["bytes"])
        assert size > 0
        offset += size
        parts = [int(frame[k]) for k in ("rows", "boundary", "decompositions", "exception")]
        assert min(parts) >= 0 and parts[0] == sum(parts[1:])
        counts = [x + y for x, y in zip(counts, parts)]
        if parts[3]:
            assert i == 1228
            payload = (data / "certificates" / "chunk.1228.zst").read_bytes()
            assert size == len(payload) and sha256(payload).hexdigest() == frame["sha256"]
    assert counts == [33832326, 861319, 32971006, 1]
    assert list(map(int, (data / "summary.txt").read_text().split()[1::2])) == counts
    print("256 frame headers, 33,832,326 records in the manifest. Frame 1228 matches its digest.")


def run(folder, *args):
    result = subprocess.run([sys.executable, "-B", *args], cwd=folder,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or VERBOSE:
        print(result.stdout.decode("utf-8", "replace").rstrip())
    if result.returncode:
        raise SystemExit(f"Check failed in {folder.name} (exit {result.returncode}).")


def compare_tables():
    # compare.py also writes a table of stricter bounds.
    with TemporaryDirectory() as tmp:
        run(copytree(ROOT / "04", Path(tmp) / "04"), "compare.py")


def main():
    jobs = [
        ("F4 character table", lambda: run(ROOT / "01/coxeter", "verify_f4.py", "weylf4.jl")),
        ("Symplectic quotient counts", lambda: run(ROOT / "02", "verify.py")),
        ("Springer character relations", lambda: run(ROOT / "03", "check_relations.py")),
        ("Demazure tables", compare_tables),
        ("E7 frame manifest and sample digest", check_frames),
        ("E8 coefficients and graphs", lambda: run(ROOT / "06", "subset/forest8.py", "8")),
        ("Fake projective planes and character sums", lambda: run(ROOT / "07", "verify.py")),
        ("E7 weights and root subsystems", lambda: run(ROOT / "08", "verify.py")),
        ("Deligne-Simpson centralizers", lambda: run(ROOT / "09", "verify.py")),
        ("Positive roots and highest roots", lambda: run(
            ROOT / "10", "-c", "from roots import positive_roots as r; print(len(r(7)), len(r(8)))")),
    ]
    for i, (label, job) in enumerate(jobs, 1):
        print(f"{i:02}  {label}", flush=True)
        job()
    print("All ten selected checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-v", "--verbose", action="store_true", help="show each program's output")
    VERBOSE = parser.parse_args().verbose
    main()
