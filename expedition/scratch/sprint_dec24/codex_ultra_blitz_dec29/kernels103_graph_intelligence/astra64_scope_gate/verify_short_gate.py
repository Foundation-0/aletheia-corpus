"""CPU-only check of the sealed short study. Run with -I -B, -I -O -B or -I -B -W error."""

from pathlib import Path
import sys, os, importlib.util

root = Path(__file__).resolve().parent
if importlib.util.find_spec("numpy") is None:
    py = str(Path.home() / ".venvs/aletheia-gpu/bin/python3")
    if sys.executable == py:
        raise RuntimeError("missing NumPy")
    os.execv(py, [py] + sys.orig_argv[1:])
sys.path.insert(0, str(root))
from checks64 import *
from tables64 import tables, get_tape
from diagnose64 import diagnostic_tables
from sweep64 import certify
from replay64 import texts


def manifest():
    known = set()
    for line in Path("SHA256SUMS.txt").read_text().splitlines():
        digest, filename = line.split("  ", 1)
        need(
            filename not in known
            and Path(filename).name == filename
            and sha(filename) == digest,
            "manifest mismatch " + filename,
        )
        known.add(filename)
    need(
        all(
            p.name in known
            for p in ROOT.iterdir()
            if p.is_file()
            and p.name not in ("SHA256SUMS.txt", "astra64_kernels103_scope_gate.log")
        ),
        "manifest coverage",
    )
    need(
        {
            "GPU_TEARDOWN.json",
            "STAGE1_VERDICT.json",
            "verify_short_gate.py",
            "mutate_short_gate.py",
            "KERNELS_103_COMMENT_DRAFT.md",
            "ASTRA64_KERNELS103_SCOPE_GATE_REPORT.md",
        }.issubset(known),
        "release incomplete",
    )


def study():
    pr = load("PREREGISTRATION.json")
    need(
        sha("PREREGISTRATION.json")
        == Path("PREREGISTRATION.sha256").read_text().split()[0],
        "registration",
    )
    for p, h in pr["hashes"].items():
        need(sha(p) == h, "source " + p)
    for p in ROOT.glob("*.py"):
        need(
            not any(
                isinstance(node, ast.Assert)
                for node in ast.walk(ast.parse(p.read_bytes()))
            ),
            "optimization-sensitive check",
        )
    need(not weights(), "weight files")
    guard_call(Path("models64.py").read_text())
    need(
        pr["splits"] == audit() and not set(fillers(1)).intersection(fillers(2)),
        "split check",
    )
    need(
        SEEDS == (24017, 24043, 24089)
        and tuple(pr["lengths"]) == LENS == (4096, 8192, 16384),
        "trial population",
    )
    check_lock(load("LOCK.json"), load("TEST_OPEN.json"), load("VALIDATION.json"))
    checks = load("CAUSALITY.json")
    for s in SEEDS:
        validate_checks(checks[str(s)])
        for p in (1, 2):
            crossing(list(pairs(s, p)))
            tape = get_tape(s, p)
            need(list(tape) == texts(s, p), "fixture order")
            for text, item in tape.items():
                provenance(text, item)
    decisions(load("STAGE1_VERDICT.json"))
    need(Path("CONSTRAINT_LIMITS.csv").read_bytes() == certify(), "second sweep")
    for p, expected in diagnostic_tables().items():
        need(Path(p).read_bytes() == expected, "link replay " + p)


def postrun():
    w = load("WORKER.json")
    g = load("GPU_TEARDOWN.json")
    need(all(g[k] == v for k, v in w.items()), "receipt")
    cleanup(g)
    need(
        g["start_ns"] > load("PREREGISTRATION.json")["registered_ns"]
        and g["end_ns"] > load("TEST_OPEN.json")["opened_ns"],
        "chronology",
    )
    for p, expected in tables().items():
        need(Path(p).read_bytes() == expected, "replay " + p)
    if Path("SHA256SUMS.txt").exists():
        manifest()


if __name__ == "__main__":
    os.chdir(ROOT)
    study()
    postrun()
    print(
        "PASS 3 seeds, 30 threshold searches, 6 arms, 216 uncached timings, ledger and retrieval replay, zero weights"
    )
