"""Verify the sealed result on CPU, including an alternative threshold sweep and ledger implementation."""

from pathlib import Path
import sys, os

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cpu66 import offline

offline()
from audit66 import *
from register66 import plan
from tables66 import study
from diagnostics66 import compare
from telemetry66 import hardware

MODES = ("-I -B", "-I -O -B", "-I -B -W error")
REPORT = "ASTRA66_KERNELS103_RESIDUAL_ADAPTER_REPORT.md"
DRAFT = "KERNELS_103_FOLLOWUP_DRAFT.md"
CHANGING = {"SHA256SUMS.txt", "astra66_kernels103_residual_adapter.log"}


def files():
    return sorted(
        p.name for p in ROOT.iterdir() if p.is_file() and p.name not in CHANGING
    )


def manifest_text():
    return "".join(sha(ROOT / f) + "  " + f + "\n" for f in files())


def verify_manifest():
    same((ROOT / "SHA256SUMS.txt").read_text(), manifest_text(), "manifest or coverage")


def foundation():
    for path in ROOT.rglob("*.py"):
        need(
            not any(
                isinstance(n, ast.Assert)
                for n in ast.walk(ast.parse(path.read_bytes()))
            ),
            "bare assert " + path.name,
        )
    need(not weights(), "weight files")
    source_contract((ROOT / "models66.py").read_text())
    seal = sha(ROOT / "PREREGISTRATION.json")
    same(
        (ROOT / "PREREGISTRATION.sha256").read_text(),
        seal + "  PREREGISTRATION.json\n",
        "preregistration",
    )
    pr = read("PREREGISTRATION.json")
    same(
        {k: v for k, v in pr.items() if k != "registered_ns"},
        plan(),
        "source and fixtures",
    )
    need(
        SEEDS == (24017, 24043, 24089)
        and LENS == (4096, 8192, 16384)
        and GOLD == (0, 0, 1, 2, 3, 3, 3),
        "design constants",
    )
    need(
        len(set(pr["audit"]["normalized"])) == 43
        and not any(pr["audit"]["overlap"].values()),
        "T2 overlaps",
    )
    names_all = [x.lower() for s in SEEDS for p in range(4) for x in names(s, p)]
    need(len(set(names_all)) == 1728, "names disjoint")
    for a, b in itertools.combinations(range(4), 2):
        need(set(fillers(a)).isdisjoint(fillers(b)), "held-out prose")
    lock = read("LOCK.json")
    for s in SEEDS:
        same(
            lock["parameters"][str(s)]["pointer"],
            load(PREV / "LOCK.json")["parameters"][str(s)]["pointer"],
            "pointer fingerprint",
        )
        need(len(pairs(s, 0)) == 3136, "training pairs")
    worker = read("WORKER.json")
    g = read("GPU_TEARDOWN.json")
    check_chronology(pr, lock, read("TEST_OPEN.json"), worker)
    cleanup(g)
    same({k: g[k] for k in worker}, worker, "teardown mismatch")
    need(
        not any(ROOT.glob("OOD58*"))
        and not (ROOT / "STAGE2.json").exists()
        and not read("STAGE1_VERDICT.json")["stage2"],
        "16K stop",
    )
    need(
        len(read("TIMINGS.json")) == 378
        and max(t["length"] for t in read("TIMINGS.json")) == 16384,
        "timed trials",
    )
    log = (ROOT / "WORKER.log").read_text()
    need(
        log.count("pointer validation") == 3
        and log.count("measured ") == 54
        and "decision SHORT_GATE_INFEASIBLE []" in log
        and "Traceback" not in log,
        "worker log",
    )
    need("self.stop.wait(.005)" in (SRC / "worker58.py").read_text(), "5 ms request")


def compare_files(expected):
    for filename, blob in expected.items():
        same((ROOT / filename).read_bytes(), blob, "recomputed " + filename)


def docs():
    from report66 import render

    d = (ROOT / DRAFT).read_text()
    need(
        not re.search(
            r"(?i)ASTRA|SOP[-_ ]?25|SPAN-PTR|3R_|RTX|NVIDIA|Qwen|Alibaba|Hugging ?Face|AMD|Intel|CUDA|NVML|/home/|~/|/mnt/|[–—]|\bT[12]\b|\bG[1-6]\b|\bOOD|240(17|43|89)",
            d,
        ),
        "external draft hygiene",
    )
    need(
        "Law-4" in (ROOT / REPORT).read_text()
        and "SHORT_GATE_INFEASIBLE" in (ROOT / REPORT).read_text(),
        "report coverage",
    )
    same((ROOT / REPORT).read_text(), render(), "report replay")
    m = read("MUTATIONS.json")
    need(
        m["killed"] == m["total"] == len(m["tests"]) >= 60
        and m["survivors"] == m["crashes"] == 0,
        "mutation results",
    )


def parity():
    rows = read("R4_PARITY.json")
    same(
        [(r["file"], r["mode"]) for r in rows],
        list(itertools.product(["mutate_astra66.py", "verify_astra66.py"], MODES)),
        "three modes",
    )
    for r in rows:
        need(
            r["exit"] == r["stderr_bytes"] == 0
            and re.fullmatch("[0-9a-f]{64}", r["stdout_sha256"]),
            "R4",
        )
    for group in [rows[:3], rows[3:]]:
        need(len({r["stdout_sha256"] for r in group}) == 1, "mode drift")
    m = json.dumps(read("MUTATIONS.json"), sort_keys=True, allow_nan=False) + "\n"
    same(
        hashlib.sha256(m.encode()).hexdigest(),
        rows[0]["stdout_sha256"],
        "mutations receipt",
    )
    same(
        hashlib.sha256((message() + "\n").encode()).hexdigest(),
        rows[3]["stdout_sha256"],
        "verification receipt",
    )


def message():
    return "PASS | 3 seeds | 12 independent validation sweeps | 42,336 matched decisions | 3,024 query replays | 378 NVML spans | SHORT_GATE_INFEASIBLE | WEIGHTS=0"


def verify(building=False):
    if not building:
        verify_manifest()
    foundation()
    compare_files(study())
    compare_files(compare())
    compare_files(hardware())
    docs()
    if not building:
        parity()
    need("torch" not in sys.modules and "pynvml" not in sys.modules, "CPU only")
    print(message())


if __name__ == "__main__":
    need(sys.argv[1:] in ([], ["--before-manifest"]), "options")
    verify(len(sys.argv) > 1)
