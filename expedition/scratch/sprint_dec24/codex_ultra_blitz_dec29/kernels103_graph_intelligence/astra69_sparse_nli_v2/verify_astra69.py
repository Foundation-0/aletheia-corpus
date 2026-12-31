"""Verify the sealed result on CPU, including an alternative threshold sweep and ledger implementation."""

from pathlib import Path
import sys, os

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cpu69 import offline

offline()
from audit69 import *
from register69 import plan
from tables69 import study,csvdata
from replay_folds69 import replay
from diagnostics69 import compare
from telemetry69 import hardware

MODES = ("-I -B", "-I -O -B", "-I -B -W error")
REPORT = "ASTRA69_KERNELS103_SPARSE_NLI_V2_REPORT.md"
DRAFT = "KERNELS_103_FOLLOWUP_DRAFT.md"
CHANGING = {"SHA256SUMS.txt", "astra69_sparse_nli_v2.log"}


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
    source_contract((ROOT / "models69.py").read_text())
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
        "T4 overlaps",
    )
    names_all = [x.lower() for s in SEEDS for p in range(6) for x in names(s, p)]
    need(len(set(names_all)) == 2592, "names disjoint")
    for a, b in itertools.combinations(range(6), 2):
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
    verdict = read("STAGE1_VERDICT.json")
    verdict_ok(verdict)
    check_escalation(verdict)
    same(set(read("CAUSALITY.json")),set(verdict["batteries"]),"causality coverage")
    need(pr["audit"]["chunks"]==336 and pr["audit"]["unique_names"]==432 and
        [seed_for(s,5) for s in SEEDS]==[291017,291043,291089],"T4 dimensions")
    need(len(read("NLI_CALLS.json"))>0,"empty invocation log")
    for name in ("PREREGISTRATION.json","PREREGISTRATION.sha256","LOCK.json","VALIDATION.json",
                 "TEST_OPEN.json","CAUSALITY.json","STAGE1_VERDICT.json","NLI_CALLS.json"):
        need((ROOT/name).stat().st_mode&0o222==0,"writable seal "+name)
    for part in PARTS[2:5]:
        old = load(PREV / "STAGE1_VERDICT.json")["batteries"]
        test = verdict["batteries"]
        for a in ("0a","4"):

            for s in SEEDS:
                k = f"{part}_{s}"
                same(restore(f"paths_{k}_{a}.json.gz"),restore(PREV/f"paths_{k}_{a}.json.gz"),"inherited event paths")
                for field in ("correct", "counts", "hops", "cut"):
                    same(
                        test[k]["arms"][a][field],
                        old[k]["arms"][a][field],
                        "reference " + field,
                    )
                same(
                    (test[k]["streams"], test[k]["contexts"]),
                    (old[k]["streams"], old[k]["contexts"]),
                    "historical context",
                )
    need(
        len(read("TIMINGS.json")) == 252
        and max(t["length"] for t in read("TIMINGS.json")) == 16384,
        "timed trials",
    )
    log = (ROOT / "WORKER.log").read_text()
    need(
        log.count("pointer validation") == 3
        and log.count("measured ") == 36
        and ("decision " + verdict["verdict"] + " " + str(verdict["stage2"])) in log
        and "Traceback" not in log,
        "worker log",
    )
    need("self.stop.wait(.005)" in (SRC / "worker58.py").read_text(), "5 ms request")


def check_escalation(verdict):
    if verdict["stage2"]:
        unlock=read("ESCALATION_UNLOCK.json")
        same(unlock["winner"],verdict["stage2"][0],"winner")
        same(unlock["verdict"],sha(ROOT/"STAGE1_VERDICT.json"),"verdict before unlock")
        same(unlock["lock"],sha(ROOT/"LOCK.json"),"unretuned lock")
        need((ROOT/"STAGE1_VERDICT.json").stat().st_mtime_ns <= unlock["unlocked_ns"] < read("WORKER.json")["end_ns"],"unlock chronology")
        info = read("STAGE2.json")
        same(
            info,
            dict(
                arms=verdict["stage2"],
                lock=sha(ROOT / "LOCK.json"),
                sha256=sha(ROOT / "STAGE2.json.gz"),
            ),
            "stage2 access",
        )
        data = restore("STAGE2.json.gz")
        need(len(data["timings"]) == 5 * len(verdict["stage2"]), "long spans")
    else:
        need(not any(ROOT.glob("OOD58*")) and not any(ROOT.glob("STAGE2*")) and not (ROOT/"ESCALATION_UNLOCK.json").exists(), "16K stop")


def compare_files(expected):
    for filename, blob in expected.items():
        same((ROOT / filename).read_bytes(), blob, "recomputed " + filename)


def docs():
    from report69 import render, external

    d = (ROOT / DRAFT).read_text()
    same(d, external(), "external draft replay")
    need(
        not re.search(
            r"(?i)Z[012]|Arm ?[04]|ledger48|ASTRA|SOP[-_ ]?[0-9]+|SPAN-PTR|3R_|RTX|NVIDIA|Qwen|Alibaba|Hugging ?Face|AMD|Intel|CUDA|NVML|/home/|~/|/mnt/|[–—]|\bT[1234]\b|\bG[1-6]\b|\bOOD|240(17|43|89)|2910(17|43|89)",
            d,
        ),
        "external draft hygiene",
    )
    need(
        all(term in (ROOT/REPORT).read_text() for term in ("Layer A","Layer B","Layer C","board only","Z2v2_OOF","Z2v2_InSample"))
        and read("STAGE1_VERDICT.json")["verdict"] in (ROOT / REPORT).read_text(),
        "report coverage",
    )
    same((ROOT / REPORT).read_text(), render(), "report replay")
    m = read("MUTATIONS.json")
    need(
        m["killed"] == m["total"] == len(m["tests"]) >= 180
        and m["survivors"] == m["crashes"] == 0,
        "mutation results",
    )


def parity():
    rows = read("R4_PARITY.json")
    same(
        [(r["file"], r["mode"]) for r in rows],
        list(itertools.product(["mutate_astra69.py", "verify_astra69.py"], MODES)),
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
    return (
        "PASS | 3 seeds | 12 OOF replays | 51 independent validation sweeps | 84,672 matched decisions | 6,048 query replays | 252 short NVML spans | "
        + read("STAGE1_VERDICT.json")["verdict"]
        + " | WEIGHTS=0"
    )


def fold_results():
    lock=read("LOCK.json")
    rows=[row for s in SEEDS for row in replay(s,lock["parameters"][str(s)])]
    return {"OOF_REPLAY.csv":csvdata(rows)}

def verify(building=False):
    if not building:
        verify_manifest()
    foundation()
    compare_files(fold_results())
    compare_files(study())
    compare_files(compare())
    compare_files(hardware())
    docs()
    if not building:
        parity()
    import torch
    need(not torch.cuda.is_initialized() and not os.environ["CUDA_VISIBLE_DEVICES"] and "transformers" not in sys.modules, "CPU only")
    print(message())


if __name__ == "__main__":
    need(sys.argv[1:] in ([], ["--before-manifest"]), "options")
    verify(len(sys.argv) > 1)
