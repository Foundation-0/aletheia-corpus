"""Build derived evidence, then seal and repeat the full R4 clone test."""

from pathlib import Path
import os, sys, time, tarfile

os.environ.update(WEIGHTS="0", CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", PYTHONDONTWRITEBYTECODE="1")
if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0, str(Path(__file__).resolve().parent))
from report58 import *
from manifest58 import *
from run_r4 import suite
from mutate_study58 import exercise, success


def cleanup():
    heads = {p: h for p, h in obj("LOCK.json")["artifacts"].items() if p.endswith(".pt")}
    if Path("CLEANUP.json").exists():
        check(obj("CLEANUP.json") == heads and not weight_files(), "cleanup receipt")
        return
    check(sorted(weight_files()) == sorted(map(Path, heads)), "unexpected weights")
    for p, h in heads.items():
        check(digest(p) == h, "frozen archive")
    for p in heads:
        Path(p).unlink()
    dump("CLEANUP.json", heads)


def complete(tables):
    cleanup()
    handle_tables(tables, True)
    m = exercise()
    print("mutation result", m, flush=True)
    success(m)
    dump("MUTATIONS.json", m)
    seal()
    captures = suite(core=True)
    print("core parity passed", time.time(), flush=True)
    dump("R4_PARITY.json", captures)
    summarize(tables, obj("LOCK.json"), m, 3)
    handle_tables({s: tables[s] for s in ("GATES", "GATE_CRITERIA")}, True)
    Path("ASTRA58_GPU_REPORT.md").write_text(document(tables, m))
    seal()
    check(suite() == captures, "complete R4 divergence")
    print("final parity passed", time.time(), flush=True)
    files = verify_manifest() + ["SHA256SUMS"]
    with tarfile.open("ASTRA58_GPU.tar.gz", "w:gz", compresslevel=3) as archive:
        for f in files:
            info = archive.gettarinfo(f)
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            with open(f, "rb") as stream:
                archive.addfile(info, stream)
    with tarfile.open("ASTRA58_GPU.tar.gz", "r:gz") as archive:
        check(archive.getnames() == files, "tar inventory")
        for f in files:
            with archive.extractfile(f) as stream:
                check(sha(stream.read()) == digest(f), "tar content")
    print("release complete", len(files), "files", time.time(), flush=True)


def wait_for(path):
    while not Path(path).is_file() or not Path(path).stat().st_size:
        time.sleep(0.5)


def watch():
    # CPU reconstruction can overlap later seeds. Clone verification always
    # reconstructs all results from scratch, independent of this initial pass.
    data = []
    for s in SEEDS:
        wait_for("raw/new" + str(s) + ".cut1.gz")
        time.sleep(1)
        print("auditing", s, time.time(), flush=True)
        data.append(per_seed(s))
        print("verified seed", s, time.time(), flush=True)
    wait_for("raw/test_instruct.post_mib")
    # The launcher records a separate done flag after deciding on optional Base.
    wait_for(".cache/schedule.done")
    print("all workers closed", time.time(), flush=True)
    return aggregate(data)


if __name__ == "__main__":
    no_weights()
    complete(watch() if sys.argv[1:] == ["--watch"] else derive())
