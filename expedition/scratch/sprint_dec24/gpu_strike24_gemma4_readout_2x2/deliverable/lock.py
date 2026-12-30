"""Freeze after fit. Test jobs must recheck all entries before scoring."""

from pathlib import Path
import sys, subprocess

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import *

FREEZE = HERE / "freeze.sha256"
SPLITS = ["wiki", "long", "math", "arc"]
SETS = ["FRESH", "DIAGNOSTIC_OLD_TEST"]
J = "J_local_80"
TAGS = [
    "A",
    "B3",
    J,
    "F0_R0",
    "F0_R0_grid",
    "F0_R05",
    "F05_R0",
    "F05_R05",
    "scalar",
    "null_A",
    "null_B3",
]


def verify():
    subprocess.run(["sha256sum", "--quiet", "-c", FREEZE], cwd=HERE, check=True)
    return read(RES / "selection.json")


def check_state(sel, tag):
    if tag not in ("A", "B3"):
        path = (OLD if tag == J else TMP) / (tag + ".safetensors")
        check(sha(path) == sel["hashes"][tag], tag)


def select():
    check(not FREEZE.exists(), "sealed")
    import engine as e

    e.torch.set_num_threads(3)
    job = read(RES / "norm.json")
    check(
        job["cleanup_bytes"] == job["oom"] == 0
        and job["protocol"] == sha(HERE / "PROTOCOL.md"),
        "fit",
    )
    check(int((RES / "norm.gpu_mib").read_text()) < 50, "teardown")
    orig = read(S23 / "results/selection.json")
    fit = job["result"]
    best = fit["BEST_KL"]
    hashes = {k: arm["sha256"] for k, arm in fit["arms"].items()}
    hashes[J] = orig["hashes"][J]
    parent = e.slots(J)
    for tag in hashes:
        check_state(dict(hashes=hashes), tag)
        state = e.slots(tag)
        check(
            set(state) == set(parent)
            and len(state) == 344
            and all(e.torch.equal(v, parent[k]) for k, v in state.items() if k != NORM),
            tag,
        )
    state = e.slots(best)
    for tag in ("A", "B3"):
        center = e.slots(tag)
        mirror = {
            k: (2 * v.float() - state[k].float()).half()
            for k, v in center.items()
            if k != NORM
        }
        check(all(v.isfinite().all() for v in mirror.values()), tag)
        mirror[NORM] = state[NORM]
        hashes["null_" + tag] = e.store("null_" + tag, mirror)
    controls = {x: {k: orig[x][k] for k in TAGS[:3]} for x in ("hyper", "selection")}
    save(
        RES / "selection.json",
        dict(
            BEST=best,
            BEST_KL=best,
            arms=fit["arms"],
            controls=controls,
            hashes=hashes,
            tags=TAGS,
            primary=J,
        ),
    )
    print(best, hashes[best])


def seal():
    check(not FREEZE.exists(), "sealed")
    sel = read(RES / "selection.json")
    check(read(RES / "storage.json")["winner"] == sel["BEST_KL"], "pack")
    for tag in TAGS:
        check_state(sel, tag)
    files = (
        list(HERE.glob("*.py"))
        + list(HERE.glob("*.sh"))
        + [HERE / "PROTOCOL.md"]
        + list(RES.glob("*"))
    )
    with FREEZE.open("x") as f:
        for p in sorted(files):
            print(sha(p), "", p.relative_to(HERE), file=f)
    verify()
    print("freeze", sha(FREEZE))


if __name__ == "__main__":
    {"select": select, "seal": seal}[sys.argv[1]]()
