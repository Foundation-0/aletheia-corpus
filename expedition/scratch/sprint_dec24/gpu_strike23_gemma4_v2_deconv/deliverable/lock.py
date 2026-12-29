"""Persist the calibration decision, sidecar hashes and all preregistered code."""

import sys, subprocess
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from families import *

FREEZE = RES / "freeze.sha256"
SPLITS = ["wiki", "long", "math", "arc"]


def verify():
    subprocess.run(["sha256sum", "--quiet", "-c", str(FREEZE)], cwd=HERE, check=True)
    return read(RES / "selection.json")


def check_state(sel, tag):
    if tag not in ("A", "B3"):
        check(sha(TMP / (tag + ".safetensors")) == sel["hashes"][tag], tag)


def freeze():
    check(not FREEZE.exists(), "already frozen")
    from engine import slots, store, torch

    torch.set_num_threads(3)
    all_scores = record("rank_final")
    hyper = (
        record("rank_scales")["hyper"]
        | record("rank_tables")["hyper"]
        | all_scores["hyper"]
    )
    scores = record("rank_select")["selection"] | all_scores["selection"]
    parent, combined = selection()
    check(record("rank_norm")["parent"] == parent, "norm")
    wins = all(
        scores["plus_R"]["loss"] < v["loss"] for k, v in scores.items() if k != "plus_R"
    )
    winner = "plus_R" if wins else parent
    receipts = sorted(RES.glob("sweep_*.json")) + sorted(RES.glob("rank_*.json"))
    hashes = {}
    for f in receipts:
        note = read(f)
        check(
            note["cleanup_bytes"] == note["oom"] == 0
            and note["protocol"] == sha(HERE / "PROTOCOL.md"),
            "calibration receipt",
        )
        hashes.update(note["result"].get("hashes", {}))
    tags = ["A", "B3"] + flat(SCALE) + flat(LUT) + ["plus_R"]
    check(set(tags) == set(hyper) == set(hashes) | {"A", "B3"}, "coverage")
    for tag in tags:
        check_state(dict(hashes=hashes), tag)
    state = slots(winner)
    mirrors = {}
    for tag in ["A", "B3"]:
        ref = slots(tag)
        mirror = dict(state)
        rounded = 0
        for k, old in ref.items():
            if k == NORM:
                continue
            v = 2 * old.float() - state[k].float()
            check(torch.isfinite(v.half()).all(), "nonfinite mirror")
            rounded += int((v != v.half().float()).sum())
            mirror[k] = v.half()
        label = "null_" + tag
        mirrors[label] = dict(center=tag, rounded=rounded)
        hashes[label] = store(label, mirror)
        tags.append(label)
    result = dict(
        hyper=hyper,
        selection=scores,
        choices=choices(),
        source=source(),
        primary=parent,
        combined=combined,
        readout_wins=wins,
        BEST=winner,
        mirrors=mirrors,
        hashes=hashes,
        tags=tags,
    )
    save(RES / "selection.json", result)
    files = (
        receipts
        + [
            RES / "selection.json",
            RES / "protocol.sha256",
            RES / "inputs.json",
            HERE / "PROTOCOL.md",
        ]
        + list(HERE.glob("*.py"))
        + list(HERE.glob("*.sh"))
    )
    with FREEZE.open("x") as f:
        for item in sorted(files):
            print(sha(item), "", item.relative_to(HERE), file=f)
    verify()
    print("BEST", winner, "freeze", sha(FREEZE))


if __name__ == "__main__":
    freeze()
