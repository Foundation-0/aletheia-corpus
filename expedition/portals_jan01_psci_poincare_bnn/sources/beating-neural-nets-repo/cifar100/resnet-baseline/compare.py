"""Recount every model and check the files used at inference. Standard library only."""

import argparse
import csv
import gzip
import hashlib
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
HL = HERE.parent / "no-imports" / "results"
RESULTS = HERE / "results"
SPLITS = {"val": 5000, "test": 10000}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def table(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def columns(directory):
    rows = {s: [] for s in SPLITS}
    with gzip.open(directory / "predictions.csv.gz", "rt") as f:
        reader = csv.DictReader(f)
        for row in reader:
            rows[row.pop("split")].append(row)
    out = {}
    for split, group in rows.items():
        require(len(group) == SPLITS[split], f"image count, {split}")
        out[split] = {key: [int(r[key]) for r in group] for key in group[0]}
        for name, values in out[split].items():
            if name != "source_row":
                require(0 <= min(values) and max(values) < 100, f"invalid class in {name}")
        require(len(set(out[split]["source_row"])) == len(group), "duplicate image")
    return out


def count(labels, predictions):
    return sum(a == b for a, b in zip(labels, predictions, strict=True))


def percent(correct, n):
    return f"{correct / n:.2%}"


def score_rows(directory, data, verify_files=True):
    sizes = {}
    for r in table(directory / "payloads.tsv"):
        if verify_files:
            path = directory.parent / r["file"]
            require(path.stat().st_size == int(r["bytes"]), f"wrong size for {path}. Check git lfs pull.")
            require(digest(path.read_bytes()) == r["sha256"], f"checksum, {path}")
        key = r["split"], r["model"]
        sizes[key] = sizes.get(key, 0) + int(r["bytes"])

    for (split, model), size in sizes.items():
        group = data[split]
        pred, labels = bytes(group[model]), group["label"]
        n = len(labels)
        correct = count(labels, pred)
        row = {
            "split": split,
            "model": model,
            "deployed_bytes": str(size),
            "correct": str(correct),
            "images": str(n),
            "top1": percent(correct, n),
            "prediction_sha256": digest(pred),
        }
        if model + "_torch" in group:
            reference = bytes(group[model + "_torch"])
            row.update(torch_top1=percent(count(labels, reference), n), torch_sha256=digest(reference))
        yield row


def verify(directory):
    data = columns(directory)
    scores = list(score_rows(directory, data, verify_files=directory == RESULTS))
    require(scores == table(directory / "scores.tsv"), f"sizes, scores or predictions differ in {directory}")
    return {(r["split"], r["model"]): r for r in scores}, data


def comparison():
    nets, neural = verify(RESULTS)
    heuristics, hl = verify(HL)
    for split in SPLITS:
        for key in ("source_row", "label"):
            require(neural[split][key] == hl[split][key], f"unmatched {key}")
    scores = {**nets, **heuristics}
    predictions = {s: {**neural[s], **hl[s]} for s in SPLITS}
    return scores, predictions


def replay(split, query, models, data, reference=None):
    for name in models:
        weights = HERE / "weights" / split / name
        with query.open("rb") as images:
            if reference is None:
                command = ["sh", "-c", 'exec "$0" 3<"$1"', str(HERE / "run"), str(weights)]
            else:
                command = [str(reference.resolve()), str(weights)]
            pred = subprocess.check_output(command, stdin=images)
        require(pred == bytes(data[split][name]), f"replay mismatch for {name}")
        print(f"Replayed {split}/{name}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", nargs=2, metavar=("val|test", "QUERY_X"))
    parser.add_argument("--reference", type=Path, metavar="BINARY",
                        help="Use the reference.c checker for --replay on a CPU without AMX")
    args = parser.parse_args()
    if args.reference and not args.replay:
        parser.error("--reference requires --replay")
    scores, data = comparison()
    nets = [model for (s, model), r in scores.items() if s == "test" and "torch_top1" in r]
    if args.replay:
        split, path = args.replay
        replay(split, Path(path), nets, data, args.reference)

    print("| Classifier | Validation bytes | Validation | Test bytes | Test |")
    print("| --- | ---: | ---: | ---: | ---: |")
    rows = (r for (s, _), r in scores.items() if s == "test")
    for test in sorted(rows, key=lambda r: int(r["deployed_bytes"])):
        model = test["model"]
        val = scores["val", model]
        print(
            f"| {model} | {int(val['deployed_bytes']):,} | {val['top1']} "
            f"| {int(test['deployed_bytes']):,} | {test['top1']} |"
        )
