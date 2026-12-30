"""Compare the numerical archive to the source witnesses."""

import csv
import hashlib
import json
from pathlib import Path


root = Path(__file__).resolve().parent
with (root / "private" / "input-map.tsv").open() as f:
    inputs = {row["key"]: row for row in csv.DictReader(f, delimiter="\t")}


def source(name):
    link = inputs[name]
    data = (root / link["relative"]).read_bytes()
    if hashlib.sha256(data).hexdigest() != link["sha256"]:
        raise SystemExit("changed source data")
    return json.loads(data)


def store(name, data):
    raw = (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()
    if raw != (root / name).read_bytes():
        raise SystemExit("seed mismatch")
    print("Exact input reconstruction agrees")


pair = source("results/legendre/LP147.json")
graph = source("witnesses/turan_K23_56.json")
extra = source("results/LP195.json")
store(
    "seeds.json",
    dict(
        vk=source("results/directions.json")["kv"]["sos"],
        extra=[extra["a"], extra["b"]],
        weights={
            str(w): source("results/W184_" + str(w) + ".json")["words"]
            for w in [171, 173, 175, 179]
        },
        ramsey=source("witnesses/ramsey_5_5_42.json")["matrix"],
        pair=[pair["a"], pair["b"]],
        graph=graph["matrix"],
        squares=source("results/landau.json")["156"]["sos"],
        measures=source("results/dual_0.json")["segments"],
    ),
)
