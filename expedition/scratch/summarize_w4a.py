"""Read-only W4-A audit. Default Markdown summary, --all emits every JSON leaf as TSV."""
import ast
import hashlib
import json
import sys
from decimal import Decimal
from pathlib import Path

root = Path(__file__).resolve().parent / "lpi206_ml_campaign"
probe = root / "scripts/probe_w4a_homeostasis_nulls.py"
source = root / "w4a_results.json"
report = root / "SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md"
data = json.loads(source.read_bytes(), parse_float=Decimal)
digest = lambda file: hashlib.sha256(file.read_bytes()).hexdigest()
count = sum(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(probe.read_bytes())))
if count:
    raise RuntimeError(f"{count} bare asserts")
for name, expected in data["inputs"].items():
    if digest(root / name) != expected:
        raise RuntimeError(name)
for file in [*root.glob("w4a_r4_*.json"), *map(Path, sys.argv[1:] if "--all" not in sys.argv else [])]:
    if file.read_bytes() != source.read_bytes():
        raise RuntimeError(file)
    print("Matched", file)

def leaves(obj, path=""):
    if isinstance(obj, (list, dict)):
        for key, value in (enumerate(obj) if isinstance(obj, list) else obj.items()):
            leaves(value, f"{path}/{key}")
    else:
        print(path, obj, sep="\t")

def row(*values):
    print("|", " | ".join(map(str, values)), "|")

def header(*values):
    print()
    row(*values)
    row(*(["---"] * len(values)))

if "--all" in sys.argv:
    leaves(data)
    for file in (probe, source, report):
        if file.exists():
            print("sha256", file.name, digest(file), sep="\t")
    sys.exit()

print("### W4-A numeric audit\n")
print("Bare asserts", count, "· all four input hashes matched.\n")
for file in (probe, source):
    print("-", file.name, digest(file))
for tag, name in zip("QSH", ("qwen05","smollm2","hone")):
    m = data["models"][name]
    print("\n####", tag, name)
    mid = m["mid"]
    header("Middle statistic", *mid)
    for k in mid["trained"]:
        row(k, *(v.get(k,"—") for v in mid.values()))
    row("symmetric", *(1-v["skew"] for v in mid.values()))
    cut = m["mid_cut"]
    heads = [h for l in m["layers"][cut:-cut] for h in l["heads"]]
    print("\nMean skew after diagonal removal", sum(h["skew"]/(1-h["diag_pos"]-h["diag_neg"]) for h in heads)/len(heads))
    cloud = m["cloud"]["layers"]
    header("Cloud mean δ", *cloud[0]["real"])
    for kind in ("real","walk"):
        row(kind, *(sum(l[kind][k]["delta"] for l in cloud)/len(cloud) for k in cloud[0][kind]))
    keys = ["radius","out_norm","step","transverse","inflation","edit_gap"]
    header("Call", *keys)
    for i,l in enumerate(m["layers"]):
        row(i, *(l["norm"]["all"][k] for k in keys))
    swap = "without_in_norm" if tag=="H" else "unit_RMS"
    row(swap, *(m["entry"][swap][k] for k in keys))
    header("Call", "KL variant", "KL nats", "flip rate")
    for i,c in m["causal"].items():
        if i != "replay":
            for key,v in c.items():
                if key != "fit":
                    row(i,key,v["kl"],v["flip"])
