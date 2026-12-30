"""Extract upstream results read-only. This optional audit needs the expedition tree."""
from pathlib import Path
from hashlib import sha256
import json
from math import isclose

root = Path(__file__).resolve().parents[2]
doors = root / "portals_dec29_gln_pnp/shtuka_legs_door"
digests = {}


def read(pattern):
    path, = root.glob(pattern)
    data = path.read_bytes()
    digests[str(path.relative_to(root))] = sha256(data).hexdigest()
    return data


def receipt(key):
    path = doors.relative_to(root) / f"door{key}*/gpu/STAGE1_VERDICT.json"
    return json.loads(read(str(path)))


a,b,c = (receipt(key) for key in ("8b", "23", "26"))
for obj in (a,b,c):
    if obj["smoke"] or obj["gpu"] != "NVIDIA GeForce RTX 3080 Laptop GPU":
        raise ValueError("unexpected receipt")
growth = {}
for seed, rows in b["C"].items():
    ref = rows["differential"]
    growth[seed] = dict(shock=ref["shock"], compared=b["comparisons"]["growth"][seed])
    for arm, cmp in growth[seed]["compared"].items():
        if (ref["train"]["steps"]-rows[arm]["train"]["steps"] != cmp["step_advantage"]
            or not isclose(ref["validation_bpb"]-rows[arm]["validation_bpb"],cmp["delta_bpb"])):
            raise ValueError("growth comparison")
pure, rope = "CSp1_LogDet_Pure","Control_RoPE_Transformer"
for length, row in c["speed"].items():
    for metric in ("tok_s","energy_tok_per_j"):
        if not isclose(row[pure][metric]/row[rope][metric], c["comparisons"]["pure_over_rope"][length][metric]):
            raise ValueError("speed comparison")

for f in ("door19*/verification.out","door25*/schemes_door25.json",
          "door26*/triton_csp1_scan.py", "door8b*/PREREG_*md", "door23*/PREREG_*md",
          "door26*/PREREG_*md"):
    read(str(doors.relative_to(root)/f))
for f in ("gpu_strike18*/deliverable/lut4.py", "gpu_strike18*/SHIP_LFM3*md",
          "gpu_strike21*/deliverable/lut4.py", "gpu_strike21*/ASTRA_GPU*md",
          "m1_max_peer_pingpong/raw/kernels_46_peer_comment.md",
          "m1_max_peer_pingpong/raw/kernels_47_peer_comment.md",
          "m1_max_peer_pingpong/raw/kernels_49_peer_comment.md"):
    read(f)
s49 = root.parents[1] / "track-s49-rtx3080-siliquant-a16-cuda-tomography/RTX3080_SILIQUANT_A16_REPORT.md"
digests["../../"+str(s49.relative_to(root.parents[1]))] = sha256(s49.read_bytes()).hexdigest()
out = dict(sha256_relative_to_sprint_dec24=digests,
           door8b=dict(wall=[v["wall_ratio"] for v in a["comparisons"]["KG-3"]],
                       group=a["comparisons"]["KG-4"]),
           door23=dict(gates=b["gates"],growth=growth),
           door26=dict(gates=c["gates"],ratios=c["comparisons"]["pure_over_rope"],
                       bpb_vs_controls=c["comparisons"]["bpb_candidate_minus_control"],
                       pure_s4_L1024={k:v[pure]["scores"]["1024"] for k,v in c["groups"]["S4"].items()}))
print(json.dumps(out, sort_keys=True, indent=2, allow_nan=False))
