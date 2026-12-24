"""Evaluate only the scoped claims; the historical Lean theorem is not an empirical gate."""
import json
from fractions import Fraction as F
from pathlib import Path


def evaluate(root):
    def load(name):
        return json.loads((root/name).read_text())
    q, c, r = load("oracle.json"), load("cpu.json"), load("recall.json")["results"]
    kib = Path("/sys/devices/system/cpu/cpu0/cache/index3/size").read_text().strip()
    if not kib.endswith("K"):
        raise ValueError("unknown local LLC unit")
    le = int(kib[:-1])*1024
    core = c["serialized_core_bytes"]
    hot = core+c["native_lut_bytes"]
    test = {
        "unbounded_voronoi_and_finite_bijection": q["geometry"]["inequalities"] == 2400000
        and q["geometry"]["roundtrips"] == 65536 and q["geometry"]["max_dot"] <= q["geometry"]["bound"],
        "payload_exact_2bpw": c["payload_bytes"]*8 == 2*122159104,
        "serialized_core_le_29p6_MiB": core <= F(296, 10)*2**20,
        "native_core_and_lut_strictly_inside_local_L3": hot < le,
        "native_core_and_lut_strictly_inside_32MiB": hot < 32*2**20,
        "gaussian_RD_target": F(q["laws"]["gaussian"]["ratio_ternary"]) <= F(929, 1920),
        "e8_beats_both_scalars_all_three_laws": all(F(x["ratio_ternary"]) < 1 and F(x["ratio_int2"]) < 1
                                                    for x in q["laws"].values()),
    }
    for t in ("8192", "16384"):
        v = r[t]
        test[f"h8_no_kill_{t}"] = not v["h8_kill_triggered"]
        test[f"h8_promotion_{t}"] = v["h8_promotion"]
        test[f"beats_shuffled_{t}"] = v["needle"]["e8"] > v["needle"]["shuffled"]
        test[f"four_orthogonal_patch_composition_{t}"] = (v["needle"]["e8"] == v["needle"]["solo"]
                                                          and v["unload_max"] <= 1e-6)
    return dict(tests=test, verdict="PASS" if all(test.values()) else "FALSIFY",
                local_L3_bytes=le, minimum_native_core_working_bytes=hot)


if __name__ == "__main__":
    print(json.dumps(evaluate(Path(__file__).resolve().parent), indent=2))
