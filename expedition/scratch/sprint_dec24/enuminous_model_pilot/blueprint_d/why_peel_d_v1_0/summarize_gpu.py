"""Print compact summaries of the GPU diagnostic results written to $TMPDIR."""
import json
import os
from pathlib import Path

TMP = Path(os.environ["TMPDIR"])
for name in ("parity", "grid", "gen"):
    p = TMP / f"why_peel_{name}.json"
    if not p.exists():
        print(f"MISSING {p}")
        continue
    r = json.loads(p.read_text())
    if name == "grid":
        print("=== GRID ===")
        print("baseline identity:", r["baseline_identity"])
        print("best 2param:", r["best_2param"])
        print("det recomputed:", r["det_recomputed"], "frozen:", r["det_frozen_L_cal"])
        print("gain_over_greedy:", r["gain_over_greedy"], "gain_2param:", r["gain_2param"],
              "fraction:", r["fraction_of_det_gain_captured_by_2param"],
              "residual per-layer:", r["residual_per_layer_gain"])
        print("second pass proposals/accepted:", r["second_pass_proposals"], r["second_pass_accepted"],
              "final L_cal:", r["second_pass_final_L_cal"],
              "improvement:", r["second_pass_improvement_over_det"])
        print("second pass accepted edits:")
        for item in r["second_pass_accepted_edits"]:
            print(" ", item["coord"], item["layer"], "alpha" if item["branch"] == 0 else "beta",
                  item["from_val"], "->", item["to_val"], round(item["L_cal"], 6))
        print("beyond pm01:", r["second_pass_beyond_pm01"])
        print("TOP 10 grid:")
        for g in sorted(r["grid"], key=lambda x: x["L_cal"])[:10]:
            print(" ", g["alpha"], g["beta"], round(g["L_cal"], 6))
        print("BOTTOM 3 grid:")
        for g in sorted(r["grid"], key=lambda x: x["L_cal"])[-3:]:
            print(" ", g["alpha"], g["beta"], round(g["L_cal"], 6))
        print("ALPHA=1.0 row:")
        for g in sorted((x for x in r["grid"] if x["alpha"] == 1.0), key=lambda x: x["beta"]):
            print(" ", g["alpha"], g["beta"], round(g["L_cal"], 6))
        print("BETA=1.0 row:")
        for g in sorted((x for x in r["grid"] if x["beta"] == 1.0), key=lambda x: x["alpha"]):
            print(" ", g["alpha"], g["beta"], round(g["L_cal"], 6))
    elif name == "parity":
        print("=== PARITY ===")
        for k, v in r.items():
            print(" ", k, ":", v)
    elif name == "gen":
        print("=== CAL_DIAG ===")
        for k, v in r["cal_diag"].items():
            print(" ", k, v)
        print("=== TRANSCRIPTS ===")
        for arm, items in r["transcripts"].items():
            print(f"\n--- {arm} ---")
            for key, item in items.items():
                print(f"[{key}] ({item['new_tokens']} tok) {item['completion']!r}")
