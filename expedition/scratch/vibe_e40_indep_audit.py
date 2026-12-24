import json
import math
from pathlib import Path

SNAP = Path.home() / ".cache" / "aletheia-snaps" / "tubeguard_pr182_audit"
STUDY = SNAP / "siliquant" / "studies" / "wilkinson-tubeguard-unification"
R1A = json.loads((STUDY / "receipts" / "tubeguard_1a_siligoedel_receipt.json").read_text(encoding="utf-8"))
R1B = json.loads((STUDY / "receipts" / "tubeguard_1b_qwen4_moe_receipt.json").read_text(encoding="utf-8"))

print("=== R1A TOP-LEVEL KEYS ===", list(R1A.keys()))
print("=== R1B TOP-LEVEL KEYS ===", list(R1B.keys()))

def dump_compact(obj, prefix="", max_depth=3):
    if max_depth <= 0:
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if isinstance(v, (dict, list)):
                if isinstance(v, list) and len(v) > 5:
                    print(f"{prefix}{k}: list[{len(v)}]")
                elif isinstance(v, dict) and len(v) > 15:
                    print(f"{prefix}{k}: dict[{len(v)} keys: {list(v.keys())[:6]}...]")
                    dump_compact(v, prefix + "  ", max_depth - 1)
                else:
                    print(f"{prefix}{k}:")
                    dump_compact(v, prefix + "  ", max_depth - 1)
            else:
                print(f"{prefix}{k}: {v!r}")
    elif isinstance(obj, list):
        for i, item in enumerate(obj[:5]):
            print(f"{prefix}[{i}]: {item!r}" if not isinstance(item, (dict, list)) else f"{prefix}[{i}]:")
            if isinstance(item, (dict, list)):
                dump_compact(item, prefix + "  ", max_depth - 1)

print("\n--- R1A NVML & META ---")
for k in ["experiment", "timestamp_utc", "hardware", "gpu_name", "wall_time_s", "nvml", "nvml_telemetry", "telemetry", "summary", "verdicts"]:
    if k in R1A:
        print(f"R1A[{k}]:", json.dumps(R1A[k], indent=2)[:1200])

print("\n--- R1B NVML & META ---")
for k in ["experiment", "timestamp_utc", "hardware", "gpu_name", "wall_time_s", "nvml", "nvml_telemetry", "telemetry", "summary", "verdicts"]:
    if k in R1B:
        print(f"R1B[{k}]:", json.dumps(R1B[k], indent=2)[:1200])
