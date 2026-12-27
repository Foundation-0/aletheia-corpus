import json, sys
from pathlib import Path
p = Path(sys.argv[1])
d = json.loads(p.read_text())
print("top_keys:", sorted(d.keys()))
for k in ("run_status", "final_verdict", "status", "verdict", "kg_verdict", "kg_summary"):
    if k in d:
        print(f"{k}: {d[k]}")
if "kg_validation" in d or "validation" in d:
    v = d.get("kg_validation") or d.get("validation")
    print("validation:", json.dumps(v, sort_keys=True)[:1200])
for k in ("seeds", "per_seed", "results", "arms", "benchmarks", "decode_benchmarks"):
    if k in d:
        obj = d[k]
        print(f"section {k}: type={type(obj).__name__} len={len(obj)}")
        if isinstance(obj, dict):
            for sk, sv in list(obj.items())[:8]:
                if isinstance(sv, dict):
                    brief = {ak: av for ak, av in sv.items() if not isinstance(av, (list, dict)) or len(str(av)) < 120}
                    print(f"  [{sk}]: {json.dumps(brief, sort_keys=True)[:220]}")
        elif isinstance(obj, list):
            for item in obj[:6]:
                if isinstance(item, dict):
                    brief = {ak: av for ak, av in item.items() if not isinstance(av, (list, dict)) or len(str(av)) < 120}
                    print(f"  item: {json.dumps(brief, sort_keys=True)[:220]}")
