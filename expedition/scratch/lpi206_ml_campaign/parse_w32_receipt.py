import json, pathlib
p = pathlib.Path("[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26d_clean_lock/receipt.json")
d = json.loads(p.read_text(encoding="utf-8"))
for r in d.get("runs", []):
    print(f"=== {r['arm']} (params={r['params']}, sites={r['sites']}, ns={r['ns']}) ===")
    for k, v in sorted(r.get("metrics", {}).items()):
        print(f"  {k}: {v}")
