import json, pathlib

p = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_gpu_scale/gpu_run_r1/cdqi_1m_gpu_results.json")
d = json.loads(p.read_text())
print("GATES:", json.dumps(d["gates"], sort_keys=True))
for r in d["records"]:
    arm = r["arm"]
    seed = r["seed"]
    dense = r.get("dense") or {}
    lens = sorted(dense.keys(), key=int)
    vals = []
    for L in lens:
        m = dense[L]["macro"]
        t = dense[L].get("tasks", {})
        ts = "/".join(f"{k[:3]}:{v['accuracy']:.2f}" for k, v in sorted(t.items()))
        vals.append(f"L{L}={m:.3f}({ts})")
    wd = r.get("wd") or {}
    wd_s = ""
    if "1024" in wd:
        chk = wd["1024"].get("checks", [])
        if chk:
            pr = sum(c["pruned"] for c in chk)
            cl = sum(c["clusters"] for c in chk)
            vi = sum(c["violations"] for c in chk)
            wd_s = f" WD1024={pr}/{cl}(v={vi})"
    print(f"s={seed} {arm:10s} | " + " | ".join(vals) + wd_s)
