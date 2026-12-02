import json, os, re, subprocess

ROOT = os.getcwd()
M1 = "track-s254-aletheia-micromodels/m1_homing_cx"
VERD = re.compile(r"AUDIT_VERDICT:\s*(PASS|CONDITIONAL|FAIL)(?!\s*\|)")

v = json.load(open(os.path.join(ROOT, M1, "STAGE_M1_VERDICT.json"), encoding="utf-8"))
print("=== VERDICT KEY SECTIONS ===")
for k in ("kg1", "kg2", "kg3", "kg4", "promoted", "model_manifest", "int8_parity",
          "latency_stdlib", "calibration", "data_integrity", "shuffled_null",
          "test_state_distribution", "val_state_distribution"):
    print(k, "=", json.dumps(v.get(k), sort_keys=True))
print("test_table =", json.dumps(v["test_table"], sort_keys=True))
print("per_seed_val =", json.dumps([{"model": s["model"], "val_mean": s["val_auroc_mean"],
      "val_t4": s["val_auroc_t4"], "val_t8": s["val_auroc_t8"], "stall": s["stall_slice"]}
      for s in v["per_seed"]]))

print("\n=== VIBE (JSON array) ===")
txt = open(os.path.join(ROOT, "scratch/M1_BLIND_AUDIT_vibe.log"), encoding="utf-8").read()
entries = json.loads(txt[txt.find("["):])
texts = ["\n".join(b.get("text", "") for b in e.get("content", []) if b.get("type") == "text")
         for e in entries if e.get("type") == "message" and e.get("role") == "assistant"]
print("assistant_messages:", len(texts))
print("--- FINAL ---")
print(texts[-1] if texts else "NONE")
print("--- P0/P1/P2 lines in earlier messages ---")
for t in texts[:-1]:
    for ln in t.splitlines():
        if re.search(r"\bP[012]\b", ln):
            print(ln)

print("\n=== MUSE (JSONL stream) ===")
cands, chunks, ptypes = [], {}, set()
def walk(o):
    if isinstance(o, str):
        if VERD.search(o):
            cands.append(o)
    elif isinstance(o, dict):
        for x in o.values():
            walk(x)
    elif isinstance(o, list):
        for x in o:
            walk(x)
for line in open(os.path.join(ROOT, "scratch/M1_BLIND_AUDIT_muse.log"), encoding="utf-8"):
    line = line.strip()
    if not line.startswith("{"):
        continue
    try:
        rec = json.loads(line)
    except ValueError:
        continue
    pt = rec.get("payload_type", "")
    ptypes.add(pt)
    p = rec.get("payload", {})
    walk(p)
    if pt == "task.lifecycle.output":
        ev = p.get("event", {})
        chunks.setdefault(p.get("task_id"), []).append(ev.get("chunk", ""))
if cands:
    seen, uniq = set(), []
    for c in cands:
        if c not in seen:
            seen.add(c)
            uniq.append(c)
    print("verdict-bearing strings:", len(uniq))
    print("--- FINAL ---")
    print(uniq[-1])
else:
    print("NO direct verdict string; payload_types:", sorted(ptypes))
    for tid, cs in chunks.items():
        joined = "".join(cs)
        if VERD.search(joined):
            print("--- FINAL (joined chunks", tid, ") ---")
            print(joined)

def run(name, cmd, env=None):
    print("\n=== MECHANICAL:", name, "===")
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=180, env=env, cwd=ROOT)
        print("exit_code:", p.returncode)
        print(p.stdout)
        if p.stderr.strip():
            print("STDERR:", p.stderr[-4000:])
    except subprocess.TimeoutExpired:
        print("TIMEOUT after 180s")

env = dict(os.environ, CUDA_VISIBLE_DEVICES="")
run("test_homing_cx.py", ["python3", "-I", "-B", os.path.join(M1, "test_homing_cx.py")], env)
env2 = dict(env, PYTHONPATH=os.path.join(ROOT, "publish/aletheia-s168-velocity-engine"))
run("audit-check --safety-scan",
    ["python3", "-B", "-m", "aletheia", "audit-check", M1, "--safety-scan"], env2)
