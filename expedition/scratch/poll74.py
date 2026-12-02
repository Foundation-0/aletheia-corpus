import subprocess, time, sys
DEADLINE = time.time() + 8*60
TARGET = "Build and audit every result"
while True:
    p = subprocess.run(["gh","pr","checks","74","-R","Foundation-0/math0"],
                       capture_output=True, text=True)
    lines = [l for l in p.stdout.splitlines() if l.strip()]
    st = {}
    for l in lines:
        f = l.split("\t")
        if len(f) >= 2: st[f[0]] = f[1]
    tgt = st.get(TARGET, "absent")
    fails = [k for k,v in st.items() if v not in ("pass","skipping")]
    print(f"[{time.strftime('%H:%M:%S')}] target={tgt} nonpass={fails}", flush=True)
    if tgt == "pass":
        print("RESULT=GREEN", flush=True); sys.exit(0)
    if tgt in ("fail","failure","cancelled","timed_out","action_required"):
        print("RESULT=FAILED:"+tgt, flush=True); sys.exit(2)
    if time.time() > DEADLINE:
        print("RESULT=TIMEOUT", flush=True); sys.exit(3)
    time.sleep(20)
