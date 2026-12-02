import subprocess, time, sys
# lean.yml has timeout-minutes: 330 and use-github-cache: false; the last 10
# successful runs of this workflow took 50-88 min, so an 8 min budget cannot
# observe completion. Poll every 20 s against an evidence-based horizon.
START = time.time()
DEADLINE = START + 75*60
TARGET = "Build and audit every result"
while True:
    p = subprocess.run(["gh","pr","checks","74","-R","Foundation-0/math0"],
                       capture_output=True, text=True)
    st = {}
    for l in p.stdout.splitlines():
        f = l.split("\t")
        if len(f) >= 2: st[f[0]] = f[1]
    tgt = st.get(TARGET, "absent")
    bad = {k:v for k,v in st.items() if v not in ("pass","skipping")}
    print("[%s +%dm] target=%s nonpass=%s" % (time.strftime('%H:%M:%S'),
          (time.time()-START)//60, tgt, bad), flush=True)
    if tgt == "pass" and not bad:
        print("RESULT=GREEN", flush=True); sys.exit(0)
    if tgt in ("fail","failure","cancelled","timed_out","action_required","startup_failure"):
        print("RESULT=FAILED:"+tgt, flush=True); sys.exit(2)
    if time.time() > DEADLINE:
        print("RESULT=TIMEOUT", flush=True); sys.exit(3)
    time.sleep(20)
