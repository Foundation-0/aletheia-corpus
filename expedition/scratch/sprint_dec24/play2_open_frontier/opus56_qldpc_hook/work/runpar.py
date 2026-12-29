import sys,subprocess,shlex,concurrent.futures as f
n=int(sys.argv[1]);t=float(sys.argv[3]) if len(sys.argv)>3 else 55
def go(c):
    try: r=subprocess.run(c,shell=True,capture_output=True,text=True,timeout=t);return f'$ {c}\n{r.stdout}{r.stderr[-600:]}rc={r.returncode}'
    except subprocess.TimeoutExpired as e: return f'$ {c}\n{(e.stdout or b"").decode()} TIMEOUT'
with f.ThreadPoolExecutor(n) as p:
    for o in p.map(go,[l.strip().replace('\\"','"') for l in open(sys.argv[2]) if l.strip()]): print(o,flush=True)
