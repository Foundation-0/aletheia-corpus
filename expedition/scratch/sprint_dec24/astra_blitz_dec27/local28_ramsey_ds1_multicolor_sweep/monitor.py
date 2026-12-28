import os,sys,time,subprocess
os.sched_setaffinity(0,{0,1})
t0=time.monotonic()
p=subprocess.Popen(sys.argv[1:],start_new_session=True)
peak=0
def rss(pid):
    try:
        with open(f'/proc/{pid}/statm') as f: pages=int(f.read().split()[1])
        children=[]
        for thread in os.listdir(f'/proc/{pid}/task'):
            try:
                with open(f'/proc/{pid}/task/{thread}/children') as f: children.extend(f.read().split())
            except (FileNotFoundError,ProcessLookupError): pass
        return pages*4+sum(rss(q) for q in children)
    except (FileNotFoundError,ProcessLookupError):return 0
while p.poll() is None:
    val=rss(p.pid)
    peak=max(val,peak)
    if peak>1850000:
        os.killpg(p.pid,9)
        print('RSS cutoff',file=sys.stderr)
        break
    time.sleep(.025)
rc=p.wait()
print('rc',rc,'RSS high sample (KiB)',peak,'elapsed',round(time.monotonic()-t0,2),file=sys.stderr)
sys.exit(rc)
