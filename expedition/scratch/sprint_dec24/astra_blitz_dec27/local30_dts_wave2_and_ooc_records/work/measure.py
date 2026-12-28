import time,sys,os,subprocess,resource
cmd=sys.argv[1:]
p=subprocess.Popen(cmd)
peak=0;threads=0;start=time.monotonic()
while p.poll() is None:
    todo=[p.pid]
    rss=0
    for pid in todo:
        try:
            for tid in os.listdir(f'/proc/{pid}/task'):
                for c in open(f'/proc/{pid}/task/{tid}/children').read().split():
                    if int(c) not in todo:todo.append(int(c))
            for line in open(f'/proc/{pid}/status'):
                if line.startswith('VmRSS:'):rss+=int(line.split()[1])
        except (FileNotFoundError,ProcessLookupError): pass
    peak=max(rss,peak)
    if rss>1900*1024:
        for pid in reversed(todo):
            try:os.kill(pid,9)
            except ProcessLookupError:pass
        print('resource stop',file=sys.stderr)
        break
    time.sleep(.025)
rc=p.wait()
print('elapsed %.3f s, sampled tree RSS %d KiB, max process %d KiB, rc %s'%(time.monotonic()-start,peak,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,rc))
sys.exit(rc)
