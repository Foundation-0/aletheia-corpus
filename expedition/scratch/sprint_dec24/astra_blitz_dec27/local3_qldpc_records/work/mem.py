import sys,subprocess,resource,time,os
t=time.monotonic()
p=subprocess.run(sys.argv[1:])
print(f'{os.path.basename(sys.argv[1])} RC={p.returncode} peak_KiB={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} elapsed={time.monotonic()-t:.2f}',flush=True)
sys.exit(p.returncode)
