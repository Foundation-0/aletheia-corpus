import time,resource,sys,subprocess
t=time.time()
p=subprocess.run(sys.argv[1:])
z=resource.getrusage(resource.RUSAGE_CHILDREN)
print(f'elapsed {time.time()-t:.3f}, peak {z.ru_maxrss} KiB, cpu {z.ru_utime:.2f}u {z.ru_stime:.2f}s, rc {p.returncode}',flush=True)
sys.exit(p.returncode)
