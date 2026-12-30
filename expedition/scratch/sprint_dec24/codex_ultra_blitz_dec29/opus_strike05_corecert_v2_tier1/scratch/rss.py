"""Run a command, then print its exit code, wall time and peak child RSS (KiB)."""
import resource, subprocess, sys, time
t0 = time.monotonic()
p = subprocess.run(sys.argv[1:])
dt = time.monotonic() - t0
print(f"EXIT={p.returncode} ELAPSED_S={int(dt)} PEAK_CHILD_RSS_KIB={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}", flush=True)
sys.exit(p.returncode)
