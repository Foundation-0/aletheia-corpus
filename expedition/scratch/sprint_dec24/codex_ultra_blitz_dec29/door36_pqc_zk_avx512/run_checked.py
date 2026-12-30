"""Run a single child job and record peak RSS, including the largest descendant."""
import os
import resource
import subprocess
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""
limit = 768*1024*1024
resource.setrlimit(resource.RLIMIT_AS,(limit,limit))
subprocess.run(sys.argv[1:],check=True)
r = resource.getrusage(resource.RUSAGE_CHILDREN)
print(f"PASS peak child RSS {r.ru_maxrss} KiB, per-process address space limit {limit} bytes")
