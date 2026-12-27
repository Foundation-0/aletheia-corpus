#!/usr/bin/env python3
"""Rebuild, recheck and falsify the benchmark suite on CPU."""
import os
import subprocess
import sys
import time
from pathlib import Path

def main():
    root = Path(__file__).resolve().parent
    start = time.monotonic_ns()
    for task in ("engine_tests.py","generate_grid_certs.py","mutation_tests.py"):
        before = time.monotonic_ns()
        subprocess.run([sys.executable,"-I","-B","-W","error",str(root/task)],check=True,
                       env=dict(os.environ,CUDA_VISIBLE_DEVICES=""))
        print(task,(time.monotonic_ns()-before)//1_000_000,"ms",flush=True)
    print("Total wall time",(time.monotonic_ns()-start)//1_000_000,"ms")

if __name__=="__main__":
    main()
