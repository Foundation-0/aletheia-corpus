#!/usr/bin/env python3
import subprocess, os
RAW="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/raw/zoo_files"
p="Monolithic-Zoo-Audit-IT3-Topological-Periodic-Matrix-2026-12-26.md"
dest=os.path.join(RAW,p)
os.makedirs(os.path.dirname(dest),exist_ok=True)
subprocess.run(["curl","-sS","-f","-L","-o",dest,f"https://raw.githubusercontent.com/enuminous/papers/main/{p}"],check=True)
print("size",os.path.getsize(dest))
