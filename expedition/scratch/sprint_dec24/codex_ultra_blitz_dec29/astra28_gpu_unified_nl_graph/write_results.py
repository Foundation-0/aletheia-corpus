"""Regenerate derived products from immutable evidence. CPU only."""
from pathlib import Path
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT))
import run_r4
import verify_audit as audit


def write(files):
    for name,data in files.items():
        Path(name).write_bytes(data)


if __name__=='__main__':
    tables,m,files,stdout=audit.build()
    write(files)
    Path('r4').mkdir(exist_ok=True)
    run_r4.run(write=True)
    write(audit.final_files(tables,m,stdout))
    Path('SHA256SUMS').write_bytes(audit.manifest())
    subprocess.run(['sha256sum','--quiet','-c','SHA256SUMS'],check=True)
    print(stdout.decode().strip())
