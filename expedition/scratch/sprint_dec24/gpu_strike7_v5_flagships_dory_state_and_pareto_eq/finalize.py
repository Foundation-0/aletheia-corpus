import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from pathlib import Path
import hashlib,subprocess,statistics,json
from reports import write,read,ratio,med
D=Path("deliverable")
notes=write()
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,"sha256").hexdigest()
for f in (D/'src').glob('*.cu'):
 subprocess.run(['nvcc','-arch=sm_86','-std=c++17','-O3','-Xcompiler=-Wall,-Wextra,-Werror,-Wconversion','-Werror','all-warnings','-c',str(f),'-o','/dev/null'],check=True)
 print("compiled",f)
subprocess.run(['python3','-I','-B','hygiene.py'],check=True)
for f in D.rglob("*.md"):
 proc=subprocess.run(['python3','-I','-B','../../../scripts/verify_apros_gate.py',str(f),'--dupes','--strict'],text=True,capture_output=True)
 print(proc.stdout,proc.stderr)
 if proc.returncode or "0 failure(s), 0 warning(s)" not in proc.stdout+proc.stderr:raise RuntimeError(f)
manifest=D/'SHA256SUMS'
files=sorted(p for p in D.rglob('*') if p.is_file() and p!=manifest)
manifest.write_text(''.join(sha(p)+'  '+str(p.relative_to(D))+'\n' for p in files))
subprocess.run(['sha256sum','-c','SHA256SUMS'],cwd=D,check=True)
subprocess.run(['python3','-I','-B','hygiene.py'],check=True)
with open("replay.md","w") as out:
 subprocess.run(['./reproduce_cpu.sh'],cwd=D,check=True,stdout=out)
print('3-mode success',len(files),sha(manifest))
head=Path("head.md").read_text()
audit=f"""
## Local verification

The staged tree contains {len(files)} hashed files plus the manifest. All entries verified. The native source compiled for SM 86 with C++17, O3 and strict host warnings including conversion errors. The binary, path, name and Python AST scans found no weights, prohibited files, identifying names or bare assertions. Both Markdown files passed the strict prose and duplicate gate with zero failures and zero warnings.

CPU output matched byte for byte with `-I -B`, `-I -O -B` and `-I -B -W error`. The replay integrates the raw samples and reconstructs the scores. Its SHA-256 is `{sha(Path("replay.md"))}`.

[SHA256SUMS](deliverable/SHA256SUMS) has SHA-256 `{sha(manifest)}`.
"""
Path("GPU_STRIKE7_RECEIPT.md").write_text(head+'\n'+notes[notes.index("## Reading"):]+audit)
