from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import hashlib,json,subprocess,re
from collections import Counter
root=Path('deliverable')
def sha(f):
 return hashlib.sha256(f.read_bytes()).hexdigest()
def log(name):
 return Path(name+'.log').read_text()
def verified(ok):
 if not ok:raise ValueError('evidence check')
r=json.loads((root/'sources.json').read_text())['families']
names=[f"n{x['n']}k{x['k']}"for x in r]
success=re.findall('^Matched (n[0-9]+k[0-9]+)$',log('full')+log('slow')+log('lifts'),re.M)
verified(Counter(names)==Counter(success))
verified(log('build').count('does not depend on any axioms')==len(names)+6 and 'depends on axioms:' not in log('build'))
for name in names:verified(f"'Rulers.{name}' does not depend on any axioms" in log('build'))
for key in ['build','fresh','oracle','full','slow','lifts']:verified(log(key).strip().endswith('rc 0'))
verified('replaying Rulers with --fresh' in log('fresh'))
verified(log('gate').count('0 failure(s), 0 warning(s)')==3)
verified(not (root/'lean/.lake').exists())
p=root/'verification.txt'
s=p.read_text().split('4. Recorded checks')[0]+'''4. Recorded checks

Lean 4.37.1, Init only. All 34 existence theorems and six supporting
lemmas have empty axiom reports. The build and fresh replay each exited 0.
The local checks used two logical CPUs at most. Memory below is sampled
resident size for each process tree. The maximum observed for these checks
was below 2 GiB. The two search logs for the row method cover 28 and two
families respectively. The modular search accounts for four more.

Independent verification
'''+log('oracle')+'\nProof build\n'+log('build')+'\nFresh check\n'+log('fresh')+'\nRow search\n'+log('full')+log('slow')+'\nModular search\n'+log('lifts')+'\nProse checks\n'+log('gate').replace('deliverable/','')
p.write_text(s)
files=sorted([x for x in root.rglob('*') if x.is_file() and x.name!='SHA256SUMS'])
for f in files:
 verified(not f.is_symlink() and not any(x.startswith('.') or x=='__pycache__' for x in f.parts))
 b=f.read_text()
 for pattern in ['/home/',chr(8212),'local23','local30','ASTRA_']:verified(pattern not in b)
manifest=root/'SHA256SUMS'
manifest.write_text(''.join(f'{sha(f)}  {f.relative_to(root)}\n'for f in files))
arc=Path('difference-triangle-bounds.zip')
with ZipFile(arc,'w',compression=ZIP_DEFLATED) as z:
 for f in sorted(files+[manifest]):
  info=ZipInfo(f.as_posix(),(2026,12,27,0,0,0))
  info.external_attr=0o100644<<16
  z.writestr(info,f.read_bytes(),compress_type=ZIP_DEFLATED,compresslevel=9)
dest=Path('tmp')/('extract-'+sha(arc)[:12])
dest.mkdir()
with ZipFile(arc) as z:
 verified(z.testzip() is None)
 z.extractall(dest)
for where,folder in [('place',root),('extracted',dest/root)]:
 result=subprocess.run(['sha256sum','-c','SHA256SUMS'],cwd=folder,stdout=subprocess.PIPE,check=True,text=True)
 Path(where+'.log').write_text(result.stdout)
 verified(result.stdout.count(': OK')==len(files))
 print(where,len(files),'verified')
verified(sha(manifest)==sha(dest/manifest))
print('manifest',sha(manifest),'archive',sha(arc),arc.stat().st_size)
Path('archive-path').write_text(str(dest/root))
