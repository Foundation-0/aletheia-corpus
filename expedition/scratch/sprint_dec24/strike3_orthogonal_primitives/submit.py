import subprocess,sys,json,base64,zlib,os
from pathlib import Path
assert os.environ.get('CUDA_VISIBLE_DEVICES')==''
stages=sys.argv[1:] or ['check','A','B3a','C','B3b','profile']
names='main.py common.py scope.py scope.cu learned.py equilibrium.py bayes.py counters.py faults.py operator_audit.json'.split()
files={p:Path(p).read_text() for p in names}
payload=base64.b64encode(zlib.compress(json.dumps(files).encode(),9)).decode()
bootstrap="""import os,tempfile,json,zlib,base64,sys
os.chdir(tempfile.mkdtemp())
for f,b in json.loads(zlib.decompress(base64.b64decode('%s'))).items(): open(f,'w').write(b)
os.execvp('timeout',['timeout','-k','5','%s','python','-Bu','main.py']+sys.argv[1:])"""%(payload,os.getenv('STRIKE_LIMIT','2150'))
cmd=['hf','jobs','run','--flavor','l4x1','--timeout','45m','--attempts','1','--detach','--format','human',
     '--name','strike3-orthogonal','pytorch/pytorch:2.6.0-cuda12.4-cudnn9-runtime','python','-c',bootstrap,*stages]
if os.getenv('PLAN_ONLY'):
    cmd.insert(3,'--dry-run')
print(subprocess.check_output(cmd,text=True).strip())
