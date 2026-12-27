"""Plant one fault at a time in a copy of the checker; the tests must notice each one."""
import shutil,subprocess,sys,tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
D=Path(sys.argv[1]).resolve()
src=(D/'python/check_control_waterbed.py').read_text()
import re
ops=[(' <= ',' < '),(' < ',' <= '),(' >= ',' > '),(' > ',' >= '),(' == ',' != '),(' and ',' or ')]
lines=src.split('\n'); start=next(i for i,l in enumerate(lines) if l.startswith('def positive'))
sites=[(i,a,b,m.start()) for i,l in enumerate(lines) if i>=start for a,b in ops for m in re.finditer(re.escape(a),l) if '"""' not in l and not l.strip().startswith('#')]
def run(site):
    i,a,b,p=site
    with tempfile.TemporaryDirectory() as t:
        t=Path(t); shutil.copytree(D/'python',t/'python'); shutil.copytree(D/'lean/ControlWaterbed',t/'lean/ControlWaterbed')
        L=list(lines); L[i]=L[i][:p]+b+L[i][p+len(a):]
        (t/'python/check_control_waterbed.py').write_text('\n'.join(L))
        r=subprocess.run([sys.executable,'-I','-B',str(t/'python/test_control_waterbed.py'),'--summary'],capture_output=True,text=True)
        # answers of the random changes are part of the receipt
        old=(D/'python/receipt.json').read_text()
        import json
        same = r.returncode==0 and json.loads(r.stdout)==json.loads(old)["summary"]
        return i+1,a.strip(),b.strip(),L[i].strip()[:110],same
with ThreadPoolExecutor(4) as ex: res=list(ex.map(run,sites))
print(len(res),'planted faults,',sum(not r[4] for r in res),'noticed')
for r in res:
    if r[4]: print('MISSED',r)
