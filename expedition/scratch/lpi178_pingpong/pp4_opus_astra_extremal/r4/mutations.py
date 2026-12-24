from pathlib import Path
from tempfile import TemporaryDirectory
import os,sys,re,subprocess,shutil,json
a=Path.cwd()
s=Path(os.environ['S'])
lean=os.environ['L']+'.lean'
py=os.environ['V']
src=(s/lean).read_text()
parts=list(re.finditer(r'let data : List \(List Nat\) := (\[.*?\])\s+data\[',src,re.S))
if len(parts)!=4: raise RuntimeError('count')
with TemporaryDirectory(dir=a) as temp:
    t=Path(temp)
    shutil.copyfile(s/py,t/py)
    for idx,m in enumerate(parts):
        rows=json.loads(m[1])
        i=[0,9,5,3][idx]
        n=len(rows[i])
        x=rows[i][0]
        rows[i][0]=x^(x&-x)^((x+1)&~x)
        text=src[:m.start(1)]+json.dumps(rows)+src[m.end(1):]
        (t/lean).write_text(text)
        res=subprocess.run([sys.executable,'-I','-O','-B',py],cwd=t,capture_output=True,text=True)
        if res.returncode==0 or 'ArithmeticError' not in res.stderr: raise RuntimeError((idx,res.stderr))
        print('mask swap rejected',idx,'width',n,res.stderr.strip().splitlines()[-1])
