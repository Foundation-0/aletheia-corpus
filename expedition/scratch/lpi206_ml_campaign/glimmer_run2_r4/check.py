import io, subprocess, tarfile, ast, re, base64
from pathlib import Path
dir=Path(__file__).resolve().parent
sha=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
if (dir/'remote.log').read_text().count(sha)!=2:raise ValueError('remote')
dry=(dir/'dry.log').read_text()
encoded=re.search('[A-Za-z0-9+/=]{2000,}',dry)[0]
print('archive base64 characters',len(encoded))
with tarfile.open(fileobj=io.BytesIO(base64.b64decode(encoded)),mode='r:gz') as t:
 files=[f for f in t if f.isfile()]
 for f in files:
  if t.extractfile(f).read()!=subprocess.check_output(['git','show',sha+':'+f.name]):raise ValueError(f.name)
 print('byte-identical to HEAD',len(files))
 if len(files)!=9: raise ValueError('archive count')
paths=[Path(n) for n in subprocess.check_output(['git','ls-files','*.py'],text=True).splitlines()]
bad={str(p):sum(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(p.read_text()))) for p in paths}
print('preexisting assert statements outside scripts/tests')
for p,n in bad.items():
 if n: print(n,p)
