from pathlib import Path
import urllib.request as req,hashlib,json,time
files=sorted(Path('data/parents').glob('*.json'))
for file in files:
    raw=req.urlopen('https://qecchallenge.com/codes/'+file.name,timeout=15).read()
    obj=json.loads(raw)
    if obj['checks']!=json.loads(file.read_bytes()): raise ValueError(file)
    print(file.name,hashlib.sha256(raw).hexdigest(),flush=True)
    time.sleep(0.25)
